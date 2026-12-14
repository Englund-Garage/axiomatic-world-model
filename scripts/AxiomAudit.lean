import QITFoundation
import Lean

/-!
# Axiom & Proof-Integrity Audit (`AxQM.Meta.Integrity`-grade)

Every declaration defined in a `QITFoundation.*` module (or elaborated locally in a verification
target) — including `private`, internal, and `opaque` declarations — is audited against the
elaborated kernel/private `Environment`:

* No declaration may itself be an `axiom` (`.axiomInfo _`), even if `private` and unused.
* Every declaration's transitive dependencies (via `ci.type`, `ci.value? (allowOpaque := true)`,
  inductive constructors, constructor parent inductives, and recursor rules, computed with a
  Tarjan-SCC cycle-safe closure) may reach only Lean's three standard axioms: `propext`,
  `Classical.choice`, and `Quot.sound`.
* `sorryAx` is permitted **only** when explicitly listed in `openStatements` (currently empty `[]`,
  matching `SORRY_BOUNTIES.md`), and any un-allowlisted `sorryAx` path (even alongside allowlisted
  statements) fails the audit.
* `Lean.ofReduceBool` / `._native.native_decide.*` (`native_decide`), `Lean.trustCompiler`, and
  unsafe project declarations always fail the audit.
* Every `.lean` file under `QITFoundation/` must be transitively imported in `env.header.moduleNames`
  (no unaudited orphan modules); a missing `QIT_AUDIT_ROOT/QITFoundation` directory fails closed.

Run with `lake env lean scripts/AxiomAudit.lean`.
-/

section TensorGrouping
open AxQM
/-! `⊗` on systems and states is `infixr:70`: `A ⊗ B ⊗ C` parses as `A ⊗ (B ⊗ C)`. -/
example (A B C : QSystem) : (A ⊗ B ⊗ C) = (A ⊗ (B ⊗ C)) := rfl
example (A B C : QSystem) (ρ : State A) (σ : State B) (τ : State C) :
    (ρ ⊗ σ ⊗ τ : State (A ⊗ B ⊗ C)) = (ρ ⊗ (σ ⊗ τ) : State (A ⊗ (B ⊗ C))) := rfl
end TensorGrouping

namespace QITFoundationAudit

open Lean

/-- The open statements (see `SORRY_BOUNTIES.md`): the only declarations allowed to contain `sorry`. -/
def openStatements : List Name :=
  []

/-- The three standard axioms permitted in `QITFoundation`. -/
def standardAxioms : NameSet :=
  .ofList [``propext, ``Classical.choice, ``Quot.sound]

/-- The module roots whose declarations are checked. -/
def checkedRoots : List Name := [`QITFoundation]

/-- Whether `n` belongs to `QITFoundation` (or to the local file being elaborated, so scratch
negative controls are audited with the exact same rigor). -/
def isChecked (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => checkedRoots.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!)
  | none => true

/-- Whether `n` is an imported `QITFoundation.*` declaration (as opposed to a script-local helper). -/
def isImportedQitDecl (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => checkedRoots.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!)
  | none => false

/-- Direct constant references inspected for axiom closure (`ci.type`, `allowOpaque := true` body,
inductive constructors, constructor parent inductives, and recursor reduction rules). -/
def directConstDeps (ci : ConstantInfo) : Array Name :=
  let extra : Array Name := match ci with
    | .inductInfo iv => iv.ctors.toArray
    | .ctorInfo cv => #[cv.induct]
    | .recInfo rv => rv.rules.toArray.foldl (fun acc r => acc ++ r.rhs.getUsedConstants) #[]
    | _ => #[]
  ci.type.getUsedConstants ++
    ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[] ++ extra

structure TarjanState where
  nextIdx : Nat := 0
  indices : NameMap Nat := {}
  lowlink : NameMap Nat := {}
  onStack : NameSet := {}
  stack : Array Name := #[]
  memo : NameMap NameSet := {}

/-- Cycle-safe (Tarjan SCC) transitive closure collector over `Environment`.
Every strongly connected component shares the exact union of `seed` over all reachable nodes. -/
partial def tarjanCollect (env : Environment) (seed : Name → Option ConstantInfo → NameSet)
    (skipEdge : Name → Name → Bool) (n : Name) : StateM TarjanState NameSet := do
  let st ← get
  if let some res := st.memo.find? n then
    return res
  let idx := st.nextIdx
  set { st with
    nextIdx := idx + 1
    indices := st.indices.insert n idx
    lowlink := st.lowlink.insert n idx
    onStack := st.onStack.insert n
    stack := st.stack.push n }
  let ci? := env.find? n
  let mut acc := seed n ci?
  let deps : Array Name := match ci? with
    | some ci => if ci matches .axiomInfo _ then #[] else directConstDeps ci
    | none => #[]
  for d in deps do
    if d == n || skipEdge n d then continue
    let stD ← get
    if let some dRes := stD.memo.find? d then
      acc := acc.append dRes
    else if stD.onStack.contains d then
      let dIdx := (stD.indices.find? d).getD idx
      let curLow := (stD.lowlink.find? n).getD idx
      if dIdx < curLow then
        modify fun s => { s with lowlink := s.lowlink.insert n dIdx }
    else
      let dRes ← tarjanCollect env seed skipEdge d
      acc := acc.append dRes
      let stAfter ← get
      let dLow := (stAfter.lowlink.find? d).getD idx
      let curLow := (stAfter.lowlink.find? n).getD idx
      if dLow < curLow then
        modify fun s => { s with lowlink := s.lowlink.insert n dLow }
  let stEnd ← get
  if (stEnd.lowlink.find? n).getD idx == idx then
    let mut stk := stEnd.stack
    let mut onStk := stEnd.onStack
    let mut memo' := stEnd.memo
    while !stk.isEmpty do
      let top := stk.back!
      stk := stk.pop
      onStk := onStk.erase top
      memo' := memo'.insert top acc
      if top == n then break
    set { stEnd with stack := stk, onStack := onStk, memo := memo' }
    return acc
  else
    return acc

def seedNonstandardNonSorry (n : Name) (ci? : Option ConstantInfo) : NameSet :=
  match ci? with
  | some (.axiomInfo _) =>
      if standardAxioms.contains n || n == ``sorryAx then {} else NameSet.empty.insert n
  | _ => {}

def seedAnySorry (n : Name) (_ : Option ConstantInfo) : NameSet :=
  if n == ``sorryAx then NameSet.empty.insert n else {}

/-- Collect non-standard axioms (excluding `sorryAx`), cycle-safe via Tarjan SCC. -/
def nonstandardAxioms (env : Environment) (n : Name) (st : TarjanState) :
    NameSet × TarjanState :=
  (tarjanCollect env seedNonstandardNonSorry (fun _ _ => false) n).run st

/-- Collect `sorryAx` sources NOT directly waived at an allowlisted node in `openStatements`.
Suppresses only the direct `openStatement → sorryAx` edge while still traversing all other
dependencies beneath the allowlisted node so indirect un-allowlisted `sorry` cannot hide. -/
def unallowlistedSorrySources (env : Environment) (n : Name) (st : TarjanState) :
    NameSet × TarjanState :=
  (tarjanCollect env seedAnySorry (fun src dst => dst == ``sorryAx && openStatements.contains src) n).run st

/-- Collect ANY `sorryAx` usage (used only to count declarations inheriting from allowlisted open statements). -/
def anySorrySources (env : Environment) (n : Name) (st : TarjanState) :
    NameSet × TarjanState :=
  (tarjanCollect env seedAnySorry (fun _ _ => false) n).run st

/-- Direct `sorryAx` usage in a constant's type or `allowOpaque := true` body. -/
def usesSorryDirectly (ci : ConstantInfo) : Bool :=
  (directConstDeps ci).contains ``sorryAx

/-- Convert a `.lean` file path relative to `rootDir` into a Lean module `Name`. -/
def filePathToModuleName (rootDir p : System.FilePath) : Name :=
  let relStr :=
    let rootStr := rootDir.toString
    let pStr := p.toString
    if pStr.startsWith (rootStr ++ "/") then
      (pStr.drop (rootStr.length + 1)).toString
    else
      pStr
  let noExt := (System.FilePath.mk relStr).withExtension ""
  noExt.components.foldl (init := Name.anonymous) fun acc seg =>
    if seg == "." || seg == "" then acc else Name.str acc seg

/-- Find all `.lean` files under `<auditRoot>/QITFoundation/` missing from `env.header.moduleNames`.
Fails closed if `<auditRoot>/QITFoundation` does not exist. -/
def findOrphanModules (env : Environment) : IO (Array Name) := do
  let auditRoot := (← IO.getEnv "QIT_AUDIT_ROOT").getD "."
  let root : System.FilePath := System.FilePath.mk auditRoot / "QITFoundation"
  if !(← root.pathExists) then
    throw <| IO.userError s!"axiom audit: source directory not found: {root}"
  let files ← System.FilePath.walkDir root
  let mut imported : NameSet := {}
  for m in env.header.moduleNames do
    imported := imported.insert m
  let mut orphans := #[]
  for f in files do
    if f.extension == some "lean" then
      let modName := filePathToModuleName (System.FilePath.mk auditRoot) f
      if !imported.contains modName then
        orphans := orphans.push modName
  return orphans.qsort (·.toString < ·.toString)

/-- Run the full `AxQM.Meta.Integrity`-grade audit + orphan-module check on `env`. -/
def runAudit (rawEnv : Environment) : IO Unit := do
  let env := rawEnv.setExporting false
  let mut stAxiom : TarjanState := {}
  let mut stUnallow : TarjanState := {}
  let mut stAnySorry : TarjanState := {}
  let mut checked : Nat := 0
  let mut bad : Array (Name × List Name) := #[]
  let mut directSorry : Array Name := #[]
  let mut inherited : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if !isChecked env n then continue
    checked := checked + 1
    if isImportedQitDecl env n && ci.isUnsafe then
      bad := bad.push (n, [`_unsafe_decl])
    if ci matches .axiomInfo _ then
      bad := bad.push (n, [n])
      continue
    if usesSorryDirectly ci then
      unless openStatements.contains n do
        directSorry := directSorry.push n
        bad := bad.push (n, [``sorryAx])
    let (axs, stAxiom') := nonstandardAxioms env n stAxiom
    stAxiom := stAxiom'
    unless axs.isEmpty do
      bad := bad.push (n, axs.toList)
    let (unallowSorry, stUnallow') := unallowlistedSorrySources env n stUnallow
    stUnallow := stUnallow'
    if !unallowSorry.isEmpty && !(usesSorryDirectly ci && !openStatements.contains n) then
      bad := bad.push (n, [``sorryAx])
    if !openStatements.isEmpty && !openStatements.contains n && unallowSorry.isEmpty then
      let (anyS, stAnySorry') := anySorrySources env n stAnySorry
      stAnySorry := stAnySorry'
      unless anyS.isEmpty do
        inherited := inherited.push n
  for n in openStatements do
    unless env.contains n do
      throw <| IO.userError s!"axiom audit: listed open statement {n} not found"
  let orphans ← findOrphanModules env
  for m in orphans do
    IO.eprintln s!"axiom audit: orphan module not transitively imported by QITFoundation: {m}"
  IO.println s!"axiom audit: {checked} declarations checked (including private, internal, and opaque)"
  IO.println s!"axiom audit: {openStatements.length} listed open statements (sorryAx allowed): {openStatements}"
  IO.println s!"axiom audit: {directSorry.size} non-allowlisted declarations contain sorry directly"
  IO.println s!"axiom audit: {inherited.size} declarations inherit sorryAx from a listed open statement"
  IO.println s!"axiom audit: {orphans.size} orphan modules under QITFoundation/"
  if bad.isEmpty && orphans.isEmpty then
    IO.println s!"axiom audit: OK, all {checked} checked declarations use only propext/Classical.choice/Quot.sound"
  else
    for (n, a) in bad do
      IO.eprintln s!"axiom audit: {n} uses {a}"
    throw <| IO.userError
      s!"axiom audit FAILED: {bad.size} offending declaration(s), {orphans.size} orphan module(s)"

end QITFoundationAudit

open Lean Elab Command in
#eval show CommandElabM Unit from do
  QITFoundationAudit.runAudit (← getEnv)
