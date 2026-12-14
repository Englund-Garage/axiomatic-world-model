import QITFoundation
import Lean

/-!
# Independent QIT Declaration Inventory (`scripts/QitDeclInventory.lean`)

Independently enumerates non-auxiliary `QITFoundation*` declarations directly from Lean's
elaborated `Environment` using Lean's own `isReservedName`, `declFromEqLikeName`, recursor,
matcher, and enum predicates, writing `out/QIT_DECL_INVENTORY.txt` for parity verification
against `DepGraphExport.lean`.
-/

namespace QITFoundationDeclInventory

open Lean

def isQitMod (m : Name) : Bool :=
  m == `QITFoundation || (`QITFoundation).isPrefixOf m

private def posLeInv (a b : Lean.Position) : Bool :=
  a.line < b.line || (a.line == b.line && a.column ≤ b.column)

private def rangeContainedInInv (inner outer : DeclarationRanges) : Bool :=
  posLeInv outer.range.pos inner.range.pos && posLeInv inner.range.endPos outer.range.endPos

private def parentReferencesChildInv (env : Environment) (p n : Name) : Bool :=
  match env.find? p with
  | some (.defnInfo di)   => di.type.containsConst (· == n) || di.value.containsConst (· == n)
  | some (.thmInfo ti)    => ti.type.containsConst (· == n) || ti.value.containsConst (· == n)
  | some (.opaqueInfo oi) => oi.type.containsConst (· == n) || oi.value.containsConst (· == n)
  | _                     => false

private partial def isUnfoldEqTypeForInv (p : Name) : Expr → Bool
  | .forallE _ _ b _ => isUnfoldEqTypeForInv p b
  | .mdata _ b       => isUnfoldEqTypeForInv p b
  | e                =>
      let fn := e.getAppFn.consumeMData
      let args := e.getAppArgs
      fn.isConstOf ``Eq && args.size == 3 && args[1]!.getAppFn.consumeMData.isConstOf p

def isGeneratedAuxDeclM (env : Environment) (n : Name) : MetaM Bool := do
  let some ci := env.find? n | return false
  let userN := Lean.privateToUserName n
  if ci matches .recInfo _ then
    return true
  if Lean.isAuxRecursor env n || Lean.isNoConfusion env n ||
     Lean.isSparseCasesOn env n || Lean.isRecCore env n ||
     Lean.Meta.isMatcherCore env n then
    return true
  if let .str p "splitter" := n then
    if Lean.Meta.isMatcherCore env p || Lean.Meta.isMatcherCore env (Lean.privateToUserName p) ||
       (← Lean.Meta.isMatcher p) || (← Lean.Meta.isMatcher (Lean.privateToUserName p)) then
      return true
  if (Lean.Meta.congrKindsExt.find? env n).isSome then
    return true
  let nMod := env.getModuleIdxFor? n
  if let some rn ← Lean.findDeclarationRanges? n then
    let mut cur := n
    while true do
      match cur with
      | .str p _ =>
          cur := p
          if env.getModuleIdxFor? cur == nMod then
            if let some rp ← Lean.findDeclarationRanges? cur then
              if rp.range == rn.range && rp.selectionRange == rn.selectionRange then
                return true
              if userN.isInternal &&
                 (parentReferencesChildInv env cur n ||
                  parentReferencesChildInv env (Lean.privateToUserName cur) n) &&
                 rangeContainedInInv rn rp then
                return true
      | _ => break
    return false
  if userN.isInternal then
    return true
  match n with
  | .str rawParent _ =>
      let last := match userN with | .str _ s => s | _ => ""
      let userParent := Lean.privateToUserName rawParent
      let sameModParent :=
        env.getModuleIdxFor? rawParent == nMod ||
        env.getModuleIdxFor? userParent == nMod
      let isCtorParent :=
        env.isConstructor rawParent || env.isConstructor userParent
      let isIndParent :=
        (env.find? rawParent matches some (.inductInfo _)) ||
        (env.find? userParent matches some (.inductInfo _))
      let isEnumDecEqParent :=
        [rawParent, userParent].any fun p =>
          match env.find? p with
          | some (.inductInfo iv) =>
              let lvls := iv.levelParams.map Level.param
              let isEnum :=
                !iv.type.isProp && iv.numTypeFormers == 1 && iv.numIndices == 0 &&
                iv.numParams == 0 && !iv.ctors.isEmpty && !iv.isRec && !iv.isUnsafe &&
                iv.ctors.all fun cn =>
                  match env.find? cn with
                  | some (.ctorInfo cv) => cv.numFields == 0
                  | _ => false
              if !isEnum then false
              else
                let ofNatOk := match env.find? (Name.mkStr p "ofNat") with
                  | some (.defnInfo df) =>
                      (df.safety matches .safe) && (df.hints matches .abbrev) &&
                      match df.type with
                      | .forallE _ (.const ``Nat []) (.const p' lvls') _ =>
                          p' == p && lvls' == lvls
                      | _ => false
                  | _ => false
                let thmOk := match env.find? (Name.mkStr p "ofNat_ctorIdx") with
                  | some (.thmInfo th) =>
                      let ctorIdxN := Name.mkStr p "ctorIdx"
                      let ofNatN := Name.mkStr p "ofNat"
                      match th.type with
                      | .forallE _ (.const p1 l1)
                          (.app (.app (.app (.const ``Eq _) (.const p2 l2))
                            (.app (.const oN oL) (.app (.const cN cL) (.bvar 0)))) (.bvar 0)) _ =>
                          p1 == p && p2 == p && l1 == lvls && l2 == lvls &&
                          oN == ofNatN && oL == lvls && cN == ctorIdxN && cL == lvls
                      | _ => false
                  | _ => false
                ofNatOk && thmOk
          | _ => false
      if let some (eqParent, _) := Lean.Meta.declFromEqLikeName env n then
        if let .thmInfo ti := ci then
          let eqns? ← Lean.Meta.getEqnsFor? eqParent
          if eqns?.map (·.contains n) == some true && isUnfoldEqTypeForInv eqParent ti.type then
            return true
          if (Lean.Meta.isMatcherCore env eqParent || (← Lean.Meta.isMatcher eqParent)) &&
             isUnfoldEqTypeForInv eqParent ti.type then
            return true
          if (last == "eq_def" || last == "eq_unfold") &&
             env.getModuleIdxFor? eqParent == nMod && isUnfoldEqTypeForInv eqParent ti.type then
            return true
        return false
      if isCtorParent && sameModParent &&
         (last == "inj" || last == "injEq" || last == "sizeOf_spec" ||
          last == "elim" || last == "noConfusion") then
        return true
      if isIndParent && sameModParent &&
         ((last == "sizeOf_spec") || (!(ci matches .thmInfo _) &&
           (last == "rec" || last == "recOn" || last == "casesOn" ||
            last == "noConfusion" || last == "noConfusionType" || last == "ctorIdx" ||
            last == "toCtorIdx" || last == "ctorElim" || last == "ctorElimType" ||
            last == "elim"))) then
        return true
      if isEnumDecEqParent && sameModParent && (last == "ofNat" || last == "ofNat_ctorIdx") then
        return true
      let hasMatcherParent :=
        Lean.Meta.isMatcherCore env rawParent || Lean.Meta.isMatcherCore env userParent ||
        (← Lean.Meta.isMatcher rawParent) || (← Lean.Meta.isMatcher userParent)
      if hasMatcherParent && sameModParent && last == "splitter" then
        return true
      let hasDefOrMatcherParent :=
        hasMatcherParent ||
        (env.find? rawParent matches some (.defnInfo _)) ||
        (env.find? userParent matches some (.defnInfo _))
      if hasDefOrMatcherParent && (last == "eq_def" || last == "eq_unfold" ||
          (last.startsWith "eq_" && (last.drop 3).isNat)) then
        if let .thmInfo ti := ci then
          return [rawParent, userParent].any fun p =>
            (Lean.Meta.isMatcherCore env p || env.getModuleIdxFor? p == nMod) &&
            isUnfoldEqTypeForInv p ti.type
        return false
      if (hasDefOrMatcherParent || isIndParent) && sameModParent &&
         last.startsWith "match_" && (last.drop 6).isNat then
        return parentReferencesChildInv env rawParent n ||
          parentReferencesChildInv env userParent n ||
          Lean.Meta.isMatcherCore env n
      return false
  | _ => return false

def writeInventory (rawEnv : Environment) (outPath : System.FilePath) : MetaM Unit := do
  let env := rawEnv.setExporting false
  let mut pairs : Array (String × String) := #[]
  for (n, _) in env.constants.toList do
    if let some modIdx := env.getModuleIdxFor? n then
      if let some modName := env.header.moduleNames[modIdx.toNat]? then
        if isQitMod modName && !(← isGeneratedAuxDeclM env n) then
          pairs := pairs.push (modName.toString, n.toString)
  let sorted := pairs.qsort fun a b =>
    if a.2 != b.2 then a.2 < b.2 else a.1 < b.1
  let mut dedup : Array String := #[]
  let mut prevPair : Option (String × String) := none
  for (modStr, nameStr) in sorted do
    if prevPair != some (modStr, nameStr) then
      prevPair := some (modStr, nameStr)
      dedup := dedup.push (Json.arr #[Json.str modStr, Json.str nameStr]).compress
  if dedup.isEmpty then
    throwError "qit decl inventory FAILED: 0 declarations found"
  if let some parent := outPath.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile outPath (String.intercalate "\n" dedup.toList ++ "\n")
  IO.println s!"qit decl inventory: wrote {dedup.size} declarations to {outPath}"

end QITFoundationDeclInventory

open Lean Elab Command in
#eval show CommandElabM Unit from do
  liftTermElabM (QITFoundationDeclInventory.writeInventory (← getEnv) ⟨"out/QIT_DECL_INVENTORY.txt"⟩)
