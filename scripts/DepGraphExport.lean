import QITFoundation
import Lean

/-!
# Dependency Graph Export (`out/QIT_DEP_GRAPH.json`)

Exports the complete module DAG (`QITFoundation`, `AxQM`, `ToMathlib`) and the unified
declaration-level dependency graph directly from Lean's elaborated `Environment`.

Guarantees:
* `module_edges` includes all intra- and cross-package imports across `QITFoundation`, `AxQM`,
  and `ToMathlib`.
* Every `declaration_edges` endpoint (`from` and `to`) is present in `declarations` (including
  every transitively reachable `AxQM` and `ToMathlib` declaration).
* Provenance (`transitive_axqm_postulate_modules`) uses a Tarjan-SCC cycle-safe closure over the
  **exact same** compiler-aux-contracted adjacency relation exported in `declaration_edges`, so
  every reported grounding module is backed by a real directed path in `declaration_edges`.

Run with `lake env lean scripts/DepGraphExport.lean`.
-/

namespace QITFoundationDepGraph

open Lean

def moduleKind (m : Name) : String :=
  if m == `QITFoundation || (`QITFoundation).isPrefixOf m then "QITFoundation"
  else if m == `AxQM || (`AxQM).isPrefixOf m then "AxQM"
  else if m == `ToMathlib || (`ToMathlib).isPrefixOf m then "ToMathlib"
  else if m == `Mathlib || (`Mathlib).isPrefixOf m then "Mathlib"
  else "Std"

def isQitModule (m : Name) : Bool :=
  m == `QITFoundation || (`QITFoundation).isPrefixOf m

def isAxqmModule (m : Name) : Bool :=
  m == `AxQM || (`AxQM).isPrefixOf m || m == `ToMathlib || (`ToMathlib).isPrefixOf m

def isGraphModule (m : Name) : Bool :=
  isQitModule m || isAxqmModule m

def isAxqmPostulateModule (m : Name) : Bool :=
  (`AxQM.Postulates).isPrefixOf m

def declKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "recursor"

private def posLe (a b : Lean.Position) : Bool :=
  a.line < b.line || (a.line == b.line && a.column ≤ b.column)

private def rangeContainedIn (inner outer : DeclarationRanges) : Bool :=
  posLe outer.range.pos inner.range.pos && posLe inner.range.endPos outer.range.endPos

private def parentReferencesChild (env : Environment) (p n : Name) : Bool :=
  match env.find? p with
  | some (.defnInfo di)   => di.type.containsConst (· == n) || di.value.containsConst (· == n)
  | some (.thmInfo ti)    => ti.type.containsConst (· == n) || ti.value.containsConst (· == n)
  | some (.opaqueInfo oi) => oi.type.containsConst (· == n) || oi.value.containsConst (· == n)
  | _                     => false

private partial def isUnfoldEqTypeFor (p : Name) : Expr → Bool
  | .forallE _ _ b _ => isUnfoldEqTypeFor p b
  | .mdata _ b       => isUnfoldEqTypeFor p b
  | e                =>
      let fn := e.getAppFn.consumeMData
      let args := e.getAppArgs
      fn.isConstOf ``Eq && args.size == 3 && args[1]!.getAppFn.consumeMData.isConstOf p

/-- Distinguish compiler-generated proof/match/injectivity/equation auxiliaries from
user-authored declarations by checking kernel compiler metadata, source declaration ranges,
and parent declaration provenance (never accepting raw authored lookalikes like `ReviewBox.below_99`). -/
def isCompilerAuxM (env : Environment) (n : Name) : MetaM Bool := do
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
                 (parentReferencesChild env cur n ||
                  parentReferencesChild env (Lean.privateToUserName cur) n) &&
                 rangeContainedIn rn rp then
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
      let hasCtorParent := env.isConstructor rawParent || env.isConstructor userParent
      let hasInductParent :=
        (env.find? rawParent matches some (.inductInfo _)) ||
        (env.find? userParent matches some (.inductInfo _))
      let isEnumOfNatType (p : Name) (lvls : List Level) (t : Expr) : Bool :=
        match t with
        | .forallE _ (.const ``Nat []) (.const p' lvls') _ => p' == p && lvls' == lvls
        | _ => false
      let isEnumOfNatCtorIdxType (p : Name) (lvls : List Level) (t : Expr) : Bool :=
        let ctorIdxN := Name.mkStr p "ctorIdx"
        let ofNatN := Name.mkStr p "ofNat"
        match t with
        | .forallE _ (.const p1 l1)
            (.app (.app (.app (.const ``Eq _) (.const p2 l2))
              (.app (.const oN oL) (.app (.const cN cL) (.bvar 0)))) (.bvar 0)) _ =>
            p1 == p && p2 == p && l1 == lvls && l2 == lvls &&
            oN == ofNatN && oL == lvls && cN == ctorIdxN && cL == lvls
        | _ => false
      let hasEnumDecEqParent :=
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
                      isEnumOfNatType p lvls df.type
                  | _ => false
                let thmOk := match env.find? (Name.mkStr p "ofNat_ctorIdx") with
                  | some (.thmInfo th) => isEnumOfNatCtorIdxType p lvls th.type
                  | _ => false
                ofNatOk && thmOk
          | _ => false
      let hasMatcherParent :=
        Lean.Meta.isMatcherCore env rawParent || Lean.Meta.isMatcherCore env userParent ||
        (← Lean.Meta.isMatcher rawParent) || (← Lean.Meta.isMatcher userParent)
      let hasDefOrMatcherParent :=
        hasMatcherParent ||
        (env.find? rawParent matches some (.defnInfo _)) ||
        (env.find? userParent matches some (.defnInfo _))
      if let some (eqParent, _) := Lean.Meta.declFromEqLikeName env n then
        if let .thmInfo ti := ci then
          let eqns? ← Lean.Meta.getEqnsFor? eqParent
          if eqns?.map (·.contains n) == some true && isUnfoldEqTypeFor eqParent ti.type then
            return true
          if (Lean.Meta.isMatcherCore env eqParent || (← Lean.Meta.isMatcher eqParent)) &&
             isUnfoldEqTypeFor eqParent ti.type then
            return true
          if (last == "eq_def" || last == "eq_unfold") &&
             env.getModuleIdxFor? eqParent == nMod && isUnfoldEqTypeFor eqParent ti.type then
            return true
        return false
      else if hasCtorParent && sameModParent &&
          (last == "inj" || last == "injEq" || last == "sizeOf_spec" ||
           last == "elim" || last == "noConfusion") then
        return true
      else if hasInductParent && sameModParent &&
          ((last == "sizeOf_spec") || (!(ci matches .thmInfo _) &&
            (last == "ctorIdx" || last == "toCtorIdx" ||
             last == "ctorElim" || last == "ctorElimType" ||
             last == "noConfusion" || last == "noConfusionType" || last == "elim" ||
             last == "rec" || last == "recOn" || last == "casesOn"))) then
        return true
      else if hasEnumDecEqParent && sameModParent &&
          (last == "ofNat" || last == "ofNat_ctorIdx") then
        return true
      else if hasMatcherParent && sameModParent && last == "splitter" then
        return true
      else if hasDefOrMatcherParent &&
          (last == "eq_def" || last == "eq_unfold" ||
            (last.startsWith "eq_" && (last.drop 3).isNat)) then
        if let .thmInfo ti := ci then
          return [rawParent, userParent].any fun p =>
            (Lean.Meta.isMatcherCore env p || env.getModuleIdxFor? p == nMod) &&
            isUnfoldEqTypeFor p ti.type
        return false
      else if (hasDefOrMatcherParent || hasInductParent) && sameModParent &&
          last.startsWith "match_" && (last.drop 6).isNat then
        return parentReferencesChild env rawParent n || parentReferencesChild env userParent n ||
          Lean.Meta.isMatcherCore env n
      else
        return false
  | _ => return false

def moduleOfConst? (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]?
  | none => none

def dedupSortedNames (ns : Array Name) : Array Name := Id.run do
  let sorted := ns.qsort (·.toString < ·.toString)
  let mut out : Array Name := #[]
  for x in sorted do
    if out.back? != some x then
      out := out.push x
  return out

def sortNames (ns : Array Name) : Array String :=
  (dedupSortedNames ns).map (·.toString)

/-- Raw typed/scoped direct constant references for `ci`. -/
def rawScopedDeps (ci : ConstantInfo) : Array (Name × String) := Id.run do
  let mut out : Array (Name × String) := #[]
  for d in dedupSortedNames ci.type.getUsedConstants do
    out := out.push (d, "type")
  if let some val := ci.value? (allowOpaque := true) then
    for d in dedupSortedNames val.getUsedConstants do
      out := out.push (d, "value")
  match ci with
  | .inductInfo iv =>
      for c in iv.ctors do
        out := out.push (c, "ctor")
  | .ctorInfo cv =>
      out := out.push (cv.induct, "induct")
  | .recInfo rv =>
      let rhsDeps := rv.rules.toArray.foldl (fun acc r => acc ++ r.rhs.getUsedConstants) #[]
      for d in dedupSortedNames rhsDeps do
        out := out.push (d, "recrule")
  | _ => pure ()
  return out

/-- Expand compiler-auxiliary intermediates (`._proof_1`, `.match_1`, etc.) within
`QITFoundation`/`AxQM`/`ToMathlib` into direct edges `(target, scope)` to non-auxiliary
declarations in `QITFoundation`/`AxQM`/`ToMathlib`. Guaranteed finite via `visited`. -/
def expandedGraphDeps (env : Environment) (auxSet : NameSet) (root : Name) :
    Array (Name × String) := Id.run do
  let some rootCi := env.find? root | return #[]
  let mut out : Array (Name × String) := #[]
  let mut seenEdge : Std.HashSet (Name × String) := {}
  let mut auxVisited : Std.HashSet (Name × String) := {}
  let mut queue : Array (Name × String) := rawScopedDeps rootCi
  let mut head : Nat := 0
  while h : head < queue.size do
    let (d, scope) := queue[head]
    head := head + 1
    if d == root then continue
    let some dm := moduleOfConst? env d | continue
    unless isGraphModule dm do continue
    if auxSet.contains d then
      if !auxVisited.contains (d, scope) then
        auxVisited := auxVisited.insert (d, scope)
        if let some dCi := env.find? d then
          for (d2, _) in rawScopedDeps dCi do
            if d2 != root then
              queue := queue.push (d2, scope)
    else
      if !seenEdge.contains (d, scope) then
        seenEdge := seenEdge.insert (d, scope)
        out := out.push (d, scope)
  return out.qsort fun a b =>
    if a.1.toString != b.1.toString then a.1.toString < b.1.toString
    else a.2 < b.2

structure TarjanState where
  nextIdx : Nat := 0
  indices : NameMap Nat := {}
  lowlink : NameMap Nat := {}
  onStack : NameSet := {}
  stack : Array Name := #[]
  memo : NameMap NameSet := {}

/-- Cycle-safe (Tarjan SCC) computation of reachable `AxQM.Postulates.*` modules over the exact
edge relation `adj`. -/
partial def reachablePostulateModules (env : Environment)
    (adj : NameMap (Array (Name × String))) (n : Name) :
    StateM TarjanState NameSet := do
  let st ← get
  if let some cached := st.memo.find? n then
    return cached
  let idx := st.nextIdx
  set { st with
    nextIdx := idx + 1
    indices := st.indices.insert n idx
    lowlink := st.lowlink.insert n idx
    onStack := st.onStack.insert n
    stack := st.stack.push n }
  let mut acc : NameSet := {}
  if let some modName := moduleOfConst? env n then
    if isAxqmPostulateModule modName then
      acc := acc.insert modName
  let edges := (adj.find? n).getD #[]
  for (d, _) in edges do
    if d == n then continue
    let stD ← get
    if let some dRes := stD.memo.find? d then
      acc := acc.append dRes
    else if stD.onStack.contains d then
      let dIdx := (stD.indices.find? d).getD idx
      let curLow := (stD.lowlink.find? n).getD idx
      if dIdx < curLow then
        modify fun s => { s with lowlink := s.lowlink.insert n dIdx }
    else
      let dRes ← reachablePostulateModules env adj d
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

def exportDepGraph (rawEnv : Environment) (outPath : System.FilePath) : MetaM Unit := do
  let env := rawEnv.setExporting false
  let mut moduleObjs : Array Json := #[]
  let mut moduleEdges : Array Json := #[]
  let mut qitModuleCount : Nat := 0
  let mut axqmModuleCount : Nat := 0
  let mut axqmPostulateModuleCount : Nat := 0
  for idx in [:env.header.moduleNames.size] do
    if h1 : idx < env.header.moduleNames.size then
      let modName := env.header.moduleNames[idx]
      let kind := moduleKind modName
      if isQitModule modName then qitModuleCount := qitModuleCount + 1
      if isAxqmModule modName then axqmModuleCount := axqmModuleCount + 1
      if isAxqmPostulateModule modName then axqmPostulateModuleCount := axqmPostulateModuleCount + 1
      if isGraphModule modName then
        let imports : Array Name :=
          if h2 : idx < env.header.moduleData.size then
            env.header.moduleData[idx].imports.map (·.module)
          else #[]
        let qitImps := sortNames (imports.filter isQitModule)
        let axqmImps := sortNames (imports.filter isAxqmModule)
        let mathlibImpCount := (imports.filter fun m => (`Mathlib).isPrefixOf m || m == `Mathlib).size
        let constCount :=
          if h2 : idx < env.header.moduleData.size then
            env.header.moduleData[idx].constNames.size
          else 0
        moduleObjs := moduleObjs.push <| Json.mkObj [
          ("name", Json.str modName.toString),
          ("kind", Json.str kind),
          ("is_axqm_postulate", Json.bool (isAxqmPostulateModule modName)),
          ("qit_imports", Json.arr (qitImps.map Json.str)),
          ("axqm_imports", Json.arr (axqmImps.map Json.str)),
          ("mathlib_import_count", Json.num mathlibImpCount),
          ("constant_count", Json.num constCount)
        ]
        for imp in dedupSortedNames imports do
          if isGraphModule imp && imp != modName then
            moduleEdges := moduleEdges.push <| Json.mkObj [
              ("from", Json.str modName.toString),
              ("to", Json.str imp.toString),
              ("from_kind", Json.str kind),
              ("to_kind", Json.str (moduleKind imp))
            ]

  -- Classify compiler auxiliaries once in MetaM using kernel provenance & decl ranges
  let mut auxSet : NameSet := {}
  for (n, _) in env.constants.toList do
    if let some modName := moduleOfConst? env n then
      if isGraphModule modName then
        if ← isCompilerAuxM env n then
          auxSet := auxSet.insert n

  -- Collect all non-aux QITFoundation declarations plus the full reachable AxQM/ToMathlib closure
  -- so every declaration edge endpoint exists in `declarations` and every provenance path is intact.
  let mut worklist : Array Name := #[]
  let mut includedDecls : NameSet := {}
  for (n, _) in env.constants.toList do
    if let some modName := moduleOfConst? env n then
      if isQitModule modName && !auxSet.contains n then
        includedDecls := includedDecls.insert n
        worklist := worklist.push n

  let mut adj : NameMap (Array (Name × String)) := {}
  let mut wi : Nat := 0
  while h : wi < worklist.size do
    let n := worklist[wi]
    wi := wi + 1
    let deps := expandedGraphDeps env auxSet n
    adj := adj.insert n deps
    for (d, _) in deps do
      if !includedDecls.contains d then
        includedDecls := includedDecls.insert d
        worklist := worklist.push d

  let sortedDecls := includedDecls.toList.toArray.qsort (·.toString < ·.toString)
  let mut tarjanSt : TarjanState := {}
  let mut declObjs : Array Json := #[]
  let mut declEdges : Array Json := #[]
  let mut qitDeclCount : Nat := 0
  let mut axqmDeclCount : Nat := 0
  let mut groundedQitCount : Nat := 0
  let mut postulateCounts : Std.HashMap String Nat := {}

  for n in sortedDecls do
    let some ci := env.find? n | continue
    let some modName := moduleOfConst? env n | continue
    let kind := moduleKind modName
    if isQitModule modName then qitDeclCount := qitDeclCount + 1
    else if isAxqmModule modName then axqmDeclCount := axqmDeclCount + 1
    let deps := (adj.find? n).getD #[]
    let mut directQit : Array Name := #[]
    let mut directAxqm : Array Name := #[]
    let mut directPostulates : Array Name := #[]
    for (d, scope) in deps do
      let some dm := moduleOfConst? env d | continue
      if isQitModule dm then
        directQit := directQit.push d
      else if isAxqmModule dm then
        directAxqm := directAxqm.push d
        if isAxqmPostulateModule dm then
          directPostulates := directPostulates.push d
      declEdges := declEdges.push <| Json.mkObj [
        ("from", Json.str n.toString),
        ("to", Json.str d.toString),
        ("scope", Json.str scope),
        ("from_kind", Json.str kind),
        ("to_kind", Json.str (moduleKind dm))
      ]
    let (postMods, tarjanSt') := (reachablePostulateModules env adj n).run tarjanSt
    tarjanSt := tarjanSt'
    let transPostMods := sortNames postMods.toArray
    if isQitModule modName && !transPostMods.isEmpty then
      groundedQitCount := groundedQitCount + 1
      for pm in transPostMods do
        postulateCounts := postulateCounts.insert pm ((postulateCounts.getD pm 0) + 1)
    declObjs := declObjs.push <| Json.mkObj [
      ("name", Json.str n.toString),
      ("user_name", Json.str (Lean.privateToUserName n).toString),
      ("is_private", Json.bool (Lean.isPrivateName n)),
      ("is_congr_aux", Json.bool (Lean.Meta.congrKindsExt.find? env n).isSome),
      ("decl_kind", Json.str (declKind ci)),
      ("package_kind", Json.str kind),
      ("module", Json.str modName.toString),
      ("direct_qit_deps", Json.arr ((sortNames directQit).map Json.str)),
      ("direct_axqm_deps", Json.arr ((sortNames directAxqm).map Json.str)),
      ("direct_axqm_postulates", Json.arr ((sortNames directPostulates).map Json.str)),
      ("transitive_axqm_postulate_modules", Json.arr (transPostMods.map Json.str))
    ]

  if qitModuleCount == 0 || qitDeclCount == 0 || groundedQitCount == 0 then
    throwError
      s!"dep graph export FAILED: qitModules={qitModuleCount}, qitDecls={qitDeclCount}, grounded={groundedQitCount}"
  let mut provenanceSummary : List (String × Json) := []
  let sortedRoots := postulateCounts.toList.toArray.qsort (fun a b => a.1 < b.1)
  for (pm, cnt) in sortedRoots do
    provenanceSummary := (pm, Json.num cnt) :: provenanceSummary
  let payload := Json.mkObj [
    ("schema_version", Json.str "qitfoundation-dep-graph-v2"),
    ("root_module", Json.str "QITFoundation"),
    ("summary", Json.mkObj [
      ("qit_module_count", Json.num qitModuleCount),
      ("axqm_module_count", Json.num axqmModuleCount),
      ("axqm_postulate_module_count", Json.num axqmPostulateModuleCount),
      ("module_edge_count", Json.num moduleEdges.size),
      ("qit_declaration_count", Json.num qitDeclCount),
      ("reachable_axqm_declaration_count", Json.num axqmDeclCount),
      ("declaration_count", Json.num declObjs.size),
      ("declaration_edge_count", Json.num declEdges.size),
      ("axqm_postulate_grounded_declarations", Json.num groundedQitCount)
    ]),
    ("axqm_postulate_grounding_counts", Json.mkObj provenanceSummary.reverse),
    ("modules", Json.arr moduleObjs),
    ("module_edges", Json.arr moduleEdges),
    ("declarations", Json.arr declObjs),
    ("declaration_edges", Json.arr declEdges)
  ]
  if let some parent := outPath.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile outPath (payload.compress ++ "\n")
  IO.println s!"dep graph export: wrote {outPath} ({qitModuleCount} QIT + {axqmModuleCount} AxQM/ToMathlib modules, {moduleEdges.size} module edges, {qitDeclCount} QIT + {axqmDeclCount} AxQM decls, {declEdges.size} decl edges, {groundedQitCount} grounded)"

end QITFoundationDepGraph

open Lean Elab Command in
#eval show CommandElabM Unit from do
  liftTermElabM (QITFoundationDepGraph.exportDepGraph (← getEnv) ⟨"out/QIT_DEP_GRAPH.json"⟩)
