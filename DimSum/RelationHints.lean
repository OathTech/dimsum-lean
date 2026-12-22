module

public meta import Lean.Meta.Tactic.Assert
public meta import Lean.Meta.Tactic.Clear
public meta import Lean.Meta.AppBuilder

/-! Local step hints for the two relation tactics in spec_mod.v and itree_mod.v. -/

public meta section

namespace DimSum.RelationHints
open Lean Meta

/-- The two relations have one carrier, a selected instance and two endpoints. -/
structure Rules where
  relation : Name
  inst : Name
  trans : Name
  hint : Name
  conversion : Option Name

def retainedName (d : LocalDecl) : MetaM Name := do
  if ((← getLCtx).findFromUserName? d.userName).map (·.fvarId) == some d.fvarId then
    return d.userName
  mkFreshUserName d.userName

/-- A local definition depending on the relation hypothesis blocks
`simp at *` on that hypothesis. Assert the instance separately and
refresh just these generated instances after changing the context. -/
private def retire (g : MVarId) (rules : Rules) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in ← getLCtx do
    if d.userName.hasMacroScopes && d.userName.eraseMacroScopes == `_relationHint &&
        d.type.isAppOf rules.hint.getPrefix then
      g ← g.clear d.fvarId
  return g

private structure Edge where
  decl : LocalDecl
  src : Expr
  dst : Expr

private def edges (rules : Rules) : MetaM (Array Edge) := do
  let mut es := #[]
  for v in (← getLCtx).getFVarIds.reverse do
    let d ← v.getDecl
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if !ty.isAppOfArity rules.relation 4 then continue
    let args := ty.getAppArgs
    if !args[1]!.isAppOf rules.inst then continue
    let dst := args[3]!.consumeMData.headBeta
    let dst ← if dst.isAppOf ``Prod.fst || dst.isProj then withReducible (whnf dst) else pure dst
    es := es.push ⟨d, args[2]!.consumeMData, dst⟩
  return es

/-- Each successful move clears a variable. A surviving dependent
hypothesis or goal can block a move, so backtrack over the context. -/
private def simplifyOne (g : MVarId) (rules : Rules) (es : Array Edge) :
    MetaM (Option MVarId) := do
  for e in es do
    if !e.src.isFVar then continue
    if let some g ← observing? (do
        let g ← g.clear e.decl.fvarId
        g.clear e.src.fvarId!) then return some g
  for e in es do
    if !e.dst.isFVar then continue
    for f in es do
      if e.dst != f.src || e.decl.fvarId == f.decl.fvarId then continue
      if let some g ← observing? (do
          let p ← mkAppM rules.trans #[e.decl.toExpr, f.decl.toExpr]
          let (_,g) ← g.note (← retainedName f.decl) p
          let g ← g.clear e.decl.fvarId
          let g ← g.clear f.decl.fvarId
          g.clear f.src.fvarId!) then return some g
  return none

def refresh (g : MVarId) (rules : Rules) (simplify : Bool) : MetaM MVarId := do
  let mut g ← retire g rules
  while simplify do
    let es ← g.withContext (edges rules)
    let some next ← g.withContext (simplifyOne g rules es) | break
    g := next
  for e in (← g.withContext (edges rules)).reverse do
    if let some head := rules.conversion then
      if !e.dst.isAppOf head then continue
    g ← g.withContext do
      let inst ← mkAppM rules.hint #[e.decl.toExpr]
      return (← g.note (← mkFreshUserName `_relationHint) inst).2
  return g

end DimSum.RelationHints
