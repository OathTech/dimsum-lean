/-
DimSum, dimsum/core (upstream dimsum/base.v at be5a4cc).
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Stdpp.Dom
public import DimSum.Stdpp.FoldOrder
public import Iris.BI.BigOp
public import Iris.BI.Updates
public meta import Iris.ProofMode.Expr
import Iris.ProofMode

/-! Shared constructions and lemmas. Source ranges follow the pinned Rocq file. -/

@[expose] public section

namespace DimSum

open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap

/-! ## Inversion (14–32) -/

meta section
open Lean Meta Elab Tactic

/-- Compare heads before trying to match a supplied prefix. Do not
assign metavariables of the caller while searching for a hypothesis. -/
scoped elab "inv_all_tac " f:term : tactic => withMainContext do
  let p := (← elabTermForApply f false).consumeMData
  liftMetaTactic fun g => g.casesRec fun d => do
    if d.isImplementationDetail then return false
    let t := (← instantiateMVars d.type).consumeMData
    if p.getAppFn.constName? != t.getAppFn.constName? ||
        (!p.getAppFn.isConst && p.getAppFn != t.getAppFn) then return false
    if t.getAppNumArgs < p.getAppNumArgs then return false
    withoutModifyingState do
      isDefEq p (mkAppN t.getAppFn (t.getAppArgs.extract 0 p.getAppNumArgs))

end

/-! ## Selecting a Boolean decision (36–48) -/

meta section
open Lean Meta Elab Tactic

/-- Applications in the current scope. Do not move a bound variable
out from under a binder to form a hypothesis or rewrite. -/
def scopedApps (head : Name) (arity : Nat) (e : Expr) : MetaM (Array Expr) := do
  let (_, xs) ← StateT.run (s := #[]) <| e.forEach fun a => do
    if a.isAppOfArity head arity && !a.hasLooseBVars then
      modify fun xs => xs.push a
  return xs

def selectDecision (pat : Syntax) : TacticM Expr := withMainContext do
  let lctx ← getLCtx
  let mut terms := #[]
  for id in lctx.getFVarIds.reverse do
    let d := lctx.get! id
    unless d.isImplementationDetail do terms := terms.push d.type
  terms := terms.push (← getMainTarget)
  withoutModifyingState <| withNewMCtxDepth do
    let pattern ← Term.elabTerm pat (some (mkSort .zero))
    for t in terms do
      for a in ← scopedApps ``Decidable.decide 2 (← instantiateMVars t) do
        if ← withoutModifyingState (isDefEq pattern a.appFn!.appArg!) then return a
    throwError "no Boolean decision matches {pat}"

def caseDecision (pat : Syntax) (name : Option Name) : TacticM Unit := focus do
  let a ← selectDecision pat
  let (p,inst) := (a.appFn!.appArg!,a.appArg!)
  let g ← getMainGoal
  let h ← g.withContext <| name.getDM (mkFreshUserName `hdec)
  let (yes,no) ← g.byCasesDec p inst h
  let tag ← g.getTag
  let mut goals := []
  for (branch,lemma,suffix) in [(yes,``decide_eq_true,`pos),(no,``decide_eq_false,`neg)] do
    branch.mvarId.setTag (tag ++ suffix)
    setGoals [branch.mvarId]
    withMainContext do
      let pf := mkApp3 (mkConst lemma) p inst (mkFVar branch.fvarId)
      let {ctx,simprocs,..} ← mkSimpContext (← `(tactic| simp only)) false
      let rules ← ctx.simpTheorems.addTheorem (.fvar branch.fvarId) pf ctx.indexConfig
      discard <| simpLocation (ctx.setSimpTheorems rules) simprocs none .wildcard
    goals := goals ++ (← getGoals)
  setGoals goals

scoped elab "case_bool_decide " colGt pat:term " as " h:ident : tactic => caseDecision pat h.getId
scoped elab "case_bool_decide " colGt pat:term : tactic => caseDecision pat none
scoped macro "case_bool_decide" : tactic => `(tactic| case_bool_decide _)

end

/-! ## Construction (50–52) -/

meta section
open Lean Meta Elab Tactic

scoped elab "econs " idx:num : tactic => withMainContext do
  liftMetaTactic fun g => do
    let target ← g.getType'
    let .const ind levels := target.getAppFn | throwError "expected an inductive goal"
    let ctors := (← getConstInfoInduct ind).ctors
    let n := idx.getNat
    let some ctor := if n == 0 then none else ctors[n - 1]? |
      throwError "constructor number {n} is outside 1 through {ctors.length}"
    g.apply (mkConst ctor levels)

end

scoped macro "inv_all " f:term : tactic => `(tactic| inv_all_tac $f)
scoped macro &"inv" "/= " h:ident : tactic =>
  `(tactic| (cases $h:ident <;> injections <;> subst_vars <;>
    (try dsimp only at *)))
scoped macro "inv_all" "/= " f:term : tactic =>
  `(tactic| (inv_all_tac $f <;> injections <;> subst_vars <;>
    (try dsimp only at *)))
scoped macro "econs" : tactic => `(tactic| constructor!)

/-! ## Set simplification (54–58) -/

section
variable {K S} [Iris.Std.Set S K] {s t : S}

theorem set_disjoint_iff : s ## t ↔ ∀ i, ¬(i ∈ s ∧ i ∈ t) := Iff.rfl

theorem set_subset_iff : s ⊆ t ↔ ∀ i, i ∈ s → i ∈ t := Iff.rfl

end

scoped macro "fast_set_solver" : tactic =>
  `(tactic| solve
    | (try apply LawfulSet.ext)
      simp (config := {failIfUnchanged := false}) only
        [set_disjoint_iff,not_and,set_subset_iff,LawfulSet.mem_insert,mem_singleton,mem_union,mem_inter,
         mem_diff,mem_empty,mem_dom_set,Option.isSome_iff_ne_none,List.mem_append,List.mem_cons,
         List.not_mem_nil,Option.toList_some,Option.toList_none] at * <;>
        grind only)

/-! ## Open application followed by generalization (60–61) -/

open Lean Meta Elab Tactic in
scoped elab "exploit " x:term : tactic => withMainContext do
  let g ← getMainGoal
  let (f,holes) ← elabTermWithHoles x none `exploit
  unless holes.isEmpty do throwError "provide a term before inferring the remaining arguments"
  let (args,bis,_) ← forallMetaTelescopeReducing (← inferType f)
  postprocessAppMVars `exploit g args bis (allowSynthFailures := true)
  appendParentTag g args bis
  let (ids,g) ← g.generalize #[{expr := mkAppN f args}]
  let (_,cont) ← g.revert ids
  -- As in std++'s ogeneralize*, later obligations can determine earlier
  -- arguments. Keep every unresolved argument visible after the continuation.
  let goals ← (args.toList.map (·.mvarId!)).filterM fun h => do
    return !(← h.isAssigned)
  let types ← (cont :: goals).mapM fun h => do instantiateMVars (← h.getType)
  let (waiting,ready) := goals.partition fun h => types.any (·.containsMVar h)
  replaceMainGoal (ready ++ cont :: waiting)

/-! ## Specializing a uniquely determined argument (63–73) -/

meta section
open Lean Meta Elab Tactic

/-- Separate witness search from the uniqueness test. The latter gets
only the variables in the candidate and its predicate. In particular a
local assertion of uniqueness must not make the test pass. -/
def trySpecialize (d : LocalDecl) : TacticM Unit := do
  let .forallE n ty body _ := (← instantiateMVars d.type).consumeMData | failure
  let .forallE _ p _ _ := body.consumeMData | failure
  unless p.hasLooseBVar 0 do failure
  let g ← getMainGoal
  let applied ← withNewMCtxDepth do
    let x ← mkFreshExprMVar ty
    let hx ← mkFreshExprSyntheticOpaqueMVar (p.instantiate1 x)
    setGoals [hx.mvarId!]
    evalTactic (← `(tactic| solve
      | assumption
      | rfl
      | constructor! <;> first | assumption | rfl | exact True.intro))
    let x ← instantiateMVars x
    let hx ← instantiateMVars hx
    if x.hasExprMVar || hx.hasExprMVar then failure
    let unique ← withLocalDeclD n ty fun y => do
      mkForallFVars #[y] (← mkArrow (p.instantiate1 y) (← mkEq y x))
    let u ← mkFreshExprSyntheticOpaqueMVar unique
    let u ← u.mvarId!.tryClearMany (← getLCtx).getFVarIds
    setGoals [u]
    evalTactic (← `(tactic| solve
      | exact fun _ h => h
      | exact fun _ h => Eq.symm h
      | grind only))
    -- A successor of a concrete module may have type Nat where the
    -- eliminator expects m.m_state. Preserve the binder type for cases.
    let x ← if (← inferType x) == ty then pure x else mkExpectedTypeHint x ty
    return mkApp2 d.toExpr x hx
  let g' := (← g.replace d.fvarId applied (← inferType applied).headBeta).mvarId
  if (← g'.getDecl).lctx.contains d.fvarId then failure
  setGoals [g']

scoped elab "specialize_one_hyp" : tactic => focus <| withMainContext do
  let lctx ← getLCtx
  for id in lctx.getFVarIds.reverse do
    let d := lctx.get! id
    unless d.isImplementationDetail do
      if ← tryTactic (trySpecialize d) then return
  failure

end

scoped macro "specialize_hyps" : tactic => `(tactic| focus repeat specialize_one_hyp)

/-! ## Destructing hypotheses (75–91) -/

meta section
open Lean Meta Elab Tactic

/-- A no-op must stop repetition. Keep sibling goals out of the callback. -/
def withProgress (fallback : Syntax) : TacticM Unit := focus do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  evalTactic fallback
  for next in ← getGoals do
    if next == g then failure
    if ty == (← instantiateMVars (← next.getType)) &&
        (← g.getDecl).lctx.getFVarIds == (← next.getDecl).lctx.getFVarIds then failure

/-- A pair can be hidden under a match in a hypothesis. Only split the
scrutinee, and leave an unrelated product variable intact. -/
def matchedPair? (e : Expr) : MetaM (Option FVarId) := do
  let env ← getEnv
  let lctx ← getLCtx
  let pair? (a : Expr) := a.fvarId?.filter fun id =>
    (lctx.find? id).any fun d => d.type.consumeMData.isAppOf ``Prod
  let findPair (a : Expr) : Option FVarId := do
    let some name := a.getAppFn.constName? | none
    let info ← Meta.getMatcherInfoCore? env name
    let i := info.getFirstDiscrPos
    let x ← a.getAppArgs[i]?
    pair? x.consumeMData
  let some a := e.find? (fun a => (findPair a).isSome) | return none
  return findPair a

def destructOne : TacticM Unit := withMainContext do
  let mut pairs := []
  let mut existentials := []
  let mut conjunctions := []
  let mut disjunctions := []
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if let some id ← matchedPair? t then pairs := id :: pairs
    let t := (← whnfCore t).consumeMData
    if t.isAppOf ``Exists then existentials := d.fvarId :: existentials
    if t.isAppOf ``And then conjunctions := d.fvarId :: conjunctions
    if t.isAppOf ``Or then disjunctions := d.fvarId :: disjunctions
  for id in pairs ++ existentials ++ conjunctions ++ disjunctions do
    if ← tryTactic (liftMetaTactic fun g => do return (← g.cases id).toList.map (·.mvarId)) then
      return
  failure

scoped elab "destruct_step " tac:tactic : tactic => focus do
  if ← tryTactic destructOne then return
  if ← tryTactic (withProgress (← `(tactic| (injections; subst_vars)))) then return
  withProgress tac

end

scoped macro "destruct_go " tac:tactic : tactic =>
  `(tactic| focus repeat' destruct_step $tac:tactic)
scoped macro "destruct!" : tactic => `(tactic| destruct_go fail)
scoped macro "destruct!" "/=" : tactic => `(tactic| destruct_go (dsimp only at *))

/-! ## Markers used by the splitting tactic (111–121) -/

@[rocq_alias dimsum.core.base.SplitAssumeInj]
class SplitAssumeInj {A B : Type _} (R : A → A → Prop) (S : B → B → Prop) (f : A → B) : Prop where
  split_assume_inj : True

attribute [rocq_alias dimsum.core.base.split_assume_inj] SplitAssumeInj.split_assume_inj

@[rocq_alias dimsum.core.base.split_assume_inj_inj]
instance split_assume_inj_inj (A B : Type _) (R : A → A → Prop) (S : B → B → Prop)
    (f : A → B) [Inj R S f] : SplitAssumeInj R S f := ⟨trivial⟩

@[rocq_alias dimsum.core.base.SplitAssumeInj2]
class SplitAssumeInj2 {A B C : Type _} (R₁ : A → A → Prop) (R₂ : B → B → Prop)
    (S : C → C → Prop) (f : A → B → C) : Prop where
  split_assume_inj2 : True

attribute [rocq_alias dimsum.core.base.split_assume_inj2] SplitAssumeInj2.split_assume_inj2

@[rocq_alias dimsum.core.base.split_assume_inj2_inj2]
instance split_assume_inj2_inj2 (A B C : Type _) (R₁ : A → A → Prop) (R₂ : B → B → Prop)
    (S : C → C → Prop) (f : A → B → C) [Inj2 R₁ R₂ S f] :
    SplitAssumeInj2 R₁ R₂ S f := ⟨trivial⟩

@[rocq_alias dimsum.core.base.SplitAssumeInj3]
class SplitAssumeInj3 {A B C D : Type _} (R₁ : A → A → Prop) (R₂ : B → B → Prop)
    (R₃ : C → C → Prop) (S : D → D → Prop) (f : A → B → C → D) : Prop where
  split_assume_inj3 : True

attribute [rocq_alias dimsum.core.base.split_assume_inj3] SplitAssumeInj3.split_assume_inj3

/-- Rocq generalizes the undeclared `Inj3` itself. It is a parameter of the theorem. -/
@[rocq_alias dimsum.core.base.split_assume_inj3_inj3]
theorem split_assume_inj3_inj3 (A B C D : Type _) (R₁ : A → A → Prop) (R₂ : B → B → Prop)
    (R₃ : C → C → Prop) (S : D → D → Prop) (f : A → B → C → D)
    {Inj3 : (A → A → Prop) → (B → B → Prop) → (C → C → Prop) → (D → D → Prop) →
      (A → B → C → D) → Sort _} {_h : Inj3 R₁ R₂ R₃ S f} :
    SplitAssumeInj3 R₁ R₂ R₃ S f := ⟨trivial⟩

/-- These rules use the markers to select congruences, never to infer injectivity. -/
theorem SplitAssumeInj.congr {A B : Type _} {f : A → B} [SplitAssumeInj Eq Eq f]
    {a a' : A} (ha : a = a') : f a = f a' := congrArg f ha

theorem SplitAssumeInj2.congr {A B C : Type _} {f : A → B → C} [SplitAssumeInj2 Eq Eq Eq f]
    {a a' : A} {b b' : B} (ha : a = a') (hb : b = b') : f a b = f a' b' := by
  cases ha
  cases hb
  rfl

theorem SplitAssumeInj3.congr {A B C D : Type _} {f : A → B → C → D}
    [SplitAssumeInj3 Eq Eq Eq Eq f] {a a' : A} {b b' : B} {c c' : C}
    (ha : a = a') (hb : b = b') (hc : c = c') : f a b c = f a' b' c' := by
  cases ha
  cases hb
  cases hc
  rfl

theorem split_some {A : Type _} {o : Option A} {a b : A}
    (h : o = some a) (he : a = b) : o = some b := h.trans (congrArg some he)

meta section
open Lean Meta Elab Tactic

/-- At a disjunction, a still undetermined witness cannot refute either branch. -/
scoped elab "split_or_false" : tactic => withMainContext do
  liftMetaTactic fun g => do
    let mut ids := #[]
    for d in ← getLCtx do
      if (← instantiateMVars d.type).hasExprMVar then ids := ids.push d.fvarId
    return [← g.tryClearMany ids]
  evalTactic (← `(tactic| contradiction))

end

scoped macro "split_or" : tactic =>
  `(tactic| first
    | (refine (or_iff_right ?_).mpr ?_; intro; destruct! <;> split_or_false)
    | (refine (or_iff_left ?_).mpr ?_; intro; destruct! <;> split_or_false))

meta section
open Lean Meta Elab Tactic

scoped elab "split_step" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  if target.isAppOf ``Exists then return ← evalTactic (← `(tactic| apply Exists.intro))
  if target.isAppOf ``And then return ← evalTactic (← `(tactic| apply And.intro))
  if target.isForall then
    let p := target.bindingDomain!.consumeMData
    if p.isConstOf ``True || p.eq?.any fun (_,x,y) => x == y then
      return ← evalTactic (← `(tactic| intro _))
  if target.isAppOf ``Or then
    return ← evalTactic (← `(tactic| split_or))
  unless ← isProp target do failure
  unless target.hasExprMVar do
    if ← tryTactic (evalTactic (← `(tactic| first | assumption | rfl | exact True.intro))) then return
  let some (_,x,y) := target.eq? | failure
  if x.isMVar || y.isMVar then return ← evalTactic (← `(tactic| rfl))
  if target.hasExprMVar && x.getAppFn == y.getAppFn && (← isConstructorApp x) then
    return ← evalTactic (← `(tactic| congr 1))
  if y.isAppOf ``Option.some && (← tryTactic (evalTactic (← `(tactic| (apply split_some; assumption))))) then
    return
  unless x.isApp && y.isApp do failure
  evalTactic (← `(tactic| first
    | apply SplitAssumeInj3.congr
    | apply SplitAssumeInj2.congr
    | apply SplitAssumeInj.congr))

def splitStep (tac : Syntax) : TacticM Unit := withMainContext do
  if ← tryTactic (evalTactic (← `(tactic| split_step))) then return
  -- At a disjunction the source commits to split_or, even when neither side is impossible.
  if (← instantiateMVars (← getMainTarget)).consumeMData.isAppOf ``Or then failure
  withProgress tac

scoped elab "split_step " colGt "(" tac:tacticSeq ")" : tactic => splitStep tac

end

scoped macro "split_tac " tac:tactic : tactic =>
  `(tactic| focus repeat repeat1' split_step ($tac:tactic))

/-- Repeat after later conjuncts have determined earlier existential witnesses. -/
scoped macro "split!" : tactic => `(tactic| split_tac fail)

/-! ## Total lookup and map simplification (171–202) -/

meta section
open Lean Meta Elab Tactic Lean.Parser.Tactic

/-- Normalize updates first, then index the remaining lookup equations by
their local declarations. The simplifier omits a rule when simplifying
its own source. Closed values can also occur on the left of a lookup. -/
def simplifyLookups (totalOnly : Bool) (disch : TSyntax ``Lean.Parser.Tactic.discharger) : TacticM Unit := focus do
  let base ← if totalOnly then
    `(tactic| simp (config := {failIfUnchanged := false}) $disch:discharger
      only [lookup_total_insert_eq,lookup_total_insert_ne,insert_insert_same])
  else
    `(tactic| simp (config := {failIfUnchanged := false}) $disch:discharger
      only [lookup_total_insert_eq,lookup_total_insert_ne,insert_insert_same,get?_empty,
        get?_insert_eq rfl,get?_insert_eq,get?_insert_ne,get?_delete_eq rfl,get?_delete_ne,
        Option.some.injEq,
        reduceCtorEq,Int.reduceAdd,id_eq])
  let {ctx,simprocs,dischargeWrapper,..} ← withMainContext do mkSimpContext base false
  dischargeWrapper.with fun discharge? => do
    discard <| simpLocation ctx simprocs discharge? .wildcard
    if (← getGoals).isEmpty then return
    withMainContext do
      let mut rules := ctx.simpTheorems
      let mut seen : ExprSet := {}
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let some (_,a,b) := (← instantiateMVars d.type).consumeMData.eq? | continue
        let pf ←
          if a.isAppOf ``Iris.Std.PartialMap.get? && b.isAppOf ``Option.some then
            -- A partial lookup need not have an inhabited value type.
            let some pf ← observing? (mkAppM ``lookup_total_correct
              #[a.appFn!.appArg!,a.appArg!,b.appArg!,d.toExpr]) | continue
            pure pf
          else if a.isAppOf ``Iris.Std.PartialMap.getD then
            pure d.toExpr
          else if b.isAppOf ``Iris.Std.PartialMap.getD && !a.hasFVar && !a.hasExprMVar then
            mkEqSymm d.toExpr
          else continue
        let some (_,lhs,rhs) := (← instantiateMVars (← inferType pf)).eq? | throwError "expected a lookup equality"
        -- Keep one orientation, even when reverse equations are present.
        if seen.contains lhs || (rhs.find? fun e => e == lhs || seen.contains e).isSome then continue
        seen := seen.insert lhs
        rules ← rules.addTheorem (.fvar d.fvarId) pf ctx.indexConfig
      discard <| simpLocation (ctx.setSimpTheorems rules) simprocs discharge? .wildcard

scoped elab "simpl_map_total" t:Lean.Parser.Tactic.discharger : tactic =>
  simplifyLookups true t

scoped elab "simplify_map_eq'" t:Lean.Parser.Tactic.discharger : tactic =>
  simplifyLookups false t

scoped macro "simplify_map_eq'" "/=" t:Lean.Parser.Tactic.discharger : tactic =>
  `(tactic| ((try dsimp only at *) <;> simplify_map_eq' $t:discharger))

scoped macro "simplify_map_eq'" "/=" : tactic =>
  `(tactic| simplify_map_eq'/= (disch := first | assumption | decide))

scoped macro "simplify_map_eq'" : tactic =>
  `(tactic| simplify_map_eq' (disch := first | assumption | decide))

end

/-! ## Sorting closed writes by positive key (204–212) -/

theorem insert_ordered {K V M} [LawfulPartialMap M K] [Stdpp.FoldCode K]
    {m : M V} {i j : K} {x y : V}
    (h : (Stdpp.FoldCode.code i).toNat < (Stdpp.FoldCode.code j).toNat) :
    <[j := y]> (<[i := x]> m) = <[i := x]> (<[j := y]> m) :=
  insert_insert_comm fun e => by subst j; exact (Nat.lt_irrefl _) h

meta section
open Lean Meta Elab Tactic

/-- Pick an out-of-order pair of writes. A rewrite under a binder is
allowed only if its entire redex is in scope here. -/
def nextInsertSwap (e : Expr) : MetaM (Option Expr) := do
  for a in ← scopedApps ``PartialMap.insert 7 e do
    let #[mty,k,_,v,b,j,y] := a.getAppArgs | continue
    unless b.isAppOfArity ``PartialMap.insert 7 do continue
    let #[_,_,_,_,m,i,x] := b.getAppArgs | continue
    if i.hasFVar || j.hasFVar || i.hasExprMVar || j.hasExprMVar then continue
    let some rule ← observing? (mkAppOptM ``insert_ordered
      #[k,v,mty,none,none,m,i,j,x,y]) | continue
    let p := (← inferType rule).bindingDomain!
    if ← withTransparency .all <| isDefEq (← mkDecide p) (mkConst ``Bool.true) then
      return some (mkApp rule (← mkDecideProof p))
  return none

scoped elab "sort_map_insert" : tactic => withMainContext do
  let mut g ← getMainGoal
  while true do
    let t ← instantiateMVars (← g.getType)
    let some pf ← nextInsertSwap t | break
    let r ← g.rewrite t pf
    unless r.mvarIds.isEmpty do throwError "unresolved map commutation premises"
    g ← g.replaceTargetEq r.eNew r.eqProof
  replaceMainGoal [g]

end

/-! ## Decisions from lookups and disjoint sets (214–222) -/

section
variable {K V M S} [LawfulFiniteMap M K] [LawfulSet S K] {i : K} {m : M V}

/-- The two directions used by the `simpl_map_decide` discharger. -/
theorem mem_dom_of_some {v : V} (h : m !! i = some v) : i ∈ (FiniteMap.dom_set m : S) :=
  mem_dom_set.mpr (Option.isSome_of_eq_some h)

theorem not_mem_dom_of_none (h : m !! i = none) : i ∉ (FiniteMap.dom_set m : S) :=
  mt mem_dom_set.mp (Option.not_isSome_iff_eq_none.mpr h)

theorem not_mem_of_disjoint_left {s t : S} (hd : s ## t) (hi : i ∈ t) : i ∉ s :=
  fun h => hd i ⟨h,hi⟩

theorem not_mem_of_disjoint_right {s t : S} (hd : s ## t) (hi : i ∈ s) : i ∉ t :=
  fun h => hd i ⟨hi,h⟩

end

open Lean Meta Elab Tactic in
scoped elab "map_decide_side" : tactic => withMainContext do
  if ← tryTactic (evalTactic (← `(tactic| assumption))) then return
  -- Limit backtracking to lookups, membership and disjointness facts.
  -- Arbitrary implications in the context are not decision rules.
  let mut facts := []
  for d in ← getLCtx do
    let t := d.type.consumeMData
    if t.isEq || t.isAppOf ``Membership.mem || t.isAppOf ``Iris.Std.Disjoint.disjoint then
      facts := d.toExpr :: facts
  let rules := [``mem_dom_of_some,``not_mem_dom_of_none,
    ``not_mem_of_disjoint_left,``not_mem_of_disjoint_right]
  liftMetaTactic fun g => Meta.SolveByElim.solveByElim
    {symm := false, exfalso := false, intro := false, constructor := false}
    (rules.map fun n => mkConstWithFreshMVarLevels n) (fun _ => pure facts) [g]

scoped macro "simpl_map_decide" : tactic =>
  `(tactic| simp (config := {failIfUnchanged := false}) (disch := map_decide_side)
    only [decide_eq_true,decide_eq_false,ite_eq_left,ite_eq_right,dite_eq_left,dite_eq_right])

/-! ## Proof-mode decomposition (224–258) -/

meta section
open Lean Meta Elab Tactic Iris.ProofMode

/-- Equate the values in two successful lookups before substitution. -/
scoped elab "simplify_some" : tactic => withMainContext do
  let mut seen : ExprMap (Expr × Expr) := {}
  let mut g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_,lhs,rhs) := (← instantiateMVars d.type).consumeMData.eq? | continue
    unless rhs.isAppOf ``Option.some do continue
    if let some (v,h) := seen[lhs]? then
      if rhs != v then
        let eq ← mkAppM ``Option.some.inj #[← mkEqTrans (← mkEqSymm h) d.toExpr]
        let (_,g') ← (← g.assert (← mkFreshUserName `heq) (← inferType eq) eq).intro1P
        g ← g'.tryClear d.fvarId
    else seen := seen.insert lhs (rhs,d.toExpr)
  replaceMainGoal [g]

/-- One elimination in the proof-mode context. A later binding with the
same name hides a hypothesis from `icases`. -/
scoped elab "iDestructSome" : tactic => withMainContext do
  let some ctx := parseIrisGoal? (← instantiateMVars (← getMainTarget)) | failure
  let some _ ← ctx.hyps.findM? fun name id _ P => do
    let ty := P.consumeMData
    let h := mkIdent name
    let tac ←
      if ty.isAppOf ``Iris.BI.BIBase.pure then
        if ty.appArg!.isConstOf ``False then `(tactic| icases $h:ident with ⟨⟩)
        else if ty.appArg!.isConstOf ``True then `(tactic| icases $h:ident with -)
        else `(tactic| icases $h:ident with %_)
      else if ty.isAppOf ``Iris.BI.BIBase.emp then `(tactic| icases $h:ident with -)
      else if ty.isAppOf ``Iris.BI.BIBase.sep then `(tactic| icases $h:ident with ⟨_, _⟩)
      else if ty.isAppOf ``Iris.BI.BIBase.exists then `(tactic| icases $h:ident with ⟨%_, _⟩)
      else if ty.isAppOf ``Iris.BI.intuitionistically then `(tactic| icases $h:ident with #_)
      else return false
    unless (ctx.hyps.find? name).any (fun (id',_) => id' == id) do return false
    tryTactic (evalTactic tac)
    | failure

/-- Delegate separation to `FromAnd`. The caller supplies a resource
partition when the two subgoals cannot share the context. -/
def iSplitStep (fallback : Syntax) : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some ctx := parseIrisGoal? target | return ← splitStep fallback
  let ty := ctx.goal.consumeMData
  if ty.isAppOf ``Iris.BI.BIBase.exists then return ← evalTactic (← `(tactic| iexists _))
  if ty.isAppOf ``Iris.BI.BIBase.sep then return ← evalTactic (← `(tactic| isplit))
  if ty.isAppOf ``Iris.BI.BIBase.pure then return ← evalTactic (← `(tactic| ipureintro))
  unless target.hasExprMVar do
    if ← tryTactic (evalTactic (← `(tactic| itrivial))) then return
  withProgress fallback

scoped elab "iSplit_step" : tactic => do iSplitStep (← `(tactic| fail))

scoped elab "iSplit_step " colGt "(" tac:tacticSeq ")" : tactic => do iSplitStep tac

end

scoped macro "iSplit_tac " tac:tactic : tactic =>
  `(tactic| focus repeat repeat1' iSplit_step ($tac:tactic))

scoped macro "iDestruct?" : tactic => `(tactic| focus repeat iDestructSome)
scoped macro "iDestruct!" : tactic =>
  `(tactic| focus
    iDestruct? <;> simplify_some <;> injections <;> subst_vars
    all_goals repeat (iDestructSome <;> simplify_some <;> injections <;> subst_vars))
scoped macro "iIntros!" : tactic => `(tactic| (iintro ** <;> iDestruct!))
scoped macro "iSplit!" : tactic => `(tactic| iSplit_tac fail)

/-! ## SqSupsetEq (260–277) -/

@[rocq_alias dimsum.core.base.SqSupsetEq]
class SqSupsetEq (A : Type _) where
  sqsupseteq : A → A → Prop

attribute [rocq_alias dimsum.core.base.sqsupseteq] SqSupsetEq.sqsupseteq

export SqSupsetEq (sqsupseteq)
scoped infix:50 " ⊒ " => sqsupseteq
scoped notation "(" "⊒" ")" => sqsupseteq
scoped notation "(" x:51 " ⊒." ")" => sqsupseteq x
scoped notation "(" ".⊒ " y ")" => fun x => sqsupseteq x y
scoped notation:50 x:51 " ⊒@{" A "} " y:51 => @sqsupseteq A _ x y
scoped notation "(" "⊒@{" A "}" ")" => @sqsupseteq A _

/-! ## Weak union (280–309) -/

@[rocq_alias dimsum.core.base.map_union_weak]
def map_union_weak {K M} [PartialMap M K] {A} (m₁ m₂ : M A) :=
  bindAlter (fun i v => some ((m₁ !! i).getD v)) m₂

section WeakUnion
variable {K M A} [LawfulFiniteMap M K]

@[rocq_alias dimsum.core.base.map_union_weak_insert]
theorem map_union_weak_insert (m₁ m₂ : M A) (i : K) (x : A) :
    map_union_weak (<[i := x]> m₁) m₂ = alter (fun _ => x) i (map_union_weak m₁ m₂) := by
  apply equiv_iff_eq.mp
  intro j
  unfold map_union_weak
  rw [get?_bindAlter]
  by_cases h : i = j
  · subst j
    rw [get?_insert_eq rfl, lookup_alter_eq, get?_bindAlter]
    cases m₂ !! i <;> rfl
  · rw [get?_insert_ne h, lookup_alter_ne _ _ h, get?_bindAlter]

@[rocq_alias dimsum.core.base.map_union_weak_empty]
theorem map_union_weak_empty (m : M A) : map_union_weak ∅ m = m := by
  apply equiv_iff_eq.mp
  intro i
  rw [map_union_weak, get?_bindAlter, get?_empty]
  cases m !! i <;> rfl

@[rocq_alias dimsum.core.base.map_union_weak_dom_eq]
theorem map_union_weak_dom_eq (m₁ m₂ : M A) :
    dom (map_union_weak m₁ m₂) = dom m₂ := by
  funext i
  unfold dom map_union_weak
  rw [get?_bindAlter]
  cases m₂ !! i <;> rfl

end WeakUnion

/-! ## Fresh maps (312–352) -/

section FreshMap
variable {A SA} [LawfulFiniteSet SA A] [Stdpp.FoldCode A] {B SB} [LawfulFiniteSet SB B]
  [Infinite B] {M} [LawfulFiniteMap M A]

@[rocq_alias dimsum.core.base.fresh_map]
def fresh_map (S : SA) (X : SB) : M B :=
  ofList ((Stdpp.elements S).zip (fresh_list (Stdpp.elements S).length X))

private theorem fresh_keys (S : SA) (X : SB) :
    NoDupKeys ((Stdpp.elements S).zip (fresh_list (Stdpp.elements S).length X)) := by
  unfold NoDupKeys
  rw [List.map_fst_zip (by simp only [length_fresh_list, Nat.le_refl])]
  exact Stdpp.elements_nodup S

@[rocq_alias dimsum.core.base.fresh_map_lookup_Some]
theorem fresh_map_lookup_Some (S : SA) (X : SB) (i : A) (x : B) :
    (fresh_map S X : M B) !! i = some x → i ∈ S ∧ x ∉ X := by
  classical
  rw [fresh_map, ← mem_ofList (fresh_keys S X)]
  intro h
  have ⟨hi, hx⟩ := List.of_mem_zip h
  exact ⟨Stdpp.mem_elements.mp hi, fresh_list_is_fresh hx⟩

@[rocq_alias dimsum.core.base.fresh_map_lookup_None]
theorem fresh_map_lookup_None (S : SA) (X : SB) (i : A) :
    (fresh_map S X : M B) !! i = none ↔ i ∉ S := by
  classical
  let l := (Stdpp.elements S).zip (fresh_list (Stdpp.elements S).length X)
  have hkeys : l.map Prod.fst = Stdpp.elements S :=
    List.map_fst_zip (by simp only [length_fresh_list, Nat.le_refl])
  constructor
  · intro h hi
    have hi' : i ∈ l.map Prod.fst := hkeys.symm ▸ Stdpp.mem_elements.mpr hi
    obtain ⟨⟨k, v⟩, hv, rfl⟩ := List.mem_map.mp hi'
    have he : (fresh_map S X : M B) !! k = some v := get?_ofList_some hv (fresh_keys S X)
    cases h.symm.trans he
  · intro h
    apply get?_ofList_none _ (fresh_keys S X)
    rintro ⟨x, hx⟩
    exact h (Stdpp.mem_elements.mp (List.of_mem_zip hx).1)

@[rocq_alias dimsum.core.base.fresh_map_lookup_is_Some]
theorem fresh_map_lookup_is_Some (S : SA) (X : SB) (i : A) :
    ((fresh_map S X : M B) !! i).isSome ↔ i ∈ S := by
  rw [← Option.ne_none_iff_isSome, Ne, fresh_map_lookup_None, Classical.not_not]

@[rocq_alias dimsum.core.base.fresh_map_bij]
theorem fresh_map_bij (S : SA) (X : SB) (i₁ i₂ : A) (j : B) :
    (fresh_map S X : M B) !! i₁ = some j →
    (fresh_map S X : M B) !! i₂ = some j → i₁ = i₂ := by
  classical
  unfold fresh_map
  rw [← mem_ofList (fresh_keys S X), ← mem_ofList (fresh_keys S X)]
  intro h₁ h₂
  let l := (Stdpp.elements S).zip (fresh_list (Stdpp.elements S).length X)
  have hn : NoDupKeys (l.map Prod.swap) := by
    change ((l.map Prod.swap).map Prod.fst).Nodup
    rw [List.map_map]
    change (l.map Prod.snd).Nodup
    rw [show l.map Prod.snd = fresh_list (Stdpp.elements S).length X from
      List.map_snd_zip (by simp only [length_fresh_list, Nat.le_refl])]
    exact NoDup_fresh_list _ _
  exact noDupKeys_inj hn (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)

end FreshMap

@[rocq_alias dimsum.core.base.codom]
def codom {K M A S} [LawfulFiniteMap M K] [Stdpp.FoldCode K] [LawfulFiniteSet S A] (m : M A) : S :=
  LawfulSet.ofList ((Stdpp.map_to_list m).map Prod.snd)

/-! ## Filtering, images and currying (358–412) -/

@[rocq_alias dimsum.core.base.map_lookup_filter_true]
theorem map_lookup_filter_true {K M} [LawfulFiniteMap M K] {A} (P : K × A → Prop)
    [DecidablePred P] (m : M A) (i : K) :
    (∀ x, m !! i = some x → P (i, x)) →
      PartialMap.filter (fun k v => decide (P (k, v))) m !! i = m !! i := by
  intro h
  rw [get?_filter]
  cases hx : m !! i with
  | none => rfl
  | some x => simp [h x hx]

@[rocq_alias dimsum.core.base.map_img_insert_L]
theorem map_img_insert_L {K M} [LawfulFiniteMap M K] {A S} [LawfulSet S A]
    (m : M A) (i : K) (x : A) :
    (map_img (<[i := x]> m) : S) = {x} ∪ map_img (PartialMap.delete m i) := by
  classical
  apply LawfulSet.ext
  intro y
  simp only [elem_of_map_img, mem_union, mem_singleton, get?_insert_some_iff, get?_delete_some_iff]
  constructor
  · rintro ⟨j, ⟨_, rfl⟩ | h⟩
    · exact .inl rfl
    · exact .inr ⟨j, h⟩
  · rintro (rfl | ⟨j, h⟩)
    · exact ⟨i, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨j, .inr h⟩

section Curry
variable {I M} [LawfulFiniteMap M I] {J N} [LawfulFiniteMap N J]
  {A P} [LawfulFiniteMap P (I × J)]

@[rocq_alias dimsum.core.base.lookup_gmap_curry_Some]
theorem lookup_gmap_curry_Some (m : P A) (i : I) (x : N A) :
    (map_curry m : M (N A)) !! i = some x ↔ x ≠ ∅ ∧ ∀ j, x !! j = m !! (i,j) := by
  constructor
  · intro h
    refine ⟨map_curry_non_empty m i x h, fun j => ?_⟩
    rw [← lookup_map_curry (M := M) (N := N), h]; rfl
  · rintro ⟨hne, hj⟩
    cases h : (map_curry m : M (N A)) !! i with
    | some r =>
      congr 1
      apply equiv_iff_eq.mp
      intro j
      rw [hj, ← lookup_map_curry (M := M) (N := N), h]; rfl
    | none =>
      have hm := (lookup_map_curry_None m i).mp h
      exact (hne (eq_empty_iff.mpr fun j => (hj j).trans (hm j))).elim

@[rocq_alias dimsum.core.base.lookup_total_gmap_curry]
theorem lookup_total_gmap_curry (m : P A) (i : I) (j : J) :
    (((map_curry m : M (N A)) !! i).getD ∅) !! j = m !! (i,j) := by
  rw [← lookup_map_curry (M := M) (N := N)]
  cases (map_curry m : M (N A)) !! i with
  | none => exact get?_empty j
  | some => rfl

end Curry

@[rocq_alias dimsum.core.base.insert_union_r_Some]
theorem insert_union_r_Some {K M} [LawfulFiniteMap M K] {A} (m₁ m₂ : M A) (i : K) (x : A) :
    (m₁ !! i).isSome → m₁ ∪ m₂ = m₁ ∪ (<[i := x]> m₂) := by
  intro h
  apply equiv_iff_eq.mp
  intro j
  rw [get?_union, get?_union]
  by_cases he : i = j
  · subst j
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    rw [hv]; rfl
  · rw [get?_insert_ne he]

/-- The injection is only required on keys in the map. -/
@[rocq_alias dimsum.core.base.lookup_kmap_Some_strong]
theorem lookup_kmap_Some_strong {I M} [LawfulFiniteMap M I] {J N} [LawfulFiniteMap N J]
    (f : I → J) {A} (m : M A) (j : J) (x : A) :
    (∀ a b, (m !! a).isSome → (m !! b).isSome → f a = f b → a = b) →
    ((FiniteMap.kmap f m : N A) !! j = some x ↔ ∃ i, j = f i ∧ m !! i = some x) := by
  classical
  unfold FiniteMap.kmap
  refine map_list_ind (M := M) (A := A) (fun m l =>
    (∀ a b, (m !! a).isSome → (m !! b).isSome → f a = f b → a = b) →
    ((ofList (l.map fun p => (f p.1, p.2)) : N A) !! j = some x ↔
      ∃ i, j = f i ∧ m !! i = some x)) ?_ ?_ m
  · simp [ofList, get?_empty]
  intro k v m l hk ih hinj
  have incl (a : I) (ha : (m !! a).isSome) : ((<[k := v]> m) !! a).isSome := by
    rw [get?_insert]
    split <;> simp [ha]
  have ht := ih (fun a b ha hb => hinj a b (incl a ha) (incl b hb))
  rw [List.map_cons, ofList_cons, get?_insert_some_iff, ht]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨_, i, rfl, hi⟩)
    · exact ⟨k, rfl, get?_insert_eq rfl⟩
    · have hne : k ≠ i := by rintro rfl; simp [hk] at hi
      exact ⟨i, rfl, (get?_insert_ne hne).trans hi⟩
  · rintro ⟨i, rfl, hi⟩
    rcases get?_insert_some_iff.mp hi with ⟨rfl, rfl⟩ | ⟨hne, hm⟩
    · exact .inl ⟨rfl, rfl⟩
    · refine .inr ⟨fun he => hne (hinj k i ?_ (Option.isSome_of_eq_some hi) he), i, rfl, hm⟩
      exact Option.isSome_of_eq_some (get?_insert_eq rfl)

section Alter
variable {K M} [LawfulFiniteMap M K] {A}

@[rocq_alias dimsum.core.base.insert_alter]
theorem insert_alter (m : M A) (i : K) (x : A) (f : A → A) :
    (<[i := x]> (alter f i m)) = <[i := x]> m := by
  unfold alter
  cases m !! i with
  | none => rfl
  | some => exact insert_insert_same

@[rocq_alias dimsum.core.base.alter_eq_insert]
theorem alter_eq_insert (m : M A) (i : K) (f : A → A) (x : A) :
    m !! i = some x → alter f i m = <[i := f x]> m := by
  intro h
  rw [alter, h]

@[rocq_alias dimsum.core.base.alter_eq_insert_const]
theorem alter_eq_insert_const (m : M A) (i : K) (x : A) :
    (m !! i).isSome → alter (fun _ => x) i m = <[i := x]> m := by
  intro h
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
  exact alter_eq_insert m i _ y hy

end Alter

/-! ## Map difference (463–604) -/

section Difference
variable {K M} [LawfulFiniteMap M K] {A}

@[rocq_alias dimsum.core.base.map_disjoint_difference_l']
theorem map_disjoint_difference_l' (m₁ m₂ : M A) : (m₂ \ m₁) ##ₘ m₁ := by
  intro i
  rw [get?_difference]
  cases m₁ !! i <;> simp

@[rocq_alias dimsum.core.base.map_disjoint_difference_r']
theorem map_disjoint_difference_r' (m₁ m₂ : M A) : m₁ ##ₘ (m₂ \ m₁) :=
  disjoint_comm (map_disjoint_difference_l' m₁ m₂)

@[rocq_alias dimsum.core.base.map_difference_union_r]
theorem map_difference_union_r (m₁ m₂ : M A) : m₁ ∪ m₂ = m₁ ∪ (m₂ \ m₁) := by
  apply equiv_iff_eq.mp
  intro i
  rw [get?_union, get?_union, get?_difference]
  cases m₁ !! i <;> rfl

@[rocq_alias dimsum.core.base.map_difference_difference]
theorem map_difference_difference (m₁ m₂ m₃ : M A) : (m₁ \ m₂) \ m₃ = m₁ \ (m₂ ∪ m₃) := by
  apply equiv_iff_eq.mp
  intro i
  rw [get?_difference, get?_difference, get?_difference, get?_union]
  cases m₂ !! i <;> cases m₃ !! i <;> rfl

@[rocq_alias dimsum.core.base.map_difference_id]
theorem map_difference_id (m₁ m₂ : M A) : m₂ ⊆ m₁ → m₁ \ (m₁ \ m₂) = m₂ := by
  intro h
  apply equiv_iff_eq.mp
  intro i
  rw [get?_difference, get?_difference]
  cases hi : m₂ !! i with
  | none => cases m₁ !! i <;> rfl
  | some x => rw [h i x hi]; rfl

@[rocq_alias dimsum.core.base.map_difference_union_distr]
theorem map_difference_union_distr (m₁ m₂ m : M A) :
    (m₁ ∪ m₂) \ m = (m₁ \ m) ∪ (m₂ \ m) := by
  apply equiv_iff_eq.mp
  intro i
  rw [get?_difference, get?_union, get?_union, get?_difference, get?_difference]
  cases m !! i <;> rfl

@[rocq_alias dimsum.core.base.map_difference_disj_id]
theorem map_difference_disj_id (m₁ m₂ : M A) : m₁ ##ₘ m₂ → m₁ \ m₂ = m₁ := by
  intro h
  apply equiv_iff_eq.mp
  intro i
  rw [get?_difference]
  split
  · rename_i hi
    exact (Option.not_isSome_iff_eq_none.mp fun hm => h i ⟨hm, hi⟩).symm
  · rfl

@[rocq_alias dimsum.core.base.map_difference_fmap]
theorem map_difference_fmap {B} (m₁ m₂ : M A) (f : A → B) :
    PartialMap.map f (m₁ \ m₂) = PartialMap.map f m₁ \ PartialMap.map f m₂ :=
  map_difference_map.symm

@[rocq_alias dimsum.core.base.map_difference_difference_add]
theorem map_difference_difference_add (m₁ m₂ : M A) :
    m₁ \ m₂ = m₁ \ (m₂ \ (m₂ \ m₁)) := by
  apply equiv_iff_eq.mp
  intro i
  simp only [get?_difference]
  cases m₁ !! i <;> cases m₂ !! i <;> rfl

@[rocq_alias dimsum.core.base.map_difference_difference_subseteq]
theorem map_difference_difference_subseteq (m₁ m₂ : M A) :
    map_agree m₁ m₂ → m₁ \ (m₁ \ m₂) ⊆ m₂ := by
  intro h i x hx
  rw [get?_difference, get?_difference] at hx
  cases he : m₂ !! i with
  | none => cases hi : m₁ !! i <;> simp [he, hi] at hx
  | some y =>
    have hx' : m₁ !! i = some x := by simpa [he] using hx
    rw [map_agree_spec.mp h i x y hx' he]

@[rocq_alias dimsum.core.base.map_subseteq_difference_r]
theorem map_subseteq_difference_r (m₁ m₂ m : M A) :
    m ⊆ m₁ → m ##ₘ m₂ → m ⊆ m₁ \ m₂ := by
  intro h hd i x hx
  rw [get?_difference, ite_eq_right (fun hi => hd i ⟨Option.isSome_of_eq_some hx, hi⟩)]
  exact h _ _ hx

end Difference

section DifferenceDom
variable {K M D} [LawfulFiniteMap M K] [LawfulFiniteSet D K] {A}

@[rocq_alias dimsum.core.base.map_difference_empty_dom]
theorem map_difference_empty_dom (m₁ m₂ : M A) :
    (FiniteMap.dom_set m₁ : D) ⊆ (FiniteMap.dom_set m₂ : D) → m₁ \ m₂ = ∅ := by
  intro h
  apply eq_empty_iff.mpr
  intro i
  rw [get?_difference]
  cases hi : m₁ !! i with
  | none => simp
  | some x =>
    exact ite_eq_left (mem_dom_set.mp (h i (mem_dom_set.mpr (Option.isSome_of_eq_some hi))))

@[rocq_alias dimsum.core.base.map_difference_eq_dom]
theorem map_difference_eq_dom (m m₁ m₂ : M A) :
    (∀ i, i ∈ (FiniteMap.dom_set m₁ : D) ↔ i ∈ (FiniteMap.dom_set m₂ : D)) →
    m \ m₁ = m \ m₂ := by
  intro h
  apply equiv_iff_eq.mp
  intro i
  specialize h i
  rw [mem_dom_set, mem_dom_set] at h
  simp only [get?_difference, h]

@[rocq_alias dimsum.core.base.map_difference_eq_dom_L]
theorem map_difference_eq_dom_L (m m₁ m₂ : M A) :
    (FiniteMap.dom_set m₁ : D) = FiniteMap.dom_set m₂ → m \ m₁ = m \ m₂ := by
  intro h
  exact map_difference_eq_dom (D := D) m m₁ m₂ fun i => by rw [h]

@[rocq_alias dimsum.core.base.map_subseteq_exists_L]
theorem map_subseteq_exists_L (m : M A) (s : D) [∀ i : K, Decidable (i ∈ s)] :
    s ⊆ FiniteMap.dom_set m → ∃ m', m = m' ∪ (m \ m') ∧ FiniteMap.dom_set m' = s := by
  intro h
  refine ⟨PartialMap.filter (fun k _ => decide (k ∈ s)) m, ?_, ?_⟩
  · symm
    apply union_difference_cancel
    intro i x hx
    rw [get?_filter] at hx
    cases hi : m !! i <;> simp [hi] at hx
    exact congrArg some hx.2
  · apply LawfulSet.ext
    intro i
    rw [mem_dom_set, get?_filter]
    have hi := fun hmem => mem_dom_set.mp (h i hmem)
    cases he : m !! i with
    | none => simp [show i ∉ s from fun hs => by simpa [he] using hi hs]
    | some v => simp

end DifferenceDom

/-! ## Agreement (606–630) -/

section Agree
variable {K M} [LawfulFiniteMap M K] {A}

@[rocq_alias dimsum.core.base.map_union_comm_agree]
theorem map_union_comm_agree (m₁ m₂ : M A) :
    map_agree m₁ m₂ → m₁ ∪ m₂ = m₂ ∪ m₁ := by
  intro h
  apply equiv_iff_eq.mp
  intro i
  rw [get?_union, get?_union]
  specialize h i
  cases h₁ : m₁ !! i <;> cases h₂ : m₂ !! i <;> try rfl
  simp only [h₁, h₂] at h
  rw [h]

@[rocq_alias dimsum.core.base.map_union_subseteq_agree_r]
theorem map_union_subseteq_agree_r (m₁ m₂ : M A) :
    map_agree m₁ m₂ → m₂ ⊆ m₁ ∪ m₂ := by
  intro h
  rw [map_union_comm_agree m₁ m₂ h]
  intro i x hx
  rw [get?_union, hx]; rfl

@[rocq_alias dimsum.core.base.lookup_union_Some_agree]
theorem lookup_union_Some_agree (m₁ m₂ : M A) (i : K) (x : A) :
    map_agree m₁ m₂ → ((m₁ ∪ m₂) !! i = some x ↔ m₁ !! i = some x ∨ m₂ !! i = some x) := by
  intro h
  rw [get?_union]
  cases h₁ : m₁ !! i with
  | none => simp
  | some v =>
    have hv (hx : m₂ !! i = some x) := map_agree_spec.mp h i v x h₁ hx
    exact ⟨Or.inl, fun h => h.elim id fun hx => congrArg some (hv hx)⟩

end Agree

/-! ## Conversion between association lists and finite maps (632–714) -/

@[rocq_alias dimsum.core.base.list_to_map_list_find]
theorem list_to_map_list_find {K M} [DecidableEq K] [LawfulFiniteMap M K] {A}
    (l : List (K × A)) (i : K) (y : A) :
    (ofList l : M A) !! i = some y ↔
      ∃ j, list_find (fun e => e.1 = i) l = some (j, (i, y)) := by
  induction l generalizing i with
  | nil => simp [ofList, get?_empty, list_find]
  | cons e l ih =>
    obtain ⟨k,a⟩ := e
    rw [ofList_cons, get?_insert, list_find]
    by_cases hk : k = i
    · subst k
      simp
    · simp only [hk, ite_false, ih, Option.map_eq_some_iff]
      constructor
      · rintro ⟨j,h⟩
        exact ⟨j+1, (j, (i,y)), h, rfl⟩
      · rintro ⟨j, ⟨k,p⟩, h, he⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact ⟨k,h⟩

section ListToMap
variable {K M} [LawfulFiniteMap M K] {A}

@[rocq_alias dimsum.core.base.list_to_map_lookup_Some]
theorem list_to_map_lookup_Some (l : List (K × A)) (i : K) (y : A) :
    (ofList l : M A) !! i = some y ↔
      ∃ j : Nat, l[j]? = some (i,y) ∧ ∀ (j' : Nat) y', (l.map Prod.fst)[j']? = some y' → j' < j → y' ≠ i := by
  classical
  rw [list_to_map_list_find]
  apply exists_congr
  intro j
  rw [list_find_Some]
  refine and_congr_right fun _ => ⟨fun ⟨_,h⟩ j' y' hy hj => ?_, fun h => ⟨rfl, ?_⟩⟩
  · rw [List.getElem?_map] at hy
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hy
    exact h j' p hp hj
  · intro j' p hp hj
    apply h j' p.1 _ hj
    rw [List.getElem?_map, hp]; rfl

@[rocq_alias dimsum.core.base.list_to_map_lookup_Some_ag]
theorem list_to_map_lookup_Some_ag (l : List (K × A)) (i : K) (y : A) :
    (∀ k a a', (k, a) ∈ l → (k, a') ∈ l → a = a') →
    ((ofList l : M A) !! i = some y ↔ ∃ j : Nat, l[j]? = some (i,y)) := by
  classical
  rw [← List.mem_iff_getElem?]
  induction l generalizing i with
  | nil => simp [ofList, get?_empty]
  | cons e l ih =>
    obtain ⟨k,a⟩ := e
    intro hag
    rw [ofList_cons, get?_insert, List.mem_cons]
    have ht := ih i (fun k a a' ha ha' => hag k a a' (.tail _ ha) (.tail _ ha'))
    by_cases hk : k = i
    · subst k
      rw [ite_eq_left rfl]
      refine ⟨fun h => Or.inl (by rw [Option.some.inj h]), ?_⟩
      rintro (h | h)
      · exact congrArg some (Prod.mk.inj h).2.symm
      · exact congrArg some (hag _ _ _ (.head _) (.tail _ h))
    · rw [ite_eq_right hk, ht, or_iff_right (fun h => hk (Prod.mk.inj h).1.symm)]

-- The pin generalizes over its FinMap context even for this list-only rule.
@[rocq_alias dimsum.core.base.NoDup_fst_imp_list_ag]
theorem NoDup_fst_imp_list_ag {K M} [LawfulFiniteMap M K] {A} (l : List (K × A)) :
    (l.map Prod.fst).Nodup → ∀ k a a', (k, a) ∈ l → (k, a') ∈ l → a = a' := by
  intro hn k a a' ha ha'
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha'
  have hlt : i < (l.map Prod.fst).length := by
    rw [List.length_map]
    exact (List.getElem?_eq_some_iff.mp hi).choose
  have hij : i = j := (List.Nodup.getElem?_inj hlt hn).mp (by
    rw [List.getElem?_map, List.getElem?_map, hi, hj]; rfl)
  subst j
  exact (Prod.mk.inj (Option.some.inj (hi.symm.trans hj))).2

@[rocq_alias dimsum.core.base.list_to_map_lookup_Some_NoDup]
theorem list_to_map_lookup_Some_NoDup (l : List (K × A)) (i : K) (y : A) :
    (l.map Prod.fst).Nodup → ((ofList l : M A) !! i = some y ↔ ∃ j : Nat, l[j]? = some (i,y)) :=
  fun h => list_to_map_lookup_Some_ag l i y (NoDup_fst_imp_list_ag (M := M) l h)

@[rocq_alias dimsum.core.base.list_to_map_lookup_is_Some]
theorem list_to_map_lookup_is_Some (l : List (K × A)) (i : K) :
    (∃ x, (ofList l : M A) !! i = some x) ↔ ∃ x, (i,x) ∈ l := by
  classical
  refine ⟨fun ⟨x,h⟩ => ⟨x, mem_of_mem_ofList h⟩, ?_⟩
  rintro ⟨x,h⟩
  induction l with
  | nil => cases h
  | cons e l ih =>
    obtain ⟨k,a⟩ := e
    rw [ofList_cons, get?_insert]
    split
    · exact ⟨a, rfl⟩
    next hk =>
      exact ih ((List.mem_cons.mp h).resolve_left fun he => hk (Prod.mk.inj he).1.symm)

@[rocq_alias dimsum.core.base.map_to_list_union]
theorem map_to_list_union (m₁ m₂ : M A) :
    m₁ ##ₘ m₂ →
    (FiniteMap.toList (m₁ ∪ m₂)).Perm (FiniteMap.toList m₁ ++ FiniteMap.toList m₂) := by
  apply map_list_ind (fun m l => m ##ₘ m₂ →
      (FiniteMap.toList (m ∪ m₂)).Perm (l ++ FiniteMap.toList m₂)) _ _ m₁
  · intro _
    rw [union_empty_left, List.nil_append]
  · intro k x m l hk ih hd
    obtain ⟨hk',hd'⟩ := (disjoint_insert_left_iff hk).mp hd
    rw [← union_insert_left]
    exact (toList_insert (get?_union_none.mpr ⟨hk,hk'⟩)).trans ((ih hd').cons _)

end ListToMap

/-! ## Sets (716–746) -/

@[rocq_alias dimsum.core.base.subseteq_eq]
theorem subseteq_eq (A : Type _) [HasSubset A] [Std.Refl (α := A) (· ⊆ ·)] (X Y : A) :
    X = Y → X ⊆ Y := by
  rintro rfl
  exact Std.Refl.refl X

section SemiSet
variable {A C : Type _} [LawfulSet C A]

@[rocq_alias dimsum.core.base.not_elem_of_disjoint]
theorem not_elem_of_disjoint (x : A) (X Y : C) : x ∈ X → X ## Y → x ∉ Y :=
  fun hx hd hy => hd x ⟨hx,hy⟩

@[rocq_alias dimsum.core.base.disjoint_mono]
theorem disjoint_mono (X Y X' Y' : C) : X' ## Y' → X ⊆ X' → Y ⊆ Y' → X ## Y :=
  fun hd hl hr => LawfulSet.disjoint_subset_left hl (LawfulSet.disjoint_subset_right hr hd)

@[rocq_alias dimsum.core.base.subseteq_mono_eq_r]
theorem subseteq_mono_eq_r (X Y Y' : C) : X ⊆ Y → Y = Y' → X ⊆ Y' :=
  fun h e => e ▸ h

end SemiSet

/-! ## Lists (748–929) -/

section Lists
variable {A : Type _}

@[rocq_alias dimsum.core.base.sum_listZ_with]
def sum_listZ_with (f : A → Int) : List A → Int
  | [] => 0
  | x :: l => f x + sum_listZ_with f l

@[rocq_alias dimsum.core.base.sum_listZ]
abbrev sum_listZ : List Int → Int := sum_listZ_with id

@[rocq_alias dimsum.core.base.sum_listZ_with_app]
theorem sum_listZ_with_app (f : A → Int) (l₁ l₂ : List A) :
    sum_listZ_with f (l₁ ++ l₂) = sum_listZ_with f l₁ + sum_listZ_with f l₂ := by
  induction l₁ <;> simp [sum_listZ_with, *, Int.add_assoc]

@[rocq_alias dimsum.core.base.snoc_inv]
theorem snoc_inv (l : List A) : l = [] ∨ ∃ x l', l = l' ++ [x] := by
  rcases List.eq_nil_or_concat l with h | ⟨l',x,rfl⟩
  · exact .inl h
  · exact .inr ⟨x,l',List.concat_eq_append ..⟩

@[rocq_alias dimsum.core.base.list_elem_of_weaken]
theorem list_elem_of_weaken (xs ys : List A) (x : A) : x ∈ xs → xs ⊆ ys → x ∈ ys :=
  fun h hs => hs h

@[rocq_alias dimsum.core.base.list_subseteq_cons_l]
theorem list_subseteq_cons_l (x : A) (xs ys : List A) :
    x ∈ ys → xs ⊆ ys → x :: xs ⊆ ys := by
  intro hx hs y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hs h

@[rocq_alias dimsum.core.base.list_to_singleton]
theorem list_to_singleton [Inhabited A] (l : List A) :
    l.length = 1 → l = [l.head?.getD default] := by
  rcases l with _ | ⟨x, _ | ⟨y,l⟩⟩ <;> simp

@[rocq_alias dimsum.core.base.elem_of_drop]
theorem elem_of_drop (x : A) (n : Nat) (xs : List A) : x ∈ xs.drop n → x ∈ xs :=
  List.mem_of_mem_drop

@[rocq_alias dimsum.core.base.elem_of_list_lookup_strong]
theorem elem_of_list_lookup_strong [DecidableEq A] (l : List A) (x : A) :
    x ∈ l ↔ ∃ i : Nat, l[i]? = some x ∧ ∀ (j : Nat) x', l[j]? = some x' → j < i → x' ≠ x := by
  refine ⟨?_, fun ⟨i,h,_⟩ => List.mem_of_getElem? h⟩
  intro h
  induction h with
  | head => exact ⟨0,rfl,by simp⟩
  | @tail y l h ih =>
    by_cases he : y = x
    · subst y; exact ⟨0,rfl,by simp⟩
    obtain ⟨i,hi,hlt⟩ := ih
    refine ⟨i+1,hi,?_⟩
    rintro (_|j) x' hj hji
    · exact (Option.some.inj hj : y = x') ▸ he
    · exact hlt j x' hj (Nat.lt_of_succ_lt_succ hji)

@[rocq_alias dimsum.core.base.list_difference_notin_cons]
theorem list_difference_notin_cons [DecidableEq A] (x : A) (l l' : List A) :
    x ∉ l → list_difference l l' = list_difference l (x :: l') := by
  induction l with
  | nil => simp [list_difference]
  | cons y l ih =>
    intro h
    have hne : x ≠ y := fun hxy => h (List.mem_cons.mpr (.inl hxy))
    have hn : x ∉ l := fun hx => h (.tail _ hx)
    simp [list_difference, Ne.symm hne, ih hn]

@[rocq_alias dimsum.core.base.list_difference_submseteq]
theorem list_difference_submseteq [DecidableEq A] (l l' : List A) :
    list_difference l l' ⊆+ l := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    rw [list_difference]
    split
    · exact .cons x ih
    · exact .skip x ih

@[rocq_alias dimsum.core.base.submseteq_NoDup]
theorem submseteq_NoDup (l₁ l₂ : List A) : l₂.Nodup → l₁ ⊆+ l₂ → l₁.Nodup := by
  intro hn hs
  induction hs with
  | nil => exact .nil
  | skip x h ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hn
    exact List.nodup_cons.mpr ⟨fun hm => hx (h.subset hm), ih hl⟩
  | swap x y l => exact (List.Perm.swap x y l).nodup_iff.mpr hn
  | cons x _ ih => exact ih (List.nodup_cons.mp hn).2
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hn)

@[rocq_alias dimsum.core.base.submseteq_app_difference]
theorem submseteq_app_difference [DecidableEq A] (l₁ l₂ : List A) :
    l₁ ⊆+ l₂ → l₂.Nodup → l₂.Perm (l₁ ++ list_difference l₂ l₁) := by
  intro hs hn
  apply (List.perm_ext_iff_of_nodup hn _).mpr
  · intro x
    rw [List.mem_append, list_elem_of_difference]
    by_cases h : x ∈ l₁
    · simp [h, hs.subset h]
    · simp [h]
  · refine List.nodup_append.mpr ⟨submseteq_NoDup _ _ hn hs,
      submseteq_NoDup _ _ hn (list_difference_submseteq _ _), ?_⟩
    rintro a ha b hb rfl
    exact (list_elem_of_difference.mp hb).2 ha

@[rocq_alias dimsum.core.base.join_lookup_Some_same_length_2]
theorem join_lookup_Some_same_length_2 (n : Nat) (ls : List (List A)) (j i : Nat)
    (x : A) (l : List A) :
    (∀ k ∈ ls, k.length = n) → i < n → ls[j]? = some l → l[i]? = some x →
      ls.flatten[j*n + i]? = some x := by
  intro hl hi hj hx
  induction ls generalizing j with
  | nil => simp at hj
  | cons k ls ih =>
    have hk := hl k (.head _)
    rw [List.flatten_cons]
    cases j with
    | zero =>
      have e : k = l := Option.some.inj hj
      subst k
      rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (hk.symm ▸ hi)]
      exact hx
    | succ j =>
      rw [Nat.succ_mul, List.getElem?_append_right (by omega),
        show j*n + n + i - k.length = j*n + i by omega]
      exact ih j (fun t ht => hl t (.tail _ ht)) hj

@[rocq_alias dimsum.core.base.sum_list_with_sum_list]
theorem sum_list_with_sum_list (f : A → Nat) (xs : List A) :
    sum_list_with f xs = sum_list (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (f x + ·) ih

@[rocq_alias dimsum.core.base.Forall_zip_with_1]
theorem Forall_zip_with_1 {B} (l₁ : List A) (l₂ : List B) (f : A → B → Prop) :
    (∀ p ∈ List.zipWith f l₁ l₂, p) → l₁.length = l₂.length → List.Forall₂ f l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [List.Forall₂.nil]
  | cons x l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons y l₂ =>
      intro h hl
      exact .cons (h _ (.head _)) (ih _ (fun p hp => h p (.tail _ hp)) (Nat.succ.inj hl))

@[rocq_alias dimsum.core.base.Forall_zip_with_2]
theorem Forall_zip_with_2 {B} (l₁ : List A) (l₂ : List B) (f : A → B → Prop) :
    List.Forall₂ f l₁ l₂ → ∀ p ∈ List.zipWith f l₁ l₂, p := by
  intro h
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | ht
    · exact h
    · exact ih p ht

@[rocq_alias dimsum.core.base.NoDup_omap_2_strong]
theorem NoDup_omap_2_strong {B} (f : A → Option B) (l : List A) :
    (∀ x y z, x ∈ l → y ∈ l → f x = some z → f y = some z → x = y) →
    l.Nodup → (l.filterMap f).Nodup := by
  intro hinj hn
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    have h := ih (fun a b z ha hb => hinj a b z (.tail _ ha) (.tail _ hb)) ht
    rw [List.filterMap_cons]
    cases he : f x with
    | none => exact h
    | some z =>
      refine List.nodup_cons.mpr ⟨?_,h⟩
      intro hz
      obtain ⟨y,hy,hfy⟩ := List.mem_filterMap.mp hz
      exact hx ((hinj x y z (.head _) (.tail _ hy) he hfy).symm ▸ hy)

@[rocq_alias dimsum.core.base.NoDup_delete]
theorem NoDup_delete (p : Nat) (l : List A) : l.Nodup → (l.eraseIdx p).Nodup := by
  intro hn
  induction l generalizing p with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    cases p with
    | zero => exact ht
    | succ p =>
      exact List.nodup_cons.mpr ⟨fun h => ha ((l.eraseIdx_sublist p).subset h),ih p ht⟩

@[rocq_alias dimsum.core.base.app_inj_middle]
theorem app_inj_middle (l₁ l₂ l₁' l₂' : List A) (x : A) :
    x ∉ l₂ → x ∉ l₂' →
    l₁ ++ x :: l₂ = l₁' ++ x :: l₂' → l₁ = l₁' ∧ l₂ = l₂' := by
  intro hn hn' he
  have bound (a b c d : List A) (h : x ∉ b) (e : a ++ x :: b = c ++ x :: d) :
      c.length ≤ a.length := by
    apply Classical.byContradiction
    intro hgt
    have hv := congrArg (fun l => l[c.length]?) e
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      Nat.sub_self, List.getElem?_cons_zero,
      show c.length - a.length = (c.length - a.length - 1) + 1 by omega,
      List.getElem?_cons_succ] at hv
    exact h (List.mem_of_getElem? hv)
  have hlen := Nat.le_antisymm (bound _ _ _ _ hn' he.symm) (bound _ _ _ _ hn he)
  obtain ⟨hl,hr⟩ := List.append_inj he hlen
  exact ⟨hl,(List.cons.inj hr).2⟩

end Lists

/-! ## Equalization by additions, deletions and replacements (931–1007) -/

section Equalize
variable {K D : Type _} [LawfulFiniteSet D K]

@[rocq_alias dimsum.core.base.set_equalize_ind]
theorem set_equalize_ind (Y : D) (P : D → Prop) :
    (∀ X X' : D, (∀ i : K, i ∈ X ↔ i ∈ X') → P X → P X') →
    (∀ x : K, ∀ X : D, x ∉ X → x ∈ Y → P ({x} ∪ X) → P X) →
    (∀ x : K, ∀ X : D, x ∈ X → x ∉ Y → P (X \ {x}) → P X) →
    P Y → ∀ X, P X := by
  intro hproper hadd hdel hy X
  -- Remove the excess first, then fill the missing elements.
  refine FiniteSet.set_ind (P := fun Z : D => ∀ X : D,
    (∀ i : K, i ∈ Z ↔ i ∈ X ∧ i ∉ Y) → P X) ?_ ?_ (X \ Y) X fun _ => mem_diff
  · intro X
    refine FiniteSet.set_ind (P := fun Z : D => ∀ X : D,
      (∀ i : K, i ∈ Z ↔ i ∈ Y ∧ i ∉ X) →
      (∀ i : K, i ∈ (∅ : D) ↔ i ∈ X ∧ i ∉ Y) → P X) ?_ ?_ (Y \ X) X fun _ => mem_diff
    · intro X hm he
      apply hproper Y X _ hy
      intro i
      specialize hm i
      specialize he i
      simp only [mem_empty, false_iff] at hm he
      grind
    · intro x Z hx ih X hm he
      have ⟨hxy,hxx⟩ := (hm x).mp (LawfulSet.mem_insert.mpr (.inl rfl))
      apply hadd x X hxx hxy
      apply ih
      · intro i
        specialize hm i
        rw [LawfulSet.mem_insert] at hm
        rw [mem_union, mem_singleton]
        grind
      · intro i
        specialize he i
        rw [mem_union, mem_singleton]
        grind
  · intro x Z hx ih X he
    have ⟨hxx,hxy⟩ := (he x).mp (LawfulSet.mem_insert.mpr (.inl rfl))
    apply hdel x X hxx hxy
    apply ih
    intro i
    specialize he i
    rw [LawfulSet.mem_insert] at he
    rw [mem_diff, mem_singleton]
    grind

@[rocq_alias dimsum.core.base.set_equalize_ind_L]
theorem set_equalize_ind_L (Y : D) (P : D → Prop) :
    (∀ x : K, ∀ X : D, x ∉ X → x ∈ Y → P ({x} ∪ X) → P X) →
    (∀ x : K, ∀ X : D, x ∈ X → x ∉ Y → P (X \ {x}) → P X) →
    P Y → ∀ X, P X :=
  set_equalize_ind Y P fun _ _ he hp => LawfulSet.ext he ▸ hp

end Equalize

@[rocq_alias dimsum.core.base.map_equalize_ind]
theorem map_equalize_ind {K M} [LawfulFiniteMap M K] {D} [LawfulFiniteSet D K]
    {A} (m' : M A) (P : M A → Prop) :
    (∀ i x m, m !! i = none → m' !! i = some x → P (<[i := x]> m) → P m) →
    (∀ i x m, m !! i = some x → m' !! i = none → P (PartialMap.delete m i) → P m) →
    (∀ i x x' m, m !! i = some x → m' !! i = some x' → P (<[i := x']> m) → P m) →
    P m' → ∀ m, P m := by
  classical
  intro hadd hdel hboth hp m
  refine set_equalize_ind_L (FiniteMap.dom_set m' : D)
    (fun d => ∀ m : M A, d = FiniteMap.dom_set m → P m) ?_ ?_ ?_ (FiniteMap.dom_set m) m rfl
  · rintro i _ hi hi' ih m rfl
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (mem_dom_set.mp hi')
    apply hadd i x m (Option.not_isSome_iff_eq_none.mp (mt mem_dom_set.mpr hi)) hx
    apply ih
    apply LawfulSet.ext
    intro j
    rw [mem_union,mem_singleton,mem_dom_set,mem_dom_set,get?_insert]
    by_cases he : i = j
    · simp [he]
    · simp [he,Ne.symm he]
  · rintro i _ hi hi' ih m rfl
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (mem_dom_set.mp hi)
    apply hdel i x m hx (Option.not_isSome_iff_eq_none.mp (mt mem_dom_set.mpr hi'))
    apply ih
    apply LawfulSet.ext
    intro j
    rw [mem_diff,mem_singleton,mem_dom_set,mem_dom_set]
    by_cases he : i = j
    · rw [get?_delete_eq he]; simp [he]
    · rw [get?_delete_ne he]; simp [Ne.symm he]
  · intro m hd
    have he : m = m ∪ m' := by
      apply equiv_iff_eq.mp
      intro i
      rw [get?_union]
      cases hi : m !! i with
      | some => rfl
      | none =>
        have hn : i ∉ (FiniteMap.dom_set m' : D) := by rw [hd,mem_dom_set,hi]; simp
        rw [Option.not_isSome_iff_eq_none.mp (mt mem_dom_set.mpr hn)]; rfl
    rw [he]
    refine LawfulFiniteMap.induction_on (P := fun m : M A =>
      (FiniteMap.dom_set m : D) ⊆ FiniteMap.dom_set m' → P (m ∪ m')) ?_ ?_ m
      (by rw [hd])
    · rw [union_empty_left]
      exact fun _ => hp
    · intro i x m hi ih hsub
      have hi' := mem_dom_set.mp (hsub i (mem_dom_set.mpr
        (Option.isSome_of_eq_some (get?_insert_eq rfl))))
      obtain ⟨x',hx'⟩ := Option.isSome_iff_exists.mp hi'
      rw [← union_insert_left]
      apply hboth i x x' _ (get?_insert_eq rfl) hx'
      rw [insert_insert_same, insert_get? (by rw [get?_union,hi]; exact hx')]
      apply ih
      intro j hj
      apply hsub
      rw [mem_dom_set,get?_insert]
      split
      · rfl
      · exact mem_dom_set.mp hj

/-! ## Options, integers, strings and decimal printing (1009–1104) -/

section Options
variable {A : Type _}

@[rocq_alias dimsum.core.base.option_prefix]
def option_prefix (o₁ o₂ : Option A) : Prop :=
  match o₁ with
  | some x => o₂ = some x
  | none => True

@[rocq_alias dimsum.core.base.option_drop]
def option_drop (o₁ o₂ : Option A) : Option A :=
  match o₁ with
  | some _ => none
  | none => o₂

@[rocq_alias dimsum.core.base.default_eq_Some]
theorem default_eq_Some (x : A) (o : Option A) :
    x = o.getD x ↔ ∀ y, o = some y → x = y := by
  cases o <;> simp

@[rocq_alias dimsum.core.base.default_eq_Some']
theorem default_eq_Some' (x : A) (o : Option A) :
    o.getD x = x ↔ ∀ y, o = some y → x = y := by
  cases o <;> simp [eq_comm]

@[rocq_alias dimsum.core.base.default_eq_neq]
theorem default_eq_neq (x y : A) (o : Option A) :
    x ≠ y → (o.getD x = y ↔ o = some y) := by
  intro h
  cases o <;> simp [h]

end Options

@[rocq_alias dimsum.core.base.fmap_add_seqZ0]
theorem fmap_add_seqZ0 (m n : Int) : (m + ·) <$> seqZ 0 n = seqZ m n := by
  rw [fmap_add_seqZ, Int.add_zero]

@[rocq_alias dimsum.core.base.Z_add_inj]
instance Z_add_inj (a : Int) : Inj Eq Eq (a + ·) := ⟨fun _ _ h => by omega⟩

@[rocq_alias dimsum.core.base.string_to_list]
abbrev string_to_list (s : Ident) : List UInt8 := s

@[rocq_alias dimsum.core.base.string_list_eq]
theorem string_list_eq (s₁ s₂ : Ident) : s₁ = s₂ ↔ string_to_list s₁ = string_to_list s₂ :=
  Iff.rfl

@[rocq_alias dimsum.core.base.string_to_list_inj]
instance string_to_list_inj : Inj Eq Eq string_to_list :=
  ⟨fun _ _ => (string_list_eq _ _).mpr⟩

@[rocq_alias dimsum.core.base.string_to_list_app]
theorem string_to_list_app (s₁ s₂ : Ident) :
    string_to_list (s₁ ++ s₂) = string_to_list s₁ ++ string_to_list s₂ := rfl

@[rocq_alias dimsum.core.base.string_app_inj_r]
theorem string_app_inj_r (x y z : Ident) : x ++ z = y ++ z → x = y := by
  rw [string_list_eq, string_to_list_app, string_to_list_app]
  exact fun h => string_to_list_inj.inj _ _ (List.append_cancel_right h)

@[rocq_alias dimsum.core.base.digits]
def digits : List UInt8 := [48,49,50,51,52,53,54,55,56,57]

@[rocq_alias dimsum.core.base.pretty_N_char_digits]
theorem pretty_N_char_digits (n : Nat) : pretty_N_char n ∈ digits := by
  unfold pretty_N_char
  split <;> decide

@[rocq_alias dimsum.core.base.pretty_N_go_digits]
theorem pretty_N_go_digits (n : Nat) (s : Ident) :
    string_to_list s ⊆ digits → string_to_list (pretty_N_go n s) ⊆ digits := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    intro hs
    by_cases h : 0 < n
    · rw [pretty_N_go_step s h]
      apply ih _ (Nat.div_lt_self h (by decide))
      exact list_subseteq_cons_l _ _ _ (pretty_N_char_digits _) hs
    · rw [pretty_N_go, dite_eq_right h]
      exact hs

@[rocq_alias dimsum.core.base.pretty_N_digits]
theorem pretty_N_digits (n : Nat) : string_to_list (pretty_N n) ⊆ digits := by
  rw [pretty_N]
  split
  · exact list_subseteq_cons_l _ _ _ (.head _) (List.nil_subset _)
  · exact pretty_N_go_digits _ _ (List.nil_subset _)

@[rocq_alias dimsum.core.base.pretty_N_go_last]
theorem pretty_N_go_last (n : Nat) (s : Ident) (c : UInt8) :
    (string_to_list s).getLast? = some c →
      (string_to_list (pretty_N_go n s)).getLast? = some c := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    intro hs
    by_cases h : 0 < n
    · rw [pretty_N_go_step s h]
      apply ih _ (Nat.div_lt_self h (by decide))
      change s.getLast? = some c at hs
      rw [string_to_list,List.getLast?_cons,hs]; rfl
    · rw [pretty_N_go, dite_eq_right h]
      exact hs

@[rocq_alias dimsum.core.base.pretty_N_last]
theorem pretty_N_last (n : Nat) :
    (string_to_list (pretty_N n)).getLast? = some (pretty_N_char (n % 10)) := by
  rw [pretty_N]
  split
  next h => subst n; rfl
  next h =>
    rw [pretty_N_go_step _ (Nat.pos_of_ne_zero h)]
    exact pretty_N_go_last _ _ _ rfl

/-! ## Impredicative least fixed points (1107–1191) -/

@[rocq_alias dimsum.core.base.MonoPred]
class MonoPred {A : Type _} (F : (A → Prop) → A → Prop) : Prop where
  mono_pred (Φ Ψ : A → Prop) : (∀ x, Φ x → Ψ x) → ∀ x, F Φ x → F Ψ x

attribute [rocq_alias dimsum.core.base.Build_MonoPred] MonoPred.mk
attribute [rocq_alias dimsum.core.base.mono_pred] MonoPred.mono_pred
export MonoPred (mono_pred)

@[rocq_alias dimsum.core.base.prop_least_fixpoint]
def prop_least_fixpoint {A : Type _} (F : (A → Prop) → A → Prop) (x : A) : Prop :=
  ∀ Φ : A → Prop, (∀ y, F Φ y → Φ y) → Φ x

section Least
variable {A : Type _} (F : (A → Prop) → A → Prop) [MonoPred F]

@[rocq_alias dimsum.core.base.prop_least_fixpoint_unfold_2]
theorem prop_least_fixpoint_unfold_2 (x : A) :
    F (prop_least_fixpoint F) x → prop_least_fixpoint F x := by
  intro hf Φ h
  exact h x (mono_pred (F := F) _ Φ (fun _ hy => hy Φ h) x hf)

@[rocq_alias dimsum.core.base.prop_least_fixpoint_unfold_1]
theorem prop_least_fixpoint_unfold_1 (x : A) :
    prop_least_fixpoint F x → F (prop_least_fixpoint F) x := by
  intro hf
  exact hf _ (mono_pred (F := F) _ _ (prop_least_fixpoint_unfold_2 F))

@[rocq_alias dimsum.core.base.prop_least_fixpoint_unfold]
theorem prop_least_fixpoint_unfold (x : A) :
    prop_least_fixpoint F x ↔ F (prop_least_fixpoint F) x :=
  ⟨prop_least_fixpoint_unfold_1 F x, prop_least_fixpoint_unfold_2 F x⟩

-- The source section generalizes over monotonicity even for this elimination rule.
@[rocq_alias dimsum.core.base.prop_least_fixpoint_ind]
theorem prop_least_fixpoint_ind {A : Type _} (F : (A → Prop) → A → Prop) [MonoPred F]
    (Φ : A → Prop) : (∀ y, F Φ y → Φ y) → ∀ x, prop_least_fixpoint F x → Φ x :=
  fun h _ hf => hf Φ h

@[rocq_alias dimsum.core.base.wf_pred_mono]
theorem wf_pred_mono (Φ : A → Prop) : MonoPred (fun Ψ a => Φ a ∧ F Ψ a) :=
  ⟨fun Ψ Ψ' h x hx => ⟨hx.1,mono_pred (F := F) Ψ Ψ' h x hx.2⟩⟩

attribute [local instance] wf_pred_mono

@[rocq_alias dimsum.core.base.prop_least_fixpoint_ind_wf]
theorem prop_least_fixpoint_ind_wf (Φ : A → Prop) :
    (∀ y, F (prop_least_fixpoint (fun Ψ a => Φ a ∧ F Ψ a)) y → Φ y) →
    ∀ x, prop_least_fixpoint F x → Φ x := by
  intro h x hx
  rw [prop_least_fixpoint_unfold] at hx
  apply h x
  refine mono_pred (F := F) _ _ ?_ x hx
  apply prop_least_fixpoint_ind
  intro y hy
  rw [prop_least_fixpoint_unfold]
  exact ⟨h y hy,hy⟩

@[rocq_alias dimsum.core.base.prop_least_fixpoint_strong_mono]
theorem prop_least_fixpoint_strong_mono (G : (A → Prop) → A → Prop) [MonoPred G] :
    (∀ Φ x, F Φ x → G Φ x) → ∀ x, prop_least_fixpoint F x → prop_least_fixpoint G x := by
  intro h
  apply prop_least_fixpoint_ind
  exact fun y ih => (prop_least_fixpoint_unfold G y).mpr (h _ y ih)

end Least

section LeastPair
variable {A B : Type _} (F : (A × B → Prop) → A × B → Prop) [MonoPred F]

@[rocq_alias dimsum.core.base.prop_least_fixpoint_pair_ind]
theorem prop_least_fixpoint_pair_ind (Φ : A → B → Prop) :
    (∀ y₁ y₂, F (Function.uncurry Φ) (y₁,y₂) → Φ y₁ y₂) →
    ∀ x₁ x₂, prop_least_fixpoint F (x₁,x₂) → Φ x₁ x₂ :=
  fun h x₁ x₂ => prop_least_fixpoint_ind F (Function.uncurry Φ) (fun (y,z) => h y z) (x₁,x₂)

@[rocq_alias dimsum.core.base.prop_least_fixpoint_pair_ind_wf]
theorem prop_least_fixpoint_pair_ind_wf (Φ : A → B → Prop) :
    (∀ y₁ y₂, F (prop_least_fixpoint (fun Ψ a => Function.uncurry Φ a ∧ F Ψ a)) (y₁,y₂) →
      Φ y₁ y₂) → ∀ x₁ x₂, prop_least_fixpoint F (x₁,x₂) → Φ x₁ x₂ :=
  fun h x₁ x₂ => prop_least_fixpoint_ind_wf F (Function.uncurry Φ) (fun (y,z) => h y z) (x₁,x₂)

end LeastPair

/-! ## Register lists (1194–1419) -/

section RegisterLists
variable {K M A} [LawfulFiniteMap M K]

@[rocq_alias dimsum.core.base.map_list_included]
def map_list_included (ns : List K) (rs : M A) : Prop :=
  ∀ i, i ∈ ns → dom rs i

@[rocq_alias dimsum.core.base.map_scramble]
def map_scramble [Inhabited A] (ns : List K) (rs rs' : M A) : Prop :=
  ∀ i, i ∉ ns → rs !!! i = rs' !!! i

@[rocq_alias dimsum.core.base.map_preserved]
def map_preserved [Inhabited A] (ns : List K) (rs rs' : M A) : Prop :=
  ∀ i, i ∈ ns → rs !!! i = rs' !!! i

/-- The finite-set presentation of map_list_included in the source. -/
theorem map_list_included_iff {D} [LawfulFiniteSet D K] (ns : List K) (rs : M A) :
    map_list_included ns rs ↔ (LawfulSet.ofList ns : D) ⊆ FiniteMap.dom_set rs :=
  ⟨fun h i hi => mem_dom_set.mpr (h i (LawfulSet.mem_ofList.mpr hi)),
   fun h i hi => mem_dom_set.mp (h i (LawfulSet.mem_ofList.mp hi))⟩

@[rocq_alias dimsum.core.base.map_list_included_nil]
theorem map_list_included_nil (m : M A) : map_list_included [] m :=
  fun _ h => nomatch h

@[rocq_alias dimsum.core.base.map_list_included_cons]
theorem map_list_included_cons (m : M A) (n : K) (ns : List K) :
    dom m n → map_list_included ns m → map_list_included (n::ns) m := by
  intro hn h i hi
  rcases List.mem_cons.mp hi with rfl | ht
  · exact hn
  · exact h i ht

@[rocq_alias dimsum.core.base.map_list_included_app]
theorem map_list_included_app (m : M A) (ns₁ ns₂ : List K) :
    map_list_included (ns₁ ++ ns₂) m ↔ map_list_included ns₁ m ∧ map_list_included ns₂ m := by
  simp only [map_list_included,List.mem_append,or_imp,forall_and]

@[rocq_alias dimsum.core.base.map_list_included_is_Some]
theorem map_list_included_is_Some (ns : List K) (m : M A) (i : K) :
    map_list_included ns m → i ∈ ns → (m !! i).isSome := fun h => h i

@[rocq_alias dimsum.core.base.map_list_included_insert]
theorem map_list_included_insert (ns : List K) (m : M A) (i : K) (x : A) :
    map_list_included ns m → map_list_included ns (<[i := x]> m) := by
  intro h j hj
  unfold dom
  by_cases he : i = j
  · rw [get?_insert_eq he]; rfl
  · rw [get?_insert_ne he]; exact h j hj

@[rocq_alias dimsum.core.base.map_list_included_mono]
theorem map_list_included_mono (ns ns' : List K) (rs : M A) :
    map_list_included ns rs → ns' ⊆ ns → map_list_included ns' rs :=
  fun h hs i hi => h i (hs hi)

variable [Inhabited A]

@[rocq_alias dimsum.core.base.map_scramble_preorder]
instance map_scramble_preorder (ns : List K) :
    @Std.IsPreorder (M A) ⟨map_scramble ns⟩ :=
  @Std.IsPreorder.mk (M A) ⟨map_scramble ns⟩ (fun _ _ _ => rfl)
    (fun _ _ _ h h' i hi => (h i hi).trans (h' i hi))

instance (ns : List K) : Std.Refl (α := M A) (map_scramble ns) :=
  ⟨(map_scramble_preorder ns).le_refl⟩

instance (ns : List K) : Trans (α := M A) (map_scramble ns) (map_scramble ns) (map_scramble ns) :=
  ⟨(map_scramble_preorder ns).le_trans _ _ _⟩

@[rocq_alias dimsum.core.base.map_scramble_sym]
theorem map_scramble_sym (ns : List K) (m m' : M A) :
    map_scramble ns m m' ↔ map_scramble ns m' m :=
  ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩

@[rocq_alias dimsum.core.base.map_scramble_insert_r_in]
theorem map_scramble_insert_r_in (ns : List K) (m m' : M A) (i : K) (x : A) :
    i ∈ ns → (map_scramble ns m (<[i := x]> m') ↔ map_scramble ns m m') := by
  intro hi
  unfold map_scramble getD
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [get?_insert_ne (show i ≠ j from fun he => hj (he ▸ hi))]

@[rocq_alias dimsum.core.base.map_scramble_insert_r_not_in]
theorem map_scramble_insert_r_not_in (ns : List K) (m m' : M A) (i : K) (x : A) :
    i ∉ ns → (map_scramble ns m (<[i := x]> m') ↔
      m !!! i = x ∧ map_scramble (i::ns) m m') := by
  intro hi
  unfold map_scramble getD
  constructor
  · intro h
    refine ⟨by rw [h i hi,get?_insert_eq rfl]; rfl, ?_⟩
    intro j hj
    rw [h j (fun ht => hj (.tail _ ht)),get?_insert_ne]
    rintro rfl
    exact hj (.head _)
  · rintro ⟨he,h⟩ j hj
    by_cases hij : i = j
    · subst j; rw [get?_insert_eq rfl]; exact he
    · rw [get?_insert_ne hij]; exact h j (by simp [Ne.symm hij,hj])

@[rocq_alias dimsum.core.base.map_scramble_insert_l_in]
theorem map_scramble_insert_l_in (ns : List K) (m m' : M A) (i : K) (x : A) :
    i ∈ ns → (map_scramble ns (<[i := x]> m) m' ↔ map_scramble ns m m') := by
  intro h
  rw [map_scramble_sym, map_scramble_insert_r_in _ _ _ _ _ h, map_scramble_sym]

@[rocq_alias dimsum.core.base.map_scramble_insert_l_not_in]
theorem map_scramble_insert_l_not_in (ns : List K) (m m' : M A) (i : K) (x : A) :
    i ∉ ns → (map_scramble ns (<[i := x]> m) m' ↔
      m' !!! i = x ∧ map_scramble (i::ns) m m') := by
  intro h
  rw [map_scramble_sym, map_scramble_insert_r_not_in _ _ _ _ _ h, map_scramble_sym]

@[rocq_alias dimsum.core.base.map_scramble_eq]
theorem map_scramble_eq (ns : List K) (m : M A) : map_scramble ns m m := Std.Refl.refl m

@[rocq_alias dimsum.core.base.map_scramble_eq']
theorem map_scramble_eq' (ns : List K) (m : M A) : map_scramble ns m m ↔ True :=
  iff_true_intro (map_scramble_eq ns m)

@[rocq_alias dimsum.core.base.map_scramble_mono]
theorem map_scramble_mono (ns ns' : List K) (m m' : M A) :
    map_scramble ns m m' → ns ⊆ ns' → map_scramble ns' m m' :=
  fun h hs i hi => h i fun hm => hi (hs hm)

@[rocq_alias dimsum.core.base.map_preserved_preorder]
instance map_preserved_preorder (ns : List K) :
    @Std.IsPreorder (M A) ⟨map_preserved ns⟩ :=
  @Std.IsPreorder.mk (M A) ⟨map_preserved ns⟩ (fun _ _ _ => rfl)
    (fun _ _ _ h h' i hi => (h i hi).trans (h' i hi))

instance (ns : List K) : Std.Refl (α := M A) (map_preserved ns) :=
  ⟨(map_preserved_preorder ns).le_refl⟩

instance (ns : List K) : Trans (α := M A) (map_preserved ns) (map_preserved ns) (map_preserved ns) :=
  ⟨(map_preserved_preorder ns).le_trans _ _ _⟩

@[rocq_alias dimsum.core.base.map_preserved_sym]
theorem map_preserved_sym (ns : List K) (m m' : M A) :
    map_preserved ns m m' ↔ map_preserved ns m' m :=
  ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩

@[rocq_alias dimsum.core.base.map_preserved_insert_r_not_in]
theorem map_preserved_insert_r_not_in (ns : List K) (m m' : M A) (i : K) (x : A) :
    i ∉ ns → (map_preserved ns m (<[i := x]> m') ↔ map_preserved ns m m') := by
  intro hi
  unfold map_preserved getD
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [get?_insert_ne (show i ≠ j from fun he => hi (he ▸ hj))]

omit [LawfulFiniteMap M K] [Inhabited A] in
@[rocq_alias dimsum.core.base.map_preserved_insert_r_in]
theorem map_preserved_insert_r_in [DecidableEq K] [LawfulFiniteMap M K] [Inhabited A]
    (ns : List K) (m m' : M A) (i : K) (x : A) :
    i ∈ ns → (map_preserved ns m (<[i := x]> m') ↔
      m !!! i = x ∧ map_preserved (ns.filter fun j => decide (i ≠ j)) m m') := by
  intro hi
  unfold map_preserved getD
  constructor
  · intro h
    refine ⟨by rw [h i hi,get?_insert_eq rfl]; rfl, ?_⟩
    intro j hj
    obtain ⟨ht,hne⟩ := List.mem_filter.mp hj
    rw [h j ht,get?_insert_ne (of_decide_eq_true hne)]
  · rintro ⟨he,h⟩ j hj
    by_cases hij : i = j
    · subst j; rw [get?_insert_eq rfl]; exact he
    · rw [get?_insert_ne hij]; exact h j (List.mem_filter.mpr ⟨hj,decide_eq_true hij⟩)

@[rocq_alias dimsum.core.base.map_preserved_insert_l_not_in]
theorem map_preserved_insert_l_not_in (ns : List K) (m m' : M A) (i : K) (x : A) :
    i ∉ ns → (map_preserved ns (<[i := x]> m) m' ↔ map_preserved ns m m') := by
  intro h
  rw [map_preserved_sym,map_preserved_insert_r_not_in _ _ _ _ _ h,map_preserved_sym]

omit [LawfulFiniteMap M K] [Inhabited A] in
@[rocq_alias dimsum.core.base.map_preserved_insert_l_in]
theorem map_preserved_insert_l_in [DecidableEq K] [LawfulFiniteMap M K] [Inhabited A]
    (ns : List K) (m m' : M A) (i : K) (x : A) :
    i ∈ ns → (map_preserved ns (<[i := x]> m) m' ↔
      m' !!! i = x ∧ map_preserved (ns.filter fun j => decide (i ≠ j)) m m') := by
  intro h
  rw [map_preserved_sym,map_preserved_insert_r_in _ _ _ _ _ h,map_preserved_sym]

@[rocq_alias dimsum.core.base.map_preserved_eq]
theorem map_preserved_eq (ns : List K) (m : M A) : map_preserved ns m m := Std.Refl.refl m

@[rocq_alias dimsum.core.base.map_preserved_eq']
theorem map_preserved_eq' (ns : List K) (m : M A) : map_preserved ns m m ↔ True :=
  iff_true_intro (map_preserved_eq ns m)

@[rocq_alias dimsum.core.base.map_preserved_app]
theorem map_preserved_app (ns₁ ns₂ : List K) (m m' : M A) :
    map_preserved (ns₁ ++ ns₂) m m' ↔ map_preserved ns₁ m m' ∧ map_preserved ns₂ m m' := by
  simp only [map_preserved,List.mem_append,or_imp,forall_and]

@[rocq_alias dimsum.core.base.map_preserved_mono]
theorem map_preserved_mono (ns₁ ns₂ : List K) (m m' : M A) :
    map_preserved ns₁ m m' → ns₂ ⊆ ns₁ → map_preserved ns₂ m m' :=
  fun h hs i hi => h i (hs hi)

@[rocq_alias dimsum.core.base.map_preserved_nil]
theorem map_preserved_nil (m m' : M A) : map_preserved [] m m' := fun _ h => nomatch h

@[rocq_alias dimsum.core.base.map_preserved_nil']
theorem map_preserved_nil' (m m' : M A) (ns : List K) :
    ns = [] → map_preserved ns m m' := by
  rintro rfl
  exact map_preserved_nil m m'

@[rocq_alias dimsum.core.base.map_preserved_cons]
theorem map_preserved_cons (n : K) (ns : List K) (m m' : M A) :
    m !!! n = m' !!! n → map_preserved ns m m' → map_preserved (n::ns) m m' := by
  intro hn h i hi
  rcases List.mem_cons.mp hi with rfl | ht
  · exact hn
  · exact h i ht

@[rocq_alias dimsum.core.base.map_preserved_elem_of_eq]
theorem map_preserved_elem_of_eq (n : K) (ns : List K) (m m' : M A) :
    n ∈ ns → map_preserved ns m m' → m !!! n = m' !!! n := fun hn h => h n hn

@[rocq_alias dimsum.core.base.map_scramble_preserved]
theorem map_scramble_preserved (ns₁ ns₂ : List K) (m m' : M A) :
    map_scramble ns₁ m m' → ns₁.Disjoint ns₂ → map_preserved ns₂ m m' :=
  fun h hd i hi => h i fun hm => hd hm hi

attribute [irreducible] map_list_included map_scramble map_preserved

end RegisterLists

meta section
open Lean Meta Elab Tactic

/-- Simplify register updates and use a concrete register list to justify a lookup. -/
scoped elab "simplify_map_list" : tactic => focus do
  while true do
    let g ← instantiateMVars (← getMainTarget)
    unless g.isAppOf ``map_list_included && g.appArg!.isAppOf ``Iris.Std.PartialMap.insert do break
    evalTactic (← `(tactic| apply map_list_included_insert))
  evalTactic (← `(tactic| simp (config := {failIfUnchanged := false}) (disch := decide) only [
    map_scramble_insert_r_in, map_scramble_insert_r_not_in,
    map_scramble_insert_l_in, map_scramble_insert_l_not_in,
    map_preserved_insert_r_not_in, map_preserved_insert_r_in, map_preserved_insert_l_not_in,
    map_preserved_insert_l_in, map_scramble_eq', map_preserved_eq', and_true, true_and] at *))
  if (← getGoals).isEmpty then return
  withMainContext do
    let some (_,lhs,_) := (← getMainTarget).eq? | return
    unless lhs.isAppOf ``Option.isSome do return
    for d in ← getLCtx do
      if d.isImplementationDetail || !d.type.isAppOf ``map_list_included then continue
      let h ← Term.exprToSyntax d.toExpr
      if ← tryTactic (evalTactic (← `(tactic| (apply map_list_included_is_Some _ _ _ $h; decide)))) then
        return

end

/-! ## Linear monotonicity (1421–1482) -/

section Logic
open Iris Iris.BI Iris.BI.BIBase
local stepindex Nat
variable {PROP : Type _} [BI PROP]
local bi PROP

section Linear
variable {A : Type _}

@[rocq_alias dimsum.core.base.bi_mono1]
def bi_mono1 (P : (A → PROP) → PROP) (Q : A → PROP) : PROP :=
  iprop(∃ Q' : A → PROP, P Q' ∗ (∀ a, Q' a -∗ Q a))

@[rocq_alias dimsum.core.base.bi_mono1_intro0]
theorem bi_mono1_intro0 (P : (A → PROP) → PROP) (Q : A → PROP) :
    ⊢ P Q -∗ bi_mono1 P Q := by
  iintro HP
  unfold bi_mono1
  iexists Q
  iframe
  iintro %a $

@[rocq_alias dimsum.core.base.bi_mono1_mono]
theorem bi_mono1_mono (P : (A → PROP) → PROP) (Q₁ Q₂ : A → PROP) :
    ⊢ bi_mono1 P Q₁ -∗ (∀ x, Q₁ x -∗ Q₂ x) -∗ bi_mono1 P Q₂ := by
  unfold bi_mono1
  iintro ⟨%Q,HP,HQ₁⟩ HQ
  iexists Q
  iframe HP
  iintro %a H
  iapply HQ
  iapply HQ₁ $$ H

@[rocq_alias dimsum.core.base.bi_mono1_mono_l]
theorem bi_mono1_mono_l (P₁ P₂ : (A → PROP) → PROP) (Q : A → PROP) :
    ⊢ bi_mono1 P₁ Q -∗ (∀ R, P₁ R -∗ P₂ R) -∗ bi_mono1 P₂ Q := by
  unfold bi_mono1
  iintro ⟨%R,HP,HR⟩ HQ
  iexists R
  iframe HR
  iapply HQ $$ HP

@[rocq_alias dimsum.core.base.bi_mono1_elim]
theorem bi_mono1_elim (P : (A → PROP) → PROP) (Q : A → PROP) :
    ⊢ bi_mono1 P Q -∗ (∀ Q', (∀ x, Q' x -∗ Q x) -∗ P Q' -∗ P Q) -∗ P Q := by
  unfold bi_mono1
  iintro ⟨%R,H1,H2⟩ HP
  iapply HP $$ H2 H1

@[rocq_alias dimsum.core.base.bi_mono1_dup]
theorem bi_mono1_dup (P : (A → PROP) → PROP) (Q : A → PROP) :
    ⊢ bi_mono1 (bi_mono1 P) Q -∗ bi_mono1 P Q := by
  iintro H
  iapply bi_mono1_elim $$ H
  iintro %R HR HP
  iapply bi_mono1_mono $$ HP HR

@[rocq_alias dimsum.core.base.bi_mono1_intro]
theorem bi_mono1_intro (P : (A → PROP) → PROP) (Q Q' : A → PROP) :
    ⊢ P Q' -∗ (∀ x, Q' x -∗ Q x) -∗ bi_mono1 P Q := by
  iintro HP HQ
  iapply bi_mono1_mono $$ [HP] HQ
  iapply bi_mono1_intro0 $$ HP

end Linear

/-! ## Separating conjunctions over lists (1484–1554) -/

open BigSepL BigSepL2 BigSepM BigSepM2 BigSepS

section SepLists
variable {A B C : Type _}

@[rocq_alias dimsum.core.base.big_sepL_zip_with_same_length]
theorem big_sepL_zip_with_same_length (Φ : Nat → A → PROP) (f : B → C → A)
    (l₁ : List B) (l₂ : List C) :
    l₁.length = l₂.length →
    ([∗list] k ↦ x ∈ List.zipWith f l₁ l₂, Φ k x) ⊣⊢
      ([∗list] k ↦ x;y ∈ l₁;l₂, Φ k (f x y)) := by
  intro hl
  have he : List.zipWith f l₁ l₂ = (l₁.zip l₂).map (Function.uncurry f) := by
    clear hl
    induction l₁ generalizing l₂ with
    | nil => rfl
    | cons x l ih => cases l₂ <;> simp [Function.uncurry,ih]
  refine BiEntails.trans ?_ bigSepL2_alt.symm
  rw [he,bigSepL_map]
  exact ⟨and_intro (pure_intro hl) .rfl,and_elim_r⟩

@[rocq_alias dimsum.core.base.big_sepL_impl_frame]
theorem big_sepL_impl_frame (Φ Φ' : Nat → A → PROP) (l : List A) (P : PROP) :
    ⊢ ([∗list] k ↦ v ∈ l, Φ k v) -∗
      □ (∀ (k : Nat) v, ⌜l[k]? = some v⌝ → P -∗ Φ k v -∗ P ∗ Φ' k v) -∗
      P -∗ ([∗list] k ↦ v ∈ l, Φ' k v) ∗ P := by
  iintro Hm #Himpl HP
  iinduction l generalizing %Φ %Φ' Himpl Hm HP with
  | nil =>
    iframe HP
    iapply bigSepL_nil.mpr
    iapply bigSepL_nil.mp $$ Hm
  | cons a l ih =>
    icases bigSepL_cons.mp $$ Hm with ⟨Ha,Ht⟩
    ihave ⟨HP,Ha'⟩ := Himpl $$ %0 %a %rfl HP Ha
    ihave ⟨Ht',HP⟩ := ih $$ %(fun i => Φ (i+1)) %(fun i => Φ' (i+1)) [] Ht HP
    · iintro !> %k %v %hv HP H
      iapply Himpl $$ %(k+1) %v %hv HP H
    iframe HP
    iapply bigSepL_cons.mpr
    iframe

@[rocq_alias dimsum.core.base.big_sepL_impl_bupd_ex_frame]
theorem big_sepL_impl_bupd_ex_frame [BIUpdate PROP] {B : Type _} (P : B → PROP)
    (Φ Φ' : Nat → A → PROP) (l : List A) (b : B) :
    ⊢ ([∗list] k ↦ v ∈ l, Φ k v) -∗
      □ (∀ (k : Nat) v c, ⌜l[k]? = some v⌝ → P c -∗ Φ k v ==∗ ∃ c', P c' ∗ Φ' k v) -∗
      P b ==∗ ∃ b', ([∗list] k ↦ v ∈ l, Φ' k v) ∗ P b' := by
  iintro Hm #Himpl HP
  iinduction l generalizing %Φ %Φ' %b Himpl Hm HP with
  | nil =>
    imodintro
    iexists b
    iframe HP
    iapply bigSepL_nil.mpr
    iapply bigSepL_nil.mp $$ Hm
  | cons a l ih =>
    icases bigSepL_cons.mp $$ Hm with ⟨Ha,Ht⟩
    imod Himpl $$ %0 %a %b %rfl HP Ha with ⟨%c,HP,Ha'⟩
    imod ih $$ %(fun i => Φ (i+1)) %(fun i => Φ' (i+1)) %c [] Ht HP with ⟨%d,Ht',HP⟩
    · iintro !> %k %v %c' %hv HP H
      iapply Himpl $$ %(k+1) %v %c' %hv HP H
    imodintro
    iexists d
    iframe HP
    iapply bigSepL_cons.mpr
    iframe

@[rocq_alias dimsum.core.base.big_sepL_impl_bupd_frame]
theorem big_sepL_impl_bupd_frame [BIUpdate PROP] (Φ Φ' : Nat → A → PROP) (l : List A)
    (P : PROP) :
    ⊢ ([∗list] k ↦ v ∈ l, Φ k v) -∗
      □ (∀ (k : Nat) v, ⌜l[k]? = some v⌝ → P -∗ Φ k v ==∗ P ∗ Φ' k v) -∗
      P ==∗ ([∗list] k ↦ v ∈ l, Φ' k v) ∗ P := by
  iintro Hm #Himpl HP
  imod big_sepL_impl_bupd_ex_frame (fun _ : Unit => P) Φ Φ' l () $$ Hm [] HP with ⟨%_,H⟩
  · iintro !> %k %v %_ %hv HP H
    imod Himpl $$ %k %v %hv HP H with H
    imodintro
    iexists ()
    iexact H
  imodintro
  iexact H

@[rocq_alias dimsum.core.base.big_sepL2_const_sepL_l_1]
theorem big_sepL2_const_sepL_l_1 (Φ : Nat → A → PROP) (l₁ : List A) (l₂ : List B) :
    ([∗list] k ↦ x;_y ∈ l₁;l₂, Φ k x) ⊢ ([∗list] k ↦ x ∈ l₁, Φ k x) :=
  bigSepL2_const_sepL_left.1.trans and_elim_r

@[rocq_alias dimsum.core.base.big_sepL2_const_sepL_r_1]
theorem big_sepL2_const_sepL_r_1 (Φ : Nat → B → PROP) (l₁ : List A) (l₂ : List B) :
    ([∗list] k ↦ _x;y ∈ l₁;l₂, Φ k y) ⊢ ([∗list] k ↦ y ∈ l₂, Φ k y) :=
  bigSepL2_const_sepL_right.1.trans and_elim_r

end SepLists

/-! ## Separating conjunctions over maps (1556–1713) -/

section SepMap
variable {K M} [LawfulFiniteMap M K] {A}

@[rocq_alias dimsum.core.base.big_sepM_alter]
theorem big_sepM_alter [DecidableEq K] (f : A → A) (Φ : K → A → PROP) (m : M A) (i : K) :
    ([∗map] k ↦ y ∈ alter f i m, Φ k y) ⊣⊢
      ([∗map] k ↦ y ∈ m, Φ k (if k = i then f y else y)) := by
  induction m using LawfulFiniteMap.induction_on with
  | hemp =>
    rw [alter,get?_empty]
    exact bigSepM_empty.trans bigSepM_empty.symm
  | hins k y m hk ih =>
    refine BiEntails.trans ?_ (bigSepM_insert hk).symm
    by_cases he : k = i
    · subst i
      have eq : alter f k m = m := by rw [alter,hk]
      rw [ite_eq_left rfl, alter_eq_insert _ _ _ _ (get?_insert_eq rfl),insert_insert_same]
      rw [eq] at ih
      exact (bigSepM_insert hk).trans (sep_congr .rfl ih)
    · have e : alter f i (<[k := y]> m) = <[k := y]> (alter f i m) := by
        unfold alter
        rw [get?_insert_ne he]
        cases m !! i with
        | none => rfl
        | some => exact insert_insert_comm he
      have hk' : alter f i m !! k = none := (lookup_alter_ne _ m (Ne.symm he)).trans hk
      rw [e,ite_eq_right he]
      exact (bigSepM_insert hk').trans (sep_congr .rfl ih)

@[rocq_alias dimsum.core.base.big_sepM_map_seq]
theorem big_sepM_map_seq {N} [LawfulFiniteMap N Nat] (xs : List A) (n : Nat)
    (Φ : Nat → A → PROP) :
    ([∗map] k ↦ y ∈ (FiniteMap.map_seq n xs : N A), Φ k y) ⊣⊢
      ([∗list] i ↦ x ∈ xs, Φ (n+i) x) := by
  induction xs generalizing n with
  | nil =>
    rw [map_seq_nil]
    exact bigSepM_empty.trans bigSepL_nil.symm
  | cons x xs ih =>
    have hd : (FiniteMap.map_seq (n+1) xs : N A) !! n = none := by
      rw [get?_map_seq,ite_eq_right (by omega)]
    rw [map_seq_cons]
    refine (bigSepM_insert hd).trans (BiEntails.trans (sep_congr .rfl (ih (n+1))) ?_)
    refine BiEntails.trans ?_ bigSepL_cons.symm
    have h : (fun i => Φ (n+1+i)) = fun i => Φ (n+(i+1)) := by
      funext i
      rw [show n+1+i = n+(i+1) by omega]
    exact sep_congr .rfl (BiEntails.of_eq (congrArg (fun f => bigSepL f xs) h))

@[rocq_alias dimsum.core.base.big_sepM_map_seq_0]
theorem big_sepM_map_seq_0 {N} [LawfulFiniteMap N Nat] (xs : List A) (Φ : Nat → A → PROP) :
    ([∗map] k ↦ y ∈ (FiniteMap.map_seq 0 xs : N A), Φ k y) ⊣⊢
      ([∗list] i ↦ x ∈ xs, Φ i x) := by
  simpa only [Nat.zero_add] using big_sepM_map_seq (N := N) xs 0 Φ

section Kmap
variable {B N} [LawfulFiniteMap N B]

@[rocq_alias stdpp.fin_maps.lookup_kmap]
theorem lookup_kmap_at (f : K → B) [Inj Eq Eq f] (m : M A) (k : K) :
    (FiniteMap.kmap f m : N A) !! f k = m !! k := by
  apply Option.ext
  intro y
  rw [lookup_kmap_Some_strong _ _ _ _ (fun i j _ _ => Inj.inj i j)]
  constructor
  · rintro ⟨i,he,hi⟩
    exact (Inj.inj (f := f) (R := Eq) k i he).symm ▸ hi
  · exact fun h => ⟨k,rfl,h⟩

@[rocq_alias stdpp.fin_maps.kmap_insert]
theorem kmap_insert (f : K → B) [Inj Eq Eq f] (m : M A) (k : K) (x : A) :
    (FiniteMap.kmap f (<[k := x]> m) : N A) = <[f k := x]> (FiniteMap.kmap f m) := by
  apply equiv_iff_eq.mp
  intro j
  by_cases he : f k = j
  · subst j
    rw [lookup_kmap_at,get?_insert_eq rfl,get?_insert_eq rfl]
  rw [get?_insert_ne he]
  apply Option.ext
  intro y
  rw [lookup_kmap_Some_strong _ _ _ _ (fun i j _ _ => Inj.inj i j),
    lookup_kmap_Some_strong _ _ _ _ (fun i j _ _ => Inj.inj i j)]
  apply _root_.exists_congr
  intro i
  apply _root_.and_congr_right
  intro hi
  rw [get?_insert_ne (show k ≠ i from by rintro rfl; exact he hi.symm)]

@[rocq_alias dimsum.core.base.big_sepM_kmap_intro]
theorem big_sepM_kmap_intro (f : K → B) (m : M A) (Φ : B → A → PROP) [Inj Eq Eq f] :
    ([∗map] k ↦ y ∈ (FiniteMap.kmap f m : N A), Φ k y) ⊣⊢
      ([∗map] k ↦ y ∈ m, Φ (f k) y) := by
  classical
  induction m using LawfulFiniteMap.induction_on with
  | hemp =>
    have e : (FiniteMap.kmap f (∅ : M A) : N A) = ∅ := by
      apply equiv_iff_eq.mp
      intro j
      apply Option.ext
      intro y
      simp [lookup_kmap_Some_strong f _ _ _ (fun i j _ _ => Inj.inj (f := f) (R := Eq) i j),get?_empty]
    rw [e]
    exact bigSepM_empty.trans bigSepM_empty.symm
  | hins k x m hk ih =>
    have h : (FiniteMap.kmap f m : N A) !! f k = none := (lookup_kmap_at f m k).trans hk
    rw [kmap_insert]
    exact (bigSepM_insert h).trans ((sep_congr .rfl ih).trans (bigSepM_insert (Φ := fun i => Φ (f i)) (x := x) hk).symm)

@[rocq_alias dimsum.core.base.big_sepM_kmap_intro']
theorem big_sepM_kmap_intro' (f : K → B) (m : M A) (Φ : K → A → PROP) [Inj Eq Eq f]
    [BIAffine PROP] :
    ([∗map] k ↦ y ∈ (FiniteMap.kmap f m : N A), ∃ x, ⌜f x = k⌝ ∗ Φ x y) ⊣⊢
      ([∗map] k ↦ y ∈ m, Φ k y) := by
  refine (big_sepM_kmap_intro f m _).trans ⟨bigSepM_mono ?_,bigSepM_mono ?_⟩
  · intro k y _
    iintro ⟨%x,%he,H⟩
    have h := Inj.inj (f := f) (R := Eq) x k he
    subst x
    iexact H
  · intro k y _
    iintro H
    iexists k
    iframe
    ipureintro
    rfl

end Kmap

@[rocq_alias dimsum.core.base.big_sepM_impl_strong']
theorem big_sepM_impl_strong' {B} (Φ : K → A → PROP) (Ψ : K → B → PROP)
    (m₁ : M A) (m₂ : M B) [BIAffine PROP] :
    ⊢ ([∗map] k ↦ x ∈ m₁, Φ k x) -∗
      □ (∀ k y, (m₁ !! k).elim iprop(emp) (Φ k) -∗ ⌜m₂ !! k = some y⌝ → Ψ k y) -∗
      ([∗map] k ↦ y ∈ m₂, Ψ k y) := by
  classical
  iintro Hm Hi
  ihave ⟨H,-⟩ := bigSepM_impl_strong (Φ := Φ) (Ψ := Ψ) (m₁ := m₁) (m₂ := m₂) $$ [$Hm $Hi]
  iexact H

@[rocq_alias dimsum.core.base.big_sepM_delete_2]
theorem big_sepM_delete_2 (Φ : K → A → PROP) (m : M A) (i : K) :
    (∀ y, Affine (Φ i y)) →
    ⊢ ([∗map] k ↦ y ∈ m, Φ k y) -∗ ([∗map] k ↦ y ∈ PartialMap.delete m i, Φ k y) := by
  intro ha
  cases hi : m !! i with
  | some y =>
    haveI := ha y
    iintro Hm
    ihave ⟨-,H⟩ := (bigSepM_delete hi).mp $$ Hm
    iexact H
  | none =>
    rw [delete_of_get? hi]
    iintro $

@[rocq_alias dimsum.core.base.big_sepM_union_2]
theorem big_sepM_union_2 (Φ : K → A → PROP) (m₁ m₂ : M A) :
    (∀ i y, Affine (Φ i y)) →
    ⊢ ([∗map] k ↦ y ∈ m₁, Φ k y) -∗ ([∗map] k ↦ y ∈ m₂, Φ k y) -∗
      ([∗map] k ↦ y ∈ m₁ ∪ m₂, Φ k y) := by
  classical
  intro ha
  iintro Hm₁ Hm₂
  iinduction m₂ using LawfulFiniteMap.induction_on generalizing %m₁ Hm₁ Hm₂ with
  | hemp =>
    rw [union_empty_right]
    iapply sep_emp.mp
    iframe Hm₁
  | hins k x m hk ih =>
    icases (bigSepM_insert hk).mp $$ Hm₂ with ⟨Hx,Ht⟩
    ihave H := ih $$ %m₁ Hm₁ Ht
    cases he : m₁ !! k with
    | some y =>
      haveI := ha k x
      rw [← insert_union_r_Some _ _ _ _ (Option.isSome_of_eq_some he)]
      iexact H
    | none =>
      have hu : m₁ ∪ (<[k := x]> m) = <[k := x]> (m₁ ∪ m) := by
        apply equiv_iff_eq.mp
        intro j
        rw [get?_union,get?_insert,get?_insert,get?_union]
        split
        next h => subst j; rw [he]; rfl
        next => rfl
      rw [hu]
      iapply (bigSepM_insert (get?_union_none.mpr ⟨he,hk⟩)).mpr
      iframe

@[rocq_alias dimsum.core.base.big_sepM_impl_rel]
theorem big_sepM_impl_rel {K₁ K₂ M₁ M₂ A₁ A₂} [LawfulFiniteMap M₁ K₁] [LawfulFiniteMap M₂ K₂]
    (R : K₁ → A₁ → K₂ → A₂ → Prop) (Φ : K₁ → A₁ → PROP) (Φ' : K₂ → A₂ → PROP)
    (m₁ : M₁ A₁) (m₂ : M₂ A₂) [BIAffine PROP] :
    (∀ k₂ v₂, m₂ !! k₂ = some v₂ →
      ∃ k₁ v₁, R k₁ v₁ k₂ v₂ ∧ m₁ !! k₁ = some v₁ ∧ (Φ k₁ v₁ ⊢ Φ' k₂ v₂) ∧
        ∀ k₂' v₂', m₂ !! k₂' = some v₂' → R k₁ v₁ k₂' v₂' → k₂ = k₂') →
    ⊢ ([∗map] k ↦ v ∈ m₁, Φ k v) -∗ ([∗map] k ↦ v ∈ m₂, Φ' k v) := by
  classical
  intro hr
  iintro H
  iinduction m₂ using LawfulFiniteMap.induction_on generalizing %m₁ %hr H with
  | hemp =>
    iclear H
    iapply bigSepM_empty.mpr
    itrivial
  | hins k v m hk ih =>
    obtain ⟨i,x,_,hi,hΦ,hinj⟩ := hr k v (get?_insert_eq rfl)
    have lift (j : K₂) (y : A₂) (h : m !! j = some y) :
        (<[k := v]> m) !! j = some y := by
      have hj : k ≠ j := by rintro rfl; simp [hk] at h
      exact (get?_insert_ne hj).trans h
    icases (bigSepM_delete hi).mp $$ H with ⟨Hx,Ht⟩
    iapply (bigSepM_insert hk).mpr
    isplitl [Hx]
    · iapply hΦ $$ Hx
    · iapply ih $$ %(PartialMap.delete m₁ i) [] Ht
      ipureintro
      intro j y hj
      obtain ⟨i',x',hr',hi',he',hinj'⟩ := hr j y (lift _ _ hj)
      refine ⟨i',x',hr',get?_delete_some_iff.mpr ⟨?_,hi'⟩,he',
        fun j' y' h => hinj' j' y' (lift _ _ h)⟩
      rintro rfl
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      have := hinj j y (lift _ _ hj) hr'
      subst j
      simp [hk] at hj

@[rocq_alias dimsum.core.base.big_sepM_impl_frame]
theorem big_sepM_impl_frame (Φ Φ' : K → A → PROP) (m : M A) (P : PROP) :
    ⊢ ([∗map] k ↦ v ∈ m, Φ k v) -∗
      □ (∀ k v, ⌜m !! k = some v⌝ → P -∗ Φ k v -∗ P ∗ Φ' k v) -∗
      P -∗ ([∗map] k ↦ v ∈ m, Φ' k v) ∗ P := by
  classical
  iintro Hm #Himpl HP
  iinduction m using LawfulFiniteMap.induction_on generalizing Himpl Hm HP with
  | hemp =>
    iframe HP
    iapply bigSepM_empty.mpr
    iapply bigSepM_empty.mp $$ Hm
  | hins i x m hi ih =>
    icases (bigSepM_insert hi).mp $$ Hm with ⟨Hx,Ht⟩
    ihave ⟨HP,Hx'⟩ := Himpl $$ %i %x %(get?_insert_eq rfl) HP Hx
    ihave ⟨Ht',HP⟩ := ih $$ [] Ht HP
    · iintro !> %k %v %hv
      have hne : i ≠ k := by rintro rfl; simp [hi] at hv
      iapply Himpl $$ %k %v %((get?_insert_ne hne).trans hv)
    iframe HP
    iapply (bigSepM_insert hi).mpr
    iframe

@[rocq_alias dimsum.core.base.big_sepM_impl_bupd_ex_frame]
theorem big_sepM_impl_bupd_ex_frame [BIUpdate PROP] {B} (P : B → PROP)
    (Φ Φ' : K → A → PROP) (m : M A) (b : B) :
    ⊢ ([∗map] k ↦ v ∈ m, Φ k v) -∗
      □ (∀ k v c, ⌜m !! k = some v⌝ → P c -∗ Φ k v ==∗ ∃ c', P c' ∗ Φ' k v) -∗
      P b ==∗ ∃ b', ([∗map] k ↦ v ∈ m, Φ' k v) ∗ P b' := by
  classical
  iintro Hm #Himpl HP
  iinduction m using LawfulFiniteMap.induction_on generalizing %b Himpl Hm HP with
  | hemp =>
    imodintro
    iexists b
    iframe HP
    iapply bigSepM_empty.mpr
    iapply bigSepM_empty.mp $$ Hm
  | hins i x m hi ih =>
    icases (bigSepM_insert hi).mp $$ Hm with ⟨Hx,Ht⟩
    imod Himpl $$ %i %x %b %(get?_insert_eq rfl) HP Hx with ⟨%c,HP,Hx'⟩
    imod ih $$ %c [] Ht HP with ⟨%d,Ht',HP⟩
    · iintro !> %k %v %c' %hv
      have hne : i ≠ k := by rintro rfl; simp [hi] at hv
      iapply Himpl $$ %k %v %c' %((get?_insert_ne hne).trans hv)
    imodintro
    iexists d
    iframe HP
    iapply (bigSepM_insert hi).mpr
    iframe

@[rocq_alias dimsum.core.base.big_sepM_impl_bupd_frame]
theorem big_sepM_impl_bupd_frame [BIUpdate PROP] (Φ Φ' : K → A → PROP) (m : M A) (P : PROP) :
    ⊢ ([∗map] k ↦ v ∈ m, Φ k v) -∗
      □ (∀ k v, ⌜m !! k = some v⌝ → P -∗ Φ k v ==∗ P ∗ Φ' k v) -∗
      P ==∗ ([∗map] k ↦ v ∈ m, Φ' k v) ∗ P := by
  iintro Hm #Himpl HP
  imod big_sepM_impl_bupd_ex_frame (fun _ : Unit => P) Φ Φ' m () $$ Hm [] HP with ⟨%_,H⟩
  · iintro !> %k %v %_ %hv HP H
    imod Himpl $$ %k %v %hv HP H with H
    imodintro
    iexists ()
    iexact H
  imodintro
  iexact H

end SepMap

/-! ## Separating conjunctions over pairs of maps (1715–1768) -/

section SepMap₂
variable {K M} [LawfulFiniteMap M K] {A B}

@[rocq_alias dimsum.core.base.big_sepM2_list_to_map_2]
theorem big_sepM2_list_to_map_2 (xs : List (K × A)) (ys : List (K × B)) (Φ : A → B → PROP) :
    BIAffine PROP → xs.map Prod.fst = ys.map Prod.fst →
    ⊢ ([∗list] _k ↦ x;y ∈ xs.map Prod.snd;ys.map Prod.snd, Φ x y) -∗
      ([∗map] _k ↦ x;y ∈ (ofList xs : M A);(ofList ys : M B), Φ x y) := by
  intro h he
  iintro H
  iinduction xs generalizing %ys %he H with
  | nil =>
    cases ys with
    | nil =>
      simp only [List.map_nil, ofList, List.foldr_nil]
      iapply (bigSepM2_empty _).mpr
      iapply bigSepL2_nil.mp $$ H
    | cons => simp at he
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    cases ys with
    | nil => simp at he
    | cons y ys =>
      obtain ⟨j,b⟩ := y
      obtain ⟨hij,ht⟩ : i = j ∧ xs.map Prod.fst = ys.map Prod.fst := List.cons.inj he
      subst j
      rw [List.map_cons,List.map_cons,ofList_cons,ofList_cons]
      icases bigSepL2_cons.mp $$ H with ⟨Hx,Hxs⟩
      iapply bigSepM2_insert_elim (Φ := fun _ => Φ) $$ Hx
      iapply ih $$ %ys %ht Hxs

@[rocq_alias dimsum.core.base.big_sepM2_union]
theorem big_sepM2_union (m₁ m₁' : M A) (m₂ m₂' : M B) (Φ : K → A → B → PROP) :
    TCOr (∀ i x y, Affine (Φ i x y)) (∀ i x y, Absorbing (Φ i x y)) →
    ⊢ ([∗map] k ↦ x;y ∈ m₁;m₂, Φ k x y) -∗ ([∗map] k ↦ x;y ∈ m₁';m₂', Φ k x y) -∗
      ([∗map] k ↦ x;y ∈ m₁ ∪ m₁';m₂ ∪ m₂', Φ k x y) := by
  classical
  intro hor
  iintro H₁ H₂
  iinduction m₁ using LawfulFiniteMap.induction_on generalizing %m₂ H₁ H₂ with
  | hemp =>
    ihave %he := bigSepM2_empty_right _ _ $$ H₁
    rw [he,union_empty_left,union_empty_left]
    iexact H₂
  | hins i x m hi ih =>
    ihave %hd := bigSepM2_dom _ _ _ $$ H₁
    have h : dom m₂ i := by
      rw [← hd,dom,get?_insert_eq rfl]; rfl
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp h
    rw [← insert_delete_cancel hy,← union_insert_left,← union_insert_left]
    haveI inst : TCOr (∀ a b, Affine (Φ i a b)) (Absorbing (Φ i x y)) := by
      cases hor with
      | @l h => exact .l (t := h i)
      | @r h => exact .r (u := h i x y)
    icases (bigSepM2_insert hi (get?_delete_eq rfl)).mp $$ H₁ with ⟨Hx,Ht⟩
    iapply bigSepM2_insert_elim $$ Hx
    iapply ih $$ %(PartialMap.delete m₂ i) Ht H₂

@[rocq_alias dimsum.core.base.big_sepM2_delete_2]
theorem big_sepM2_delete_2 (Φ : K → A → B → PROP) (m₁ : M A) (m₂ : M B) (i : K) :
    (∀ y : A × B, Affine (Φ i y.1 y.2)) →
    ([∗map] k ↦ x;y ∈ m₁;m₂, Φ k x y) ⊢
      ([∗map] k ↦ x;y ∈ PartialMap.delete m₁ i;PartialMap.delete m₂ i, Φ k x y) := by
  intro ha
  refine bigSepM2_alt.mp.trans (Entails.trans ?_ bigSepM2_alt.mpr)
  rw [zipWith_delete]
  apply pure_elim_left
  intro hd
  refine and_intro (pure_intro ?_) (wand_entails (big_sepM_delete_2 _ _ _ ha))
  funext k
  by_cases h : i = k
  · rw [dom,dom,get?_delete_eq h,get?_delete_eq h]; rfl
  · rw [dom,dom,get?_delete_ne h,get?_delete_ne h]
    exact congrFun hd k

end SepMap₂

/-! ## Separating conjunctions over finite sets (1770–1840) -/

section SepSet
variable {A S} [LawfulFiniteSet S A]

@[rocq_alias dimsum.core.base.big_sepS_exist]
theorem big_sepS_exist {V M} [LawfulFiniteMap M A] (Φ : A → V → PROP) (s : S) :
    ([∗set] k ∈ s, ∃ v, Φ k v) ⊢
      ∃ m : M V, ⌜s = FiniteMap.dom_set m⌝ ∗ ([∗map] k ↦ v ∈ m, Φ k v) := by
  induction s using FiniteSet.set_ind with
  | hemp =>
    iintro H
    iexists (∅ : M V)
    isplitr
    · ipureintro; exact dom_empty_L.symm
    · iapply bigSepM_empty.mpr
      iapply bigSepS_empty.mp $$ H
  | hadd k s hk ih =>
    iintro H
    icases (bigSepS_insert hk).mp $$ H with ⟨⟨%v,Hv⟩,Hs⟩
    icases ih $$ Hs with ⟨%m,Hm⟩
    icases Hm with ⟨He,Hm⟩
    icases He with %he
    subst s
    have hn := Option.not_isSome_iff_eq_none.mp (mt mem_dom_set.mpr hk)
    iexists (<[k := v]> m)
    isplitr
    · ipureintro; rw [dom_insert_L,LawfulSet.insert_union]
    · iapply (bigSepM_insert hn).mpr
      iframe

section Image
variable {K M} [LawfulFiniteMap M K]

private theorem map_img_empty_L : (map_img (∅ : M A) : S) = ∅ := by
  classical
  apply LawfulSet.ext
  intro x
  simp [elem_of_map_img,get?_empty,mem_empty]

@[rocq_alias dimsum.core.base.big_sepS_map_img_1]
theorem big_sepS_map_img_1 (Φ : A → PROP) (m : M A) :
    (∀ i j k, m !! i = some k → m !! j = some k → i = j) →
    ([∗set] k ∈ (map_img m : S), Φ k) ⊢ ([∗map] _i ↦ k ∈ m, Φ k) := by
  classical
  induction m using LawfulFiniteMap.induction_on with
  | hemp =>
    intro _
    rw [map_img_empty_L]
    exact bigSepS_empty.mp.trans bigSepM_empty.mpr
  | hins i x m hi ih =>
    intro hinj
    have lift {j : K} {k : A} (h : m !! j = some k) : (<[i := x]> m) !! j = some k := by
      have hne : i ≠ j := by rintro rfl; simp [hi] at h
      exact (get?_insert_ne hne).trans h
    have hx : x ∉ (map_img (PartialMap.delete m i) : S) := by
      rw [elem_of_map_img]
      rintro ⟨j,hj⟩
      obtain ⟨hne,h⟩ := get?_delete_some_iff.mp hj
      exact hne (hinj i j _ (get?_insert_eq rfl) (lift h))
    rw [map_img_insert_L,← LawfulSet.insert_union]
    refine (bigSepS_insert hx).mp.trans (Entails.trans ?_ (bigSepM_insert hi).mpr)
    rw [delete_of_get? hi]
    exact sep_mono .rfl (ih fun j j' k h h' => hinj j j' k (lift h) (lift h'))

@[rocq_alias dimsum.core.base.big_sepS_map_img_2]
theorem big_sepS_map_img_2 (Φ : A → PROP) (m : M A) :
    (∀ x, TCOr (Affine (Φ x)) (Absorbing (Φ x))) →
    ([∗map] _i ↦ k ∈ m, Φ k) ⊢ ([∗set] k ∈ (map_img m : S), Φ k) := by
  classical
  intro hor
  induction m using LawfulFiniteMap.induction_on with
  | hemp =>
    rw [map_img_empty_L]
    exact bigSepM_empty.mp.trans bigSepS_empty.mpr
  | hins i x m hi ih =>
    rw [map_img_insert_L,delete_of_get? hi,← LawfulSet.insert_union]
    haveI := hor x
    exact (bigSepM_insert hi).mp.trans ((sep_mono .rfl ih).trans (wand_elim bigSepS_insert_elim))

end Image

@[rocq_alias dimsum.core.base.big_sepS_map]
theorem big_sepS_map {B T} [LawfulFiniteSet T B] (f : A → B) (Φ : B → PROP) (s : S) :
    Inj Eq Eq f →
    ([∗set] k ∈ (FiniteSet.map f s : T), Φ k) ⊣⊢ ([∗set] k ∈ s, Φ (f k)) := by
  intro hinj
  induction s using FiniteSet.set_ind with
  | hemp =>
    rw [FiniteSet.map_empty]
    exact bigSepS_empty.trans bigSepS_empty.symm
  | hadd x s hx ih =>
    rw [LawfulSet.insert_union,FiniteSet.map_union,FiniteSet.map_singleton]
    have hd : {f x} ## (FiniteSet.map f s : T) := by
      rw [LawfulSet.disjoint_singleton_left, FiniteSet.mem_map]
      rintro ⟨y,he,hy⟩
      exact hx (hinj.inj y x he ▸ hy)
    refine (bigSepS_union hd).trans (BiEntails.trans ?_
      (bigSepS_union (LawfulSet.disjoint_singleton_left.mpr hx)).symm)
    exact sep_congr (bigSepS_singleton.trans (bigSepS_singleton (Φ := fun y => Φ (f y))).symm) ih

@[rocq_alias dimsum.core.base.big_sepS_dom]
theorem big_sepS_dom {B M} [LawfulFiniteMap M A] (Φ : A → PROP) (m : M B) :
    ([∗set] k ∈ (FiniteMap.dom_set m : S), Φ k) ⊣⊢ ([∗map] k ↦ _v ∈ m, Φ k) := by
  classical
  induction m using LawfulFiniteMap.induction_on with
  | hemp =>
    rw [dom_empty_L]
    exact bigSepS_empty.trans bigSepM_empty.symm
  | hins i x m hi ih =>
    rw [dom_insert_L]
    have hd : {i} ## (FiniteMap.dom_set m : S) := by
      rw [LawfulSet.disjoint_singleton_left,mem_dom_set,hi]; simp
    refine (bigSepS_union hd).trans (BiEntails.trans ?_ (bigSepM_insert hi).symm)
    exact sep_congr bigSepS_singleton ih

end SepSet

end Logic
end DimSum
