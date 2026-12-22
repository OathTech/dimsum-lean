/-
DimSum, dimsum/satisfiable.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import Iris.Algebra.Updates
public import Iris.Instances.UPred
public import Iris.ProofMode
public import Iris.Std.RocqPorting

/-! Satisfiability at index zero and proof-mode tactics. -/

@[expose] public section

namespace DimSum

open Iris Iris.BI Iris.ORA
local stepindex Nat

section satisfiable
variable {M : Type _} [UORA M]
local bi (UPred M)

@[rocq_alias dimsum.core.satisfiable.satisfiable]
def satisfiable (P : UPred M) : Prop :=
  ∃ x : ValidAt M 0, P.holds 0 x

@[rocq_alias dimsum.core.satisfiable.satisfiable_proper]
theorem satisfiable_proper {P Q : UPred M} (h : P = Q) :
    satisfiable P ↔ satisfiable Q := by
  have he : P ≡{0}≡ Q := h ▸ .rfl
  constructor
  · rintro ⟨x,hP⟩
    exact ⟨x,uPred_holds_ne he.symm (Nat.le_refl 0) x.property x.property hP⟩
  · rintro ⟨x,hQ⟩
    exact ⟨x,uPred_holds_ne he (Nat.le_refl 0) x.property x.property hQ⟩

@[rocq_alias dimsum.core.satisfiable.satisfiable_valid]
theorem satisfiable_valid (x : M) :
    satisfiable (UPred.ownM x) → ✓{0} x :=
  fun ⟨y,h⟩ => validN_of_ordN h y.property

@[rocq_alias dimsum.core.satisfiable.satisfiable_mono]
theorem satisfiable_mono (x y : UPred M) :
    satisfiable x → (x ⊢ y) → satisfiable y :=
  fun ⟨r,h⟩ he => ⟨r,he 0 r h⟩

@[rocq_alias dimsum.core.satisfiable.satisfiable_emp_valid]
theorem satisfiable_emp_valid (y : UPred M) :
    (⊢ y) → satisfiable y :=
  satisfiable_mono iprop(emp) y ⟨⟨unit,unit_validN⟩,ordN_refl unit⟩

@[rocq_alias dimsum.core.satisfiable.satisfiable_pure_1]
theorem satisfiable_pure_1 (φ : Prop) :
    φ → satisfiable (M := M) iprop(⌜φ⌝) :=
  fun h => satisfiable_emp_valid _ (pure_intro h)

@[rocq_alias dimsum.core.satisfiable.satisfiable_pure_2]
theorem satisfiable_pure_2 (φ : Prop) :
    satisfiable (M := M) iprop(⌜φ⌝) → φ :=
  fun ⟨_,h⟩ => h

@[rocq_alias dimsum.core.satisfiable.satisfiable_exist_1]
theorem satisfiable_exist_1 {A : Type _} (P : A → UPred M) :
    (∃ x, satisfiable (P x)) → satisfiable iprop(∃ x, P x) :=
  fun ⟨x,h⟩ => satisfiable_mono _ _ h (exists_intro x)

@[rocq_alias dimsum.core.satisfiable.satisfiable_exist_2]
theorem satisfiable_exist_2 {A : Type _} (P : A → UPred M) :
    satisfiable iprop(∃ x, P x) → ∃ x, satisfiable (P x) := by
  rintro ⟨x,p,⟨a,rfl⟩,hp⟩
  exact ⟨a,x,hp⟩

@[rocq_alias dimsum.core.satisfiable.satisfiable_sep_2]
theorem satisfiable_sep_2 [IncOrd M] (P₁ P₂ : UPred M) :
    satisfiable iprop(P₁ ∗ P₂) → satisfiable P₁ ∧ satisfiable P₂ :=
  fun h => ⟨satisfiable_mono _ _ h sep_elim_left, satisfiable_mono _ _ h sep_elim_right⟩

@[rocq_alias dimsum.core.satisfiable.satisfiable_and_2]
theorem satisfiable_and_2 (P₁ P₂ : UPred M) :
    satisfiable iprop(P₁ ∧ P₂) → satisfiable P₁ ∧ satisfiable P₂ :=
  fun h => ⟨satisfiable_mono _ _ h and_elim_l, satisfiable_mono _ _ h and_elim_r⟩

@[rocq_alias dimsum.core.satisfiable.satisfiable_bupd_2]
theorem satisfiable_bupd_2 (x : UPred M) :
    satisfiable iprop(|==> x) → satisfiable x := by
  rintro ⟨r,h⟩
  obtain ⟨y,hy,hp⟩ := h 0 unit (Nat.le_refl 0) (by rw [unit_right_id]; exact r.property)
  exact ⟨⟨y,validN_op_left hy⟩,hp⟩

@[rocq_alias dimsum.core.satisfiable.satisfiable_bmono]
theorem satisfiable_bmono (x y : UPred M) :
    satisfiable x → (x ⊢ |==> y) → satisfiable y :=
  fun h he => satisfiable_bupd_2 _ (satisfiable_mono _ _ h he)

@[rocq_alias dimsum.core.satisfiable.satisfiable_init]
theorem satisfiable_init (x : M) (y : UPred M) :
    ✓ x → (UPred.ownM x ⊢ |==> y) → satisfiable y :=
  fun hx => satisfiable_bmono (UPred.ownM x) y ⟨⟨x,hx.validN⟩,ordN_refl x⟩

@[rocq_alias dimsum.core.satisfiable.iSat_end]
def iSat_end (Φ : Prop) : UPred M :=
  iprop(∃ P' : UPred M, P' ∗ ⌜satisfiable P' → Φ⌝)

@[rocq_alias dimsum.core.satisfiable.sat_start_bupd_elim_tac]
theorem sat_start_bupd_elim_tac [IncOrd M] (P : UPred M) (Φ : Prop) :
    satisfiable P → (P ⊢ |==> iSat_end Φ) → Φ := by
  intro h he
  have h' := satisfiable_bupd_2 _ (satisfiable_mono _ _ h he)
  obtain ⟨Q,hq⟩ := satisfiable_exist_2 (fun Q : UPred M => iprop(Q ∗ ⌜satisfiable Q → Φ⌝)) h'
  obtain ⟨hs,hf⟩ := satisfiable_sep_2 _ _ hq
  exact satisfiable_pure_2 _ hf hs

@[rocq_alias dimsum.core.satisfiable.sat_start_elim_tac]
theorem sat_start_elim_tac [IncOrd M] (P : UPred M) (Φ : Prop) :
    satisfiable P → (P ⊢ iSat_end Φ) → Φ := by
  intro h he
  have h' := satisfiable_mono _ _ h he
  obtain ⟨Q,hq⟩ := satisfiable_exist_2 (fun Q : UPred M => iprop(Q ∗ ⌜satisfiable Q → Φ⌝)) h'
  obtain ⟨hs,hf⟩ := satisfiable_sep_2 _ _ hq
  exact satisfiable_pure_2 _ hf hs

end satisfiable

section tactics
variable {PROP : Type _} [BI PROP]

/-- The proof mode stores its environment in the left argument of the entailment.
Retain the entire annotated proposition for the next invocation of the proof mode. -/
@[rocq_alias dimsum.core.satisfiable.sat_of_envs]
def sat_of_envs (Δ : PROP) : PROP := Δ

@[rocq_alias dimsum.core.satisfiable.tac_sat_accu]
theorem tac_sat_accu (Δ P : PROP) :
    sat_of_envs Δ = P → (Δ ⊢ P) := by
  rintro rfl
  exact .rfl

@[rocq_alias dimsum.core.satisfiable.tac_sat_start_proof]
theorem tac_sat_start_proof (Δ P : PROP) :
    (Δ ⊢ P) → (sat_of_envs Δ ⊢ P) := id

end tactics

/-- Unpack the validity witness as in the source definition. -/
theorem satisfiable_iff_holds {M : Type _} [UORA M] (P : UPred M) :
    satisfiable P ↔ ∃ x : M, ∃ hv : ✓{0} x, P.holds_unpacked 0 x hv :=
  ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,h⟩, fun ⟨x,hv,h⟩ => ⟨⟨x,hv⟩,h⟩⟩

meta section
open Lean Meta Elab Tactic Iris.ProofMode

scoped elab "iSatStartProof" : tactic => withMainContext do
  let some (_,_,P,Q) := parseEntails? (← instantiateMVars (← getMainTarget)) | return
  unless P.isAppOfArity ``sat_of_envs 2 do return
  let Δ := P.appArg!
  let pf ← mkAppM ``tac_sat_start_proof #[Δ,Q]
  liftMetaTactic fun g => do
    let [next] ← g.apply pf | throwError "expected an entailment"
    let type ← mkAppM ``Entails' #[Δ,Q]
    unless (parseIrisGoal? type).isSome do throwError "malformed proof-mode environment"
    return [← next.change type]

scoped elab "iSatAccu" : tactic => do
  ProofModeM.runTactic `iSatAccu fun g ctx => do
    unless ctx.goal.isMVar do throwIPMError "expected a metavariable"
    let Δ := ctx.hyps.tm
    let P ← mkAppM ``sat_of_envs #[Δ]
    unless ← isDefEq ctx.goal P do throwIPMError "cannot assign the proof-mode environment"
    g.assign (← mkAppM ``tac_sat_accu #[Δ,P,← mkEqRefl P])

-- A rewritten continuation may carry source metadata around a premise.
-- Ignore the outer annotation when inspecting the application spine.
def satSpine (e : Expr) : MetaM Expr := do
  return (← instantiateMVars e).consumeMData

def selectSat (named : Option Ident) (M : Option Expr) : TacticM Expr := do
  if let some ident := named then
    let h ← getFVarId ident
    unless (← satSpine (← h.getType)).isAppOfArity ``satisfiable 3 do
      throwErrorAt ident "expected a satisfiability hypothesis"
    return mkFVar h
  let mut found := none
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← satSpine decl.type
    unless ty.isAppOfArity ``satisfiable 3 do continue
    if let some M := M then
      unless ← isDefEq M ty.getAppArgs[0]! do continue
    if found.isSome then throwError "multiple satisfiability hypotheses, supply a name"
    found := some decl.toExpr
  let some h := found | throwError "no matching satisfiability hypothesis"
  return h

def applySat (rule : Name) (mono : Bool) (named : Option Ident) : TacticM Unit :=
    withMainContext do
  let target ← satSpine (← getMainTarget)
  if mono && !target.isAppOfArity ``satisfiable 3 then throwError "expected a satisfiability goal"
  let h ← selectSat named (if mono then some target.getAppArgs[0]! else none)
  let P := (← satSpine (← inferType h)).appArg!
  let pf ← mkAppM rule #[P,if mono then target.appArg! else target,h]
  liftMetaTactic fun g => do
    let [next] ← g.apply pf | throwError "expected a single entailment"
    if mono then return [next]
    return [← next.clear h.fvarId!]
  evalTactic (← `(tactic| iSatStartProof))

scoped elab "iSatStart" h:(colGt ident)? : tactic => applySat ``sat_start_elim_tac false h
scoped elab "iSatStartBupd" h:(colGt ident)? : tactic => applySat ``sat_start_bupd_elim_tac false h

scoped elab "iSatStop" h:(colGt ident)? : tactic => withMainContext do
  let some ctx := parseIrisGoal? (← instantiateMVars (← getMainTarget))
    | throwError "expected a proof-mode goal"
  unless ctx.goal.isAppOfArity ``iSat_end 3 do throwError "expected iSat_end"
  let h := h.getD (mkIdent (← mkFreshUserName `h))
  evalTactic (← `(tactic| (
    unfold iSat_end
    iexists _
    isplitl
    iSatAccu
    ipureintro
    intro $h:ident)))

scoped elab "iSatClear" : tactic => withMainContext do
  let mut g ← getMainGoal
  for decl in (← getLCtx).getFVarIds.reverse do
    if (← satSpine (← decl.getType)).isAppOfArity ``satisfiable 3 then
      g ← g.clear decl
  replaceMainGoal [g]

scoped elab "iSatMono" h:(colGt ident)? : tactic => applySat ``satisfiable_mono true h
scoped elab "iSatMonoBupd" h:(colGt ident)? : tactic => applySat ``satisfiable_bmono true h

end

end DimSum
