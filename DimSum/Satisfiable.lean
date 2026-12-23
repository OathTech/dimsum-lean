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

/-- Restore a context saved by `iSatStop`. A fresh assertion is already an
ordinary entailment, ready for `iintro`. -/
scoped elab "iSatStartProof" : tactic => withMainContext do
  let some (_, _, P, Q) := parseEntails? (← instantiateMVars (← getMainTarget))
    | throwError "expected an entailment"
  let some #[_, Δ] := P.consumeMData.appM? ``sat_of_envs | return
  let pf ← mkAppM ``tac_sat_start_proof #[Δ,Q]
  liftMetaTactic fun g => do
    let [next] ← g.apply pf | throwError "expected an entailment"
    let type ← mkAppM ``Entails' #[Δ,Q]
    unless (parseIrisGoal? type).isSome do throwError "malformed proof-mode environment"
    return [← next.change type]

/-- Instantiate an open postcondition with the named persistent and spatial contexts. -/
scoped elab "iSatAccu" : tactic => do
  ProofModeM.runTactic `iSatAccu fun g ctx => do
    unless ctx.goal.isMVar do throwIPMError "expected a metavariable"
    let Δ := ctx.hyps.tm
    let P ← mkAppM ``sat_of_envs #[Δ]
    unless ← isDefEq ctx.goal P do throwIPMError "cannot assign the proof-mode environment"
    g.assign (← mkAppM ``tac_sat_accu #[Δ,P,← mkEqRefl P])

/-- Use `h : satisfiable P` in a proof of a proposition. Introduce `P` with `iintro`,
or resume the saved context if `h` came from `iSatStop`. Finish with `iSatStop`. -/
scoped macro "iSatStart " h:ident : tactic =>
  `(tactic| (refine sat_start_elim_tac _ _ $h ?_; clear $h; iSatStartProof))

/-- Like `iSatStart h`, with a basic update around the proof of the conclusion. -/
scoped macro "iSatStartBupd " h:ident : tactic =>
  `(tactic| (refine sat_start_bupd_elim_tac _ _ $h ?_; clear $h; iSatStartProof))

/-- Reduce `satisfiable Q` to `P ⊢ Q` using `h : satisfiable P`. -/
scoped macro "iSatMono " h:ident : tactic =>
  `(tactic| (refine satisfiable_mono _ _ $h ?_; iSatStartProof))

/-- Reduce `satisfiable Q` to `P ⊢ |==> Q` using `h : satisfiable P`. -/
scoped macro "iSatMonoBupd " h:ident : tactic =>
  `(tactic| (refine satisfiable_bmono _ _ $h ?_; iSatStartProof))

/-- Return to the Lean proposition. Use `iSatStop h` to keep the context for
a later `iSatStart h` or `iSatMono h`. A bare `iSatStop` keeps only the pure facts. -/
scoped macro "iSatStop" h:(colGt ident)? : tactic => do
  let binder ← match h with
    | some name => `(tactic| intro $name:ident)
    | none => `(tactic| rintro -)
  `(tactic| (
    unfold iSat_end
    iexists _
    isplitl
    iSatAccu
    ipureintro
    $binder:tactic))

end

end DimSum
