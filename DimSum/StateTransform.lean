/-
DimSum, dimsum/state_transform.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques

/-! Changing a module's representation of states. -/

@[expose] public section

namespace DimSum

universe s e
variable {EV : Type e} {S : Type s}

@[rocq_alias dimsum.core.state_transform.StateTransformWf]
class StateTransformWf (m : ModTrans EV) (R : S → m.m_state → Prop) : Prop where
  stwf_fun (x : S) (y y' : m.m_state) : R x y → R x y' → y = y'
  stwf_exist (x : S) (y y' : m.m_state) (k : Option EV) (P : m.m_state → Prop) :
    m.m_step y k P → P y' → R x y → ∃ x', R x' y'

attribute [rocq_alias dimsum.core.state_transform.Build_StateTransformWf] StateTransformWf.mk
attribute [rocq_alias dimsum.core.state_transform.stwf_fun] StateTransformWf.stwf_fun
attribute [rocq_alias dimsum.core.state_transform.stwf_exist] StateTransformWf.stwf_exist
export StateTransformWf (stwf_fun stwf_exist)

@[rocq_alias dimsum.core.state_transform.state_transform_step]
inductive state_transform_step (m : ModTrans EV) (R : S → m.m_state → Prop) :
    S → Option EV → (S → Prop) → Prop where
  | StateTransformStep {σ σ' e P} :
      m.m_step σ' e P → R σ σ' →
      state_transform_step m R σ e (fun x => ∃ y, R x y ∧ P y)

attribute [rocq_alias dimsum.core.state_transform.StateTransformStep]
  state_transform_step.StateTransformStep
export state_transform_step (StateTransformStep)

@[rocq_alias dimsum.core.state_transform.state_transform_trans, instance_reducible]
def state_transform_trans (m : ModTrans EV) (R : S → m.m_state → Prop) : ModTrans EV :=
  ⟨state_transform_step m R⟩

@[rocq_alias dimsum.core.state_transform.mod_state_transform_vis_no_all]
theorem mod_state_transform_vis_no_all (m : ModTrans EV) (R : S → m.m_state → Prop)
    [VisNoAng m] :
    (∀ y e P z, m.m_step y (some e) P → P z → ∃ x, ∀ x', R x' z ↔ x = x') →
    VisNoAng (state_transform_trans m R) := by
  intro h
  constructor
  intro σ k P hs
  cases hs with
  | StateTransformStep hs _ =>
    obtain ⟨z,hz⟩ := vis_no_all (m := m) _ k _ hs
    obtain ⟨x,hx⟩ := h _ k _ z hs ((hz z).mpr rfl)
    refine ⟨x,?_⟩
    intro x'
    constructor
    · rintro ⟨y,hr,hy⟩
      exact ((hx x').mp ((hz y).mp hy ▸ hr)).symm
    · rintro rfl
      exact ⟨z,(hx _).mpr rfl,(hz _).mpr rfl⟩

@[rocq_alias dimsum.core.state_transform.state_transform_mod]
abbrev state_transform_mod (m : Module EV) (R : S → m.m_trans.m_state → Prop) (σ : S) : Module EV :=
  ⟨state_transform_trans m.m_trans R,σ⟩

@[rocq_alias dimsum.core.state_transform.mod_state_transform_nil]
theorem mod_state_transform_nil (m : ModTrans EV) (R : S → m.m_state → Prop)
    (σ : S) (σ' : m.m_state) (P : S → Prop) (Q : m.m_state → Prop) :
    σ' ~{m, tnil}~>ₜ Q → R σ σ' → (∀ x y, Q y → R x y → P x) →
    σ ~{state_transform_trans m R, tnil}~>ₜ P := by
  intro ht
  have h := thas_trace_nil_inv m σ' Q ht
  clear ht
  suffices hs : ∀ xs σ' Q, σ' ~{m, xs}~>ₜₛ Q → xs ⊆ tnil → ∀ σ (P : S → Prop),
      R σ σ' → (∀ x y, Q y → R x y → P x) → σ ~{state_transform_trans m R, tnil}~>ₜ P
    from hs _ _ _ h .nil σ P
  intro xs y Q h
  induction h with
  | TSTraceEnd h _ =>
    exact fun _ x _ hr hp => TTraceEnd (hp x _ h hr) .nil
  | @TSTraceStep _ _ _ k _ _ hs _ he ih =>
    intro hn x P hr hp
    have hsub := subtrace.trans he hn
    cases k with
    | some _ => cases hsub
    | none =>
      refine TTraceStepNone _ _ _ _ _ (StateTransformStep hs hr) ?_
      rintro u ⟨v,hu,hv⟩
      exact ih v hv hsub u P hu hp

@[rocq_alias dimsum.core.state_transform.state_transform_mod_trefines]
theorem state_transform_mod_trefines {S₁ S₂ : Type (max s e)}
    (m₁ m₂ : Module.{max s e,e} EV)
    (R₁ : S₁ → m₁.m_trans.m_state → Prop) (R₂ : S₂ → m₂.m_trans.m_state → Prop)
    (σ₁ : S₁) (σ₂ : S₂) [wf : StateTransformWf m₁.m_trans R₁] :
    trefines m₁ m₂ → R₁ σ₁ m₁.m_init → R₂ σ₂ m₂.m_init →
    trefines (state_transform_mod m₁ R₁ σ₁) (state_transform_mod m₂ R₂ σ₂) := by
  rcases m₁ with ⟨m₁,i⟩
  rcases m₂ with ⟨m₂,t⟩
  dsimp only at R₁ R₂ wf
  obtain ⟨heq,hstep⟩ := wf
  intro href h₁ h₂
  apply wp_implies_refines
  intro n
  have hw := wp_complete.{s,e} _ _ href n
  refine o_lt_ind (fun j => ∀ x y i t, R₁ x i → R₂ y t → wp m₁ m₂ j i t →
    wp (state_transform_trans m₁ R₁) (state_transform_trans m₂ R₂) j x y)
    ?_ n σ₁ σ₂ i t h₁ h₂ hw
  intro j ih x y i t hi ht hw
  apply Wp_step
  intro P j' k ho hs
  cases hs with
  | StateTransformStep hs hr =>
    rename_i i' P
    have he := heq x i' i hr hi
    subst i'
    obtain ⟨Q,hq,hc⟩ := wp.unfold.mp hw P k j' ho hs
    have finish : ∀ u v, Q v → R₂ u v →
        ∃ a, (∃ z, R₁ a z ∧ P z) ∧
          wp (state_transform_trans m₁ R₁) (state_transform_trans m₂ R₂) j' a u := by
      intro u v hv hu
      obtain ⟨z,hz,hw'⟩ := hc v hv
      obtain ⟨a,ha⟩ := hstep x i z k P hs hz hi
      exact ⟨a,⟨z,ha,hz⟩,ih j' ho a u z v ha hu hw'⟩
    cases k with
    | some a =>
      have hc' := thas_trace_cons_inv tnil a m₂ t Q hq
      refine thas_trace_trans tnil (tcons a tnil) _ _ _ _
        (mod_state_transform_nil m₂ R₂ y t (fun w => w ~{state_transform_trans m₂ R₂,
          tcons a tnil}~>ₜ _) _ hc' ht ?_) (fun _ => id)
      rintro z w ⟨L,hl,hc⟩ hz
      refine TTraceStepSome _ _ _ _ _ _ (StateTransformStep hl hz) ?_
      rintro u ⟨v,hu,hv⟩
      exact mod_state_transform_nil m₂ R₂ u v _ Q (hc v hv) hu finish
    | none => exact mod_state_transform_nil m₂ R₂ y t _ Q hq ht finish

@[rocq_alias dimsum.core.state_transform.state_transform_tstep_s]
instance (priority := 800) state_transform_tstep_s (m : ModTrans EV) (f : S → m.m_state)
    (σ : S) (P) [h : TStepS m (f σ) P] :
    TStepS (state_transform_trans m (fun x y => y = f x)) σ
      (fun G => P (fun k Q => G k (fun G' => Q (fun y => ∀ x, y = f x → G' x)))) where
  tsteps_proof _ hp := by
    obtain ⟨k,Q,hg,hg'⟩ := h.tsteps_proof _ hp
    refine ⟨k,_,hg,?_⟩
    intro R hr
    have ht := steps_spec_has_trace_1 m (f σ) k _ (hg' _ hr)
    apply steps_spec_has_trace_elim
    refine mod_state_transform_nil m (fun x y => y = f x) σ (f σ) _ _ ht rfl ?_
    rintro x _ hx rfl
    cases k with
    | some a =>
      obtain ⟨L,hl,hc⟩ := hx
      refine steps_spec_step_end _ _ _ _ _ (StateTransformStep hl rfl) ?_
      rintro u ⟨v,he,hv⟩
      exact hc v hv u he
    | none => exact steps_spec_end _ _ _ (hx x rfl)

end DimSum
