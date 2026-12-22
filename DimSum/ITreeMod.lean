/-
DimSum, dimsum/itree_mod.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ITree.Upstream
public import DimSum.ITree.Events
public import DimSum.ITree.SmallITree
public import DimSum.ProofTechniques
import DimSum.Axioms
public meta import DimSum.RelationHints

/-! Interaction-tree module semantics, trace transport and step rules. -/

@[expose] public section

namespace DimSum

open ITree
open SmallITree (from_to_itree equiv_from_itree eqit_to_itree supseteq_from_itree euttge_to_itree
  SmallITree_equiv_equiv SmallITree_to_itree_proper)
universe e b u v w r t s
variable {EV : TypeEvent.{e}} {S : TypeBelowState.{b}}

abbrev ITreeState (EV : Type e) (S : Type b) := SmallITree.itree (moduleE EV S) void × S
abbrev ITreePost (EV : Type e) (S : Type b) := Bool → Option EV → (ITreeState EV S → Prop) → Prop

@[rocq_alias dimsum.core.itree_mod.itree_step]
inductive itree_step (EV : Type e) (S : Type b) :
    ITreeState EV S → Option EV → (ITreeState EV S → Prop) → Prop where
  | ITauS (t t' s) (he : t ≈ ↓ᵢ(Tau t')) :
      itree_step EV S (t,s) none (fun σ => σ = (↓ᵢt',s))
  | IAngelicS (T : Type b) (t) (t' : T → itree (moduleE EV S) void) (s)
      (he : t ≈ ↓ᵢ(Vis (inl1 (EAngelic T)) t')) :
      itree_step EV S (t,s) none (fun σ => ∃ x, σ = (↓ᵢ(t' x),s))
  | IDemonicS (T : Type b) (x : T) (t) (t' : T → itree (moduleE EV S) void) (s)
      (he : t ≈ ↓ᵢ(Vis (inl1 (EDemonic T)) t')) :
      itree_step EV S (t,s) none (fun σ => σ = (↓ᵢ(t' x),s))
  | IVisS (t) (t' : PUnit.{b+1} → itree (moduleE EV S) void) (s e)
      (he : t ≈ ↓ᵢ(Vis (inr1 (inl1 (EVisible e))) t')) :
      itree_step EV S (t,s) (some e) (fun σ => σ = (↓ᵢ(t' .unit),s))
  | IGetS (t) (t' : S → itree (moduleE EV S) void) (s)
      (he : t ≈ ↓ᵢ(Vis (inr1 (inr1 EGetState)) t')) :
      itree_step EV S (t,s) none (fun σ => σ = (↓ᵢ(t' s),s))
  | ISetS (t) (t' : PUnit.{b+1} → itree (moduleE EV S) void) (s s')
      (he : t ≈ ↓ᵢ(Vis (inr1 (inr1 (ESetState s'))) t')) :
      itree_step EV S (t,s) none (fun σ => σ = (↓ᵢ(t' .unit),s'))
  | IYieldS (t) (t' : PUnit.{b+1} → itree (moduleE EV S) void) (s)
      (he : t ≈ ↓ᵢ(Vis (inr1 (inr1 EYield)) t')) :
      itree_step EV S (t,s) none (fun σ => σ = (↓ᵢ(t' .unit),s))

attribute [rocq_alias dimsum.core.itree_mod.ITauS] itree_step.ITauS
attribute [rocq_alias dimsum.core.itree_mod.IAngelicS] itree_step.IAngelicS
attribute [rocq_alias dimsum.core.itree_mod.IDemonicS] itree_step.IDemonicS
attribute [rocq_alias dimsum.core.itree_mod.IVisS] itree_step.IVisS
attribute [rocq_alias dimsum.core.itree_mod.IGetS] itree_step.IGetS
attribute [rocq_alias dimsum.core.itree_mod.ISetS] itree_step.ISetS
attribute [rocq_alias dimsum.core.itree_mod.IYieldS] itree_step.IYieldS
export itree_step (ITauS IAngelicS IDemonicS IVisS IGetS ISetS IYieldS)

@[instance_reducible, rocq_alias dimsum.core.itree_mod.itree_trans]
def itree_trans (EV : Type e) (S : Type b) : ModTrans.{max (b+1) e,e} EV :=
  ⟨itree_step EV S⟩

@[rocq_alias dimsum.core.itree_mod.itree_vis_no_all]
instance itree_vis_no_all (EV : Type e) (S : Type b) : VisNoAng (itree_trans EV S) where
  vis_no_all _ _ _ hs := by
    inv_all @m_step
    exact ⟨_,fun _ => Iff.rfl⟩

@[rocq_alias dimsum.core.itree_mod.itree_mod]
abbrev itree_mod (t : itree (moduleE EV S) void) (s : S) : Module EV :=
  ⟨itree_trans EV S,(↓ᵢt,s)⟩

@[rocq_alias dimsum.core.itree_mod.itree_step_mono]
theorem itree_step_mono (σ₁ σ₂ : ITreeState EV S) (κ : Option EV) (P : ITreeState EV S → Prop)
    (hs : itree_step EV S σ₁ κ P) (he : σ₁.1 ≈ σ₂.1) (hs' : σ₁.2 = σ₂.2) :
    itree_step EV S σ₂ κ P := by
  rcases σ₂ with ⟨u,s⟩
  cases hs <;> change _ = s at hs' <;> subst s
  · exact .ITauS u _ _ (SmallITree_equiv_equiv.trans (SmallITree_equiv_equiv.symm he) (by assumption))
  · exact .IAngelicS _ u _ _ (SmallITree_equiv_equiv.trans (SmallITree_equiv_equiv.symm he) (by assumption))
  · exact .IDemonicS _ _ u _ _ (SmallITree_equiv_equiv.trans (SmallITree_equiv_equiv.symm he) (by assumption))
  · exact .IVisS u _ _ _ (SmallITree_equiv_equiv.trans (SmallITree_equiv_equiv.symm he) (by assumption))
  · exact .IGetS u _ _ (SmallITree_equiv_equiv.trans (SmallITree_equiv_equiv.symm he) (by assumption))
  · exact .ISetS u _ _ _ (SmallITree_equiv_equiv.trans (SmallITree_equiv_equiv.symm he) (by assumption))
  · exact .IYieldS u _ _ (SmallITree_equiv_equiv.trans (SmallITree_equiv_equiv.symm he) (by assumption))

@[rocq_alias dimsum.core.itree_mod.steps_impl_itree_equiv_rel]
def steps_impl_itree_equiv_rel (P Q : ITreePost EV S) : Prop :=
  ∀ (b b' : Bool) κ (P₁ P₂ : ITreeState EV S → Prop),
    (∀ t s, P₁ (t,s) → ∃ t', t' ⊒ t ∧ P₂ (t',s)) → (b → b') → P b κ P₁ → Q b' κ P₂

section Transport

local notation "Tree" => itree (moduleE EV S) void
local notation "Small" => SmallITree.itree (moduleE EV S) void
local notation "M" => itree_trans EV S

private theorem step_observation {a : Small} {t : Tree} (h : a ≈ ↓ᵢt) :
    moduleE_eq_itree_view (observe (↑ᵢa)) (observe t) :=
  moduleE_eq_itree_inv _ _ (ITree.eqit.trans (SmallITree_to_itree_proper h) (from_to_itree (i := t)))

private theorem equiv_of_observe {a : Small} {p : itree' (moduleE EV S) void}
    (h : observe (↑ᵢa) = p) : a ≈ ↓ᵢ(go p) := by
  rw [← h,go_observe,← eqit_to_itree]
  exact ITree.eqit.symm from_to_itree

private theorem stutter_ind (a b : Small) (Φ : Small → Prop)
    (matched : ∀ t : Small, eqitF Eq false false id (euttge Eq) (observe (↑ᵢt)) (observe (↑ᵢb)) → Φ t)
    (silent : ∀ (t : Small) (u : Tree), t ≈ ↓ᵢ(Tau u) → Φ (↓ᵢu) → Φ t)
    (h : a ⊒ b) : Φ a := by
  have ht := eqit.unfold.mp (euttge_to_itree.mpr h)
  clear h
  generalize hx : observe (↑ᵢa) = p at ht
  generalize hy : observe (↑ᵢb) = q at ht
  induction ht generalizing a with
  | EqRet h => apply matched; rw [hx,hy]; exact .EqRet h
  | EqTau h => apply matched; rw [hx,hy]; exact .EqTau h
  | EqVis h => apply matched; rw [hx,hy]; exact .EqVis h
  | EqTauL _ _ ih =>
    refine silent a _ (equiv_of_observe hx) ?_
    apply ih
    all_goals first | assumption | rw [eq_itree_eq from_to_itree]
  | EqTauR hb => cases hb

private theorem match_flip {p q : itree' (moduleE EV S) void}
    (h : eqitF Eq false false id (euttge Eq) p q) :
    eqitF Eq false false id (fun t u => u ≳ t) q p := by
  cases h with
  | EqRet h => exact .EqRet h.symm
  | EqTau h => exact .EqTau h
  | EqVis h => exact .EqVis h
  | EqTauL hb | EqTauR hb => cases hb

private theorem matched_step {a b : Small} {s : S} {κ : Option EV} {P : ITreeState EV S → Prop}
    {R : Tree → Tree → Prop} {r : Small → Small → Prop}
    (lift : ∀ x y, R x y → r (↓ᵢx) (↓ᵢy))
    (h : eqitF Eq false false id R (observe (↑ᵢa)) (observe (↑ᵢb)))
    (hs : itree_step EV S (a,s) κ P) :
    ∃ Q, itree_step EV S (b,s) κ Q ∧ ∀ t s, Q (t,s) → ∃ t', r t' t ∧ P (t',s) := by
  generalize ha : observe (↑ᵢa) = p at h
  generalize hb : observe (↑ᵢb) = q at h
  cases h with
  | @EqRet x => cases x
  | EqTauL h | EqTauR h => cases h
  | EqTau hr =>
    cases hs <;> rename_i he <;> have hv := step_observation he <;>
      simp only [ha,observe_tau,observe_vis,moduleE_eq_itree_view] at hv
    refine ⟨_,ITauS b _ s (equiv_of_observe hb),?_⟩
    rintro _ _ ⟨⟩
    refine ⟨_,lift _ _ hr,?_⟩
    rw [eq_itree_eq hv]
  | @EqVis X e k l hr =>
    cases hs <;> rename_i he <;> have hv := step_observation he <;> rw [ha] at hv
    all_goals
      rcases e with (⟨X⟩ | ⟨X⟩) | (⟨⟨ev⟩⟩ | (_ | ⟨st⟩ | _)) <;>
        simp only [observe_tau,observe_vis,moduleE_eq_itree_view] at hv
    · obtain ⟨rfl,hk⟩ := hv
      refine ⟨_,IAngelicS _ b l s (equiv_of_observe hb),?_⟩
      rintro _ _ ⟨x,hx⟩
      cases hx
      refine ⟨_,lift _ _ (hr x),x,?_⟩
      rw [eq_itree_eq (hk x)]
    · obtain ⟨rfl,hk⟩ := hv
      rename_i x _
      refine ⟨_,IDemonicS _ x b l s (equiv_of_observe hb),?_⟩
      rintro _ _ ⟨⟩
      refine ⟨_,lift _ _ (hr x),?_⟩
      rw [eq_itree_eq (hk x)]
    · obtain ⟨rfl,hk⟩ := hv
      refine ⟨_,IVisS b l s _ (equiv_of_observe hb),?_⟩
      rintro _ _ ⟨⟩
      refine ⟨_,lift _ _ (hr _),?_⟩
      rw [eq_itree_eq hk]
    · refine ⟨_,IGetS b l s (equiv_of_observe hb),?_⟩
      rintro _ _ ⟨⟩
      refine ⟨_,lift _ _ (hr s),?_⟩
      rw [eq_itree_eq (hv s)]
    · obtain ⟨rfl,hk⟩ := hv
      refine ⟨_,ISetS b l s _ (equiv_of_observe hb),?_⟩
      rintro _ _ ⟨⟩
      refine ⟨_,lift _ _ (hr _),?_⟩
      rw [eq_itree_eq hk]
    · refine ⟨_,IYieldS b l s (equiv_of_observe hb),?_⟩
      rintro _ _ ⟨⟩
      refine ⟨_,lift _ _ (hr _),?_⟩
      rw [eq_itree_eq hv]

theorem itree_step_inv_Tau {t : Small} {s : S} {u : Tree} {κ : Option EV}
    {P : ITreeState EV S → Prop} (ht : t ≈ ↓ᵢ(Tau u)) (hs : itree_step EV S (t,s) κ P) :
    κ = none ∧ P (↓ᵢu,s) := by
  cases hs <;> rename_i he <;>
    have hv := moduleE_eq_itree_inv _ _ (equiv_from_itree.mp
      (SmallITree_equiv_equiv.trans (SmallITree_equiv_equiv.symm ht) he)) <;>
    simp only [moduleE_eq_itree_,observe_tau,observe_vis,moduleE_eq_itree_view] at hv
  rw [eq_itree_eq hv]
  exact ⟨rfl,rfl⟩

attribute [local instance] wf_pred_mono

@[rocq_alias dimsum.core.itree_mod.steps_impl_itree_equiv_mono]
theorem steps_impl_itree_equiv_mono (t' : Small) (σ : ITreeState EV S)
    (P Q : ITreePost EV S) (hp : steps_impl_itree_equiv_rel P Q)
    (ht : σ -{M}-> P) (he : t' ⊒ σ.1) : (t',σ.2) -{M}-> Q := by
  refine prop_least_fixpoint_pair_ind_wf (steps_impl_rec M)
    (fun σ P => ∀ (t' : Small) (Q : ITreePost EV S), t' ⊒ σ.1 →
      steps_impl_itree_equiv_rel P Q → (t',σ.2) -{M}-> Q) ?_ σ P ht t' Q he hp
  rintro ⟨t,s⟩ P (hend|hs) t' Q he hp
  · apply steps_impl_end
    refine hp _ _ _ _ _ ?_ id hend
    rintro u a h
    cases h
    exact ⟨_,he,rfl⟩
  refine stutter_ind t' t (fun a => ∀ Q, steps_impl_itree_equiv_rel P Q → (a,s) -{M}-> Q)
    ?_ ?_ he Q hp
  · intro a ha Q hp
    apply steps_impl_step
    intro κ A hA
    obtain ⟨B,hB,hab⟩ := matched_step (r := (⊒))
      (fun _ _ => supseteq_from_itree.mpr) ha hA
    rcases hs κ B hB with h|⟨⟨b,u⟩,hb,hκ,hfix⟩
    · exact .inl (hp _ _ _ _ _ hab id h)
    obtain ⟨a',ha',ha⟩ := hab b u hb
    refine .inr ⟨(a',u),ha,hκ,?_⟩
    have ih := (prop_least_fixpoint_unfold_1 _ _ hfix).1
    exact ih _ _ ha' fun _ _ k C D hcd _ => hp true true k C D hcd id
  intro a u ha ih Q hp
  apply steps_impl_step_next
  intro κ A hA
  obtain ⟨hκ,hu⟩ := itree_step_inv_Tau ha hA
  refine ⟨_,hu,hκ,ih _ ?_⟩
  exact fun b _ k C D hcd _ => hp b true k C D hcd (fun _ => rfl)

variable (EV S) in
@[rocq_alias dimsum.core.itree_mod.steps_impl_itree_proper]
theorem steps_impl_itree_proper {σ τ : ITreeState EV S} (he : τ.1 ⊒ σ.1 ∧ σ.2 = τ.2)
    {P Q : ITreePost EV S} (hp : steps_impl_itree_equiv_rel P Q) (ht : σ -{M}-> P) :
    τ -{M}-> Q := by
  have h := steps_impl_itree_equiv_mono _ _ _ _ hp ht he.1
  rwa [he.2] at h

variable (EV S) in
@[rocq_alias dimsum.core.itree_mod.steps_impl_itree_proper_flip]
theorem steps_impl_itree_proper_flip {σ τ : ITreeState EV S} (he : σ.1 ⊒ τ.1 ∧ σ.2 = τ.2)
    {P Q : ITreePost EV S} (hp : steps_impl_itree_equiv_rel Q P) (ht : τ -{M}-> Q) :
    σ -{M}-> P := by
  have h := steps_impl_itree_equiv_mono _ _ _ _ hp ht he.1
  rwa [← he.2] at h

@[rocq_alias dimsum.core.itree_mod.steps_spec_itree_equiv_mono]
theorem steps_spec_itree_equiv_mono (t' : Small) (σ : ITreeState EV S) (κ : Option EV)
    (P Q : ITreeState EV S → Prop) (hp : ∀ x y, y.1 ⊒ x.1 ∧ x.2 = y.2 → P x → Q y)
    (ht : σ -{M,κ}->ₛ P) (he : t' ⊒ σ.1) : (t',σ.2) -{M,κ}->ₛ Q := by
  refine prop_least_fixpoint_ind_wf (steps_spec_rec M κ P)
    (fun σ => ∀ t' : Small, t' ⊒ σ.1 → (t',σ.2) -{M,κ}->ₛ Q) ?_ σ ht t' he
  rintro ⟨t,s⟩ (⟨hk,hend⟩|⟨k,A,hA,hk,hs⟩) t' he
  · subst κ
    exact steps_spec_end _ _ _ (hp _ _ ⟨he,rfl⟩ hend)
  refine stutter_ind t' t (fun a => (a,s) -{M,κ}->ₛ Q) ?_ ?_ he
  · intro a ha
    obtain ⟨B,hB,hab⟩ := matched_step (r := fun x y => y ⊒ x)
      (fun _ _ => supseteq_from_itree.mpr) (match_flip ha) hA
    cases k with
    | some e =>
      change κ = some e at hk
      subst κ
      refine steps_spec_step_end _ _ _ _ _ hB ?_
      rintro ⟨b,u⟩ hb
      obtain ⟨a',ha',ha⟩ := hab b u hb
      rcases hs _ ha with ⟨_,h⟩|⟨h,_⟩
      · exact hp (a',u) (b,u) ⟨ha',rfl⟩ h
      cases h
    | none =>
      refine steps_spec_step _ _ _ _ _ hB ?_
      rintro ⟨b,u⟩ hb
      obtain ⟨a',ha',ha⟩ := hab b u hb
      rcases hs _ ha with ⟨rfl,h⟩|⟨_,hfix⟩
      · exact steps_spec_end _ _ _ (hp (a',u) (b,u) ⟨ha',rfl⟩ h)
      have ih := (prop_least_fixpoint_unfold_1 _ _ hfix).1
      exact ih _ ha'
  intro a u ha ih
  refine steps_spec_step _ _ _ _ _ (ITauS a u _ ha) ?_
  rintro _ rfl
  exact ih

variable (EV S) in
@[rocq_alias dimsum.core.itree_mod.steps_spec_itree_proper]
theorem steps_spec_itree_proper {σ τ : ITreeState EV S} (he : τ.1 ⊒ σ.1 ∧ σ.2 = τ.2)
    {κ κ' : Option EV} (hk : κ = κ') {P Q : ITreeState EV S → Prop}
    (hp : ∀ x y, y.1 ⊒ x.1 ∧ x.2 = y.2 → P x → Q y) (ht : σ -{M,κ}->ₛ P) :
    τ -{M,κ'}->ₛ Q := by
  have h := steps_spec_itree_equiv_mono _ _ _ _ _ hp ht he.1
  rwa [he.2,hk] at h

variable (EV S) in
@[rocq_alias dimsum.core.itree_mod.steps_spec_itree_proper_flip]
theorem steps_spec_itree_proper_flip {σ τ : ITreeState EV S} (he : σ.1 ⊒ τ.1 ∧ σ.2 = τ.2)
    {κ κ' : Option EV} (hk : κ = κ') {P Q : ITreeState EV S → Prop}
    (hp : ∀ x y, x.1 ⊒ y.1 ∧ x.2 = y.2 → Q y → P x) (ht : τ -{M,κ'}->ₛ Q) :
    σ -{M,κ}->ₛ P := by
  have h := steps_spec_itree_equiv_mono _ _ _ _ _ (fun x y h => hp y x ⟨h.1,h.2.symm⟩) ht he.1
  rwa [← he.2,← hk] at h

@[rocq_alias dimsum.core.itree_mod.itree_mod_rel]
def itree_mod_rel {E : Type u → Type v} {R : Type r} {S : Type s} [ShrinkEvents.{u,v,b,w} E]
    (P : SmallITree.itree E R × S → Prop) (t : SmallITree.itree E R × S) : Prop :=
  ∀ t', t' ⊒ t.1 → P (t',t.2)

section ModRel
variable (E : Type u → Type v) [ShrinkEvents.{u,v,b,w} E] (R : Type r) (A : Type s)

@[rocq_alias dimsum.core.itree_mod.itree_mod_rel_proper]
theorem itree_mod_rel_proper (P : SmallITree.itree E R × A → Prop) :
    ∀ x y, y.1 ⊒ x.1 ∧ x.2 = y.2 → itree_mod_rel P x → itree_mod_rel P y := by
  intro x y he hp t ht
  rw [← he.2]
  exact hp _ (Trans.trans ht he.1)

@[rocq_alias dimsum.core.itree_mod.itree_mod_rel_proper_flip]
theorem itree_mod_rel_proper_flip (P : SmallITree.itree E R × A → Prop) :
    ∀ x y, x.1 ⊒ y.1 ∧ x.2 = y.2 → itree_mod_rel P y → itree_mod_rel P x :=
  fun x y he => itree_mod_rel_proper E R A P y x ⟨he.1,he.2.symm⟩

end ModRel

variable (EV S) in
@[rocq_alias dimsum.core.itree_mod.itree_mod_rel_elim]
theorem itree_mod_rel_elim (σ : ITreeState EV S) (κs : Trace EV) (P : ITreeState EV S → Prop)
    (ht : σ ~{M,κs}~>ₜ itree_mod_rel P) : σ ~{M,κs}~>ₜ P :=
  thas_trace_mono _ _ _ _ _ ht (subtrace.refl _) fun _ h => h _ (Std.Refl.refl _)

variable (EV S) in
@[rocq_alias dimsum.core.itree_mod.itree_mod_rel_spec_elim]
theorem itree_mod_rel_spec_elim (σ : ITreeState EV S) (κ : Option EV) (P : ITreeState EV S → Prop)
    (ht : σ -{M,κ}->ₛ itree_mod_rel P) : σ -{M,κ}->ₛ P :=
  steps_spec_mono _ _ _ _ _ ht fun _ h => h _ (Std.Refl.refl _)

@[rocq_alias dimsum.core.itree_mod.itree_mod_impl_rel]
def itree_mod_impl_rel (P : ITreePost EV S) : ITreePost EV S :=
  fun b κ A => ∀ (b' : Bool) (B : ITreeState EV S → Prop),
    (∀ t s, A (t,s) → ∃ t', t' ⊒ t ∧ B (t',s)) → (b → b') → P b' κ B

variable (EV S) in
@[rocq_alias dimsum.core.itree_mod.itree_mod_impl_rel_proper]
theorem itree_mod_impl_rel_proper (P : ITreePost EV S) :
    steps_impl_itree_equiv_rel (itree_mod_impl_rel P) (itree_mod_impl_rel P) := by
  intro a b κ A B hab h hP c C hbc h'
  refine hP c C ?_ (fun ha => h' (h ha))
  intro t s ht
  obtain ⟨u,hu,hb⟩ := hab t s ht
  obtain ⟨v,hv,hc⟩ := hbc u s hb
  exact ⟨v,Trans.trans hv hu,hc⟩

variable (EV S) in
@[rocq_alias dimsum.core.itree_mod.itree_mod_impl_rel_elim]
theorem itree_mod_impl_rel_elim (σ : ITreeState EV S) (P : ITreePost EV S)
    (ht : σ -{M}-> itree_mod_impl_rel P) : σ -{M}-> P :=
  steps_impl_mono _ _ _ _ ht fun _ _ _ h =>
    h _ _ (fun _ _ h' => ⟨_,Std.Refl.refl _,h'⟩) id

end Transport

section StepClasses

variable {E : Type u → Type v} {R : Type r}

@[rocq_alias dimsum.core.itree_mod.ITreeModEq]
class ITreeModEq [ShrinkEvents.{u,v,b,w} E] (t : SmallITree.itree E R)
    (t' : semiOutParam (itree E R)) : Prop where
  itree_mod_eq_proof : t ⊒ ↓ᵢt'

attribute [rocq_alias dimsum.core.itree_mod.Build_ITreeModEq] ITreeModEq.mk
attribute [rocq_alias dimsum.core.itree_mod.itree_mod_eq_proof] ITreeModEq.itree_mod_eq_proof
export ITreeModEq (itree_mod_eq_proof)

@[rocq_alias dimsum.core.itree_mod.ITreeModEq_refl]
instance (priority := 50) ITreeModEq_refl [ShrinkEvents.{u,v,b,w} E] (t : itree E R) :
    ITreeModEq (↓ᵢt) t := ⟨Std.Refl.refl _⟩

theorem chainSmallTree [ShrinkEvents.{u,v,b,w} E] {x y z : SmallITree.itree E R}
    (h : x ⊒ y) (k : y ⊒ z) : x ⊒ z := Trans.trans h k

meta def smallTreeHints : RelationHints.Rules :=
  ⟨``sqsupseteq, ``SmallITree.SmallITree_supseteq, ``chainSmallTree,
   ``ITreeModEq.mk, some ``SmallITree.from_itree⟩

open Lean Elab Tactic in
scoped elab "clear_itree" : tactic => focus do
  if (← getMainTarget).headBeta.isAppOf ``itree_mod_rel then
    evalTactic (← `(tactic| intro t ht))
  liftMetaTactic fun g => do
    return [← RelationHints.refresh g smallTreeHints true]

@[rocq_alias dimsum.core.itree_mod.ITreeTStep]
class ITreeTStep (cont : Bool) (t : itree E R) (t' : semiOutParam (itree E R)) : Prop where
  itree_tstep_proof : t ≳ t'

attribute [rocq_alias dimsum.core.itree_mod.Build_ITreeTStep] ITreeTStep.mk
attribute [rocq_alias dimsum.core.itree_mod.itree_tstep_proof] ITreeTStep.itree_tstep_proof
export ITreeTStep (itree_tstep_proof)

@[rocq_alias dimsum.core.itree_mod.ITreeTStepEq]
class ITreeTStepEq (cont : Bool) (t : itree E R) (t' : semiOutParam (itree E R)) : Prop where
  itree_tstep_eq_proof : t ≅ t'

attribute [rocq_alias dimsum.core.itree_mod.Build_ITreeTStepEq] ITreeTStepEq.mk
attribute [rocq_alias dimsum.core.itree_mod.itree_tstep_eq_proof] ITreeTStepEq.itree_tstep_eq_proof
export ITreeTStepEq (itree_tstep_eq_proof)

local notation "Tree" => itree (moduleE EV S) void
local notation "Small" => SmallITree.itree (moduleE EV S) void
local notation "M" => itree_trans EV S

@[rocq_alias dimsum.core.itree_mod.ITreeTStepS]
class ITreeTStepS (t : Tree) (s : S) (κ : semiOutParam (Option EV))
    (P : semiOutParam ((Tree → S → Prop) → Prop)) : Prop where
  itree_tsteps_proof (G : ITreeState EV S → Prop) :
    P (fun t' s' => itree_mod_rel G (↓ᵢt',s')) → (↓ᵢt,s) -{M,κ}->ₛ itree_mod_rel G

attribute [rocq_alias dimsum.core.itree_mod.Build_ITreeTStepS] ITreeTStepS.mk
attribute [rocq_alias dimsum.core.itree_mod.itree_tsteps_proof] ITreeTStepS.itree_tsteps_proof
export ITreeTStepS (itree_tsteps_proof)

variable (EV S) in
@[rocq_alias dimsum.core.itree_mod.itree_step_s_itree_step_cont]
instance (priority := 200) itree_step_s_itree_step_cont (t t' : Tree) (s : S) (κ : Option EV)
    (P) [ht : ITreeTStep true t t'] [hs : ITreeTStepS t' s κ P] : ITreeTStepS t s κ P where
  itree_tsteps_proof G h :=
    steps_spec_itree_proper_flip EV S (σ := (↓ᵢt,s)) (τ := (↓ᵢt',s))
      ⟨supseteq_from_itree.mpr ht.itree_tstep_proof,rfl⟩ rfl (itree_mod_rel_proper_flip _ void S G)
      (hs.itree_tsteps_proof G h)

variable (EV S) in
@[rocq_alias dimsum.core.itree_mod.itree_step_s_itree_step_no_cont]
instance (priority := 100) itree_step_s_itree_step_no_cont (t t' : Tree)
    (s : S) [ht : ITreeTStep false t t'] : ITreeTStepS t s none (fun G => G t' s) where
  itree_tsteps_proof G h :=
    steps_spec_itree_proper_flip EV S (σ := (↓ᵢt,s)) (τ := (↓ᵢt',s))
      ⟨supseteq_from_itree.mpr ht.itree_tstep_proof,rfl⟩ rfl (itree_mod_rel_proper_flip _ void S G)
      (steps_spec_end _ _ _ h)

@[rocq_alias dimsum.core.itree_mod.itree_tstep_s]
instance (priority := 980) itree_tstep_s (s : S) (t : Small) (t' : Tree) (κ : Option EV)
    [ht : ITreeModEq t t'] {P} [hs : ITreeTStepS t' s κ P] :
    TStepS M (t,s) (fun G => G κ (fun G' => P (fun u s' => itree_mod_rel G' (↓ᵢu,s')))) where
  tsteps_proof G h := by
    refine ⟨_,_,h,?_⟩
    intro G' hp
    apply itree_mod_rel_spec_elim
    exact steps_spec_itree_proper_flip EV S (σ := (t,s)) (τ := (↓ᵢt',s))
      ⟨ht.itree_mod_eq_proof,rfl⟩ rfl (itree_mod_rel_proper_flip _ void S G') (hs.itree_tsteps_proof G' hp)

@[rocq_alias dimsum.core.itree_mod.ITreeTStepI]
class ITreeTStepI (t : Tree) (s : S)
    (P : semiOutParam ((Bool → Option EV → ((Tree → S → Prop) → Prop) → Prop) → Prop)) : Prop where
  itree_tstepi_proof (G : Bool → Option EV → ((Tree → S → Prop) → Prop) → Prop) :
    P G → (↓ᵢt,s) -{M}-> (fun b κ Q => ∃ (b' : Bool), ∃ P',
      G b' κ P' ∧ (b' → b) ∧ ∀ G', P' G' → ∃ t t' s, Q (t,s) ∧ t ⊒ ↓ᵢt' ∧ G' t' s)

attribute [rocq_alias dimsum.core.itree_mod.Build_ITreeTStepI] ITreeTStepI.mk
attribute [rocq_alias dimsum.core.itree_mod.itree_tstepi_proof] ITreeTStepI.itree_tstepi_proof
export ITreeTStepI (itree_tstepi_proof)

variable (EV S) in
@[rocq_alias dimsum.core.itree_mod.itree_step_i_itree_step_cont]
instance (priority := 200) itree_step_i_itree_step_cont (t t' : Tree) (s : S)
    (P) [ht : ITreeTStep true t t'] [hi : ITreeTStepI t' s P] : ITreeTStepI t s P where
  itree_tstepi_proof G h := by
    apply itree_mod_impl_rel_elim
    apply steps_impl_itree_proper_flip EV S (σ := (↓ᵢt,s)) (τ := (↓ᵢt',s))
      ⟨supseteq_from_itree.mpr ht.itree_tstep_proof,rfl⟩ (itree_mod_impl_rel_proper EV S _)
    refine steps_impl_mono _ _ _ _ (hi.itree_tstepi_proof G h) ?_
    rintro b κ Q ⟨b',V,hg,hb,hv⟩ b'' Q' hq hb'
    refine ⟨b',V,hg,fun h => hb' (hb h),?_⟩
    intro G' h'
    obtain ⟨u,v,a,hu,he,hv'⟩ := hv G' h'
    obtain ⟨w,hw,hq'⟩ := hq u a hu
    exact ⟨w,v,a,hq',Trans.trans hw he,hv'⟩

variable (EV S) in
@[rocq_alias dimsum.core.itree_mod.itree_step_i_itree_step_no_cont]
instance (priority := 100) itree_step_i_itree_step_no_cont (t t' : Tree) (s : S)
    [ht : ITreeTStep false t t'] :
    ITreeTStepI t s (fun G => G false none (fun G' => G' t' s)) where
  itree_tstepi_proof G h := by
    apply steps_impl_end
    exact ⟨_,_,h,id,fun _ hg => ⟨_,_,s,rfl,supseteq_from_itree.mpr ht.itree_tstep_proof,hg⟩⟩

@[rocq_alias dimsum.core.itree_mod.itree_tstep_i]
instance (priority := 980) itree_tstep_i (s : S) (t : Small) (t' : Tree)
    [ht : ITreeModEq t t'] {P} [hi : ITreeTStepI t' s P] :
    TStepI M (t,s) (fun G =>
      P (fun b κ V => G b κ (fun G' => V (fun u s' => itree_mod_rel G' (↓ᵢu,s'))))) where
  tstepi_proof G h := by
    apply itree_mod_impl_rel_elim
    apply steps_impl_itree_proper_flip EV S (σ := (t,s)) (τ := (↓ᵢt',s))
      ⟨ht.itree_mod_eq_proof,rfl⟩ (itree_mod_impl_rel_proper EV S _)
    refine steps_impl_mono _ _ _ _ (hi.itree_tstepi_proof _ h) ?_
    rintro b κ Q ⟨b',V,hg,hb,hv⟩ b'' Q' hq hb'
    refine ⟨b',_,hg,fun h => hb' (hb h),?_⟩
    intro G' h'
    obtain ⟨u,v,a,hu,he,hv'⟩ := hv _ h'
    obtain ⟨w,hw,hq'⟩ := hq u a hu
    exact ⟨(w,a),hq',hv' w (Trans.trans hw he)⟩

section Inference

instance [ShrinkEvents.{u,v,b,w} E] {t : SmallITree.itree E R} {t'} [h : ITreeModEq t t'] :
    RuleResult (ITreeModEq t) t' := ⟨h⟩

@[default_instance] theorem ITreeModEq.select [ShrinkEvents.{u,v,b,w} E] {t : SmallITree.itree E R} {t'}
    [h : RuleResult (ITreeModEq t) t'] : ITreeModEq t t' := h.selected

instance {cont : Bool} {t : itree E R} {t'} [h : ITreeTStep cont t t'] :
    RuleResult (ITreeTStep cont t) t' := ⟨h⟩

@[default_instance] theorem ITreeTStep.select {cont : Bool} {t : itree E R} {t'}
    [h : RuleResult (ITreeTStep cont t) t'] : ITreeTStep cont t t' := h.selected

instance {cont : Bool} {t : itree E R} {t'} [h : ITreeTStepEq cont t t'] :
    RuleResult (ITreeTStepEq cont t) t' := ⟨h⟩

@[default_instance] theorem ITreeTStepEq.select {cont : Bool} {t : itree E R} {t'}
    [h : RuleResult (ITreeTStepEq cont t) t'] : ITreeTStepEq cont t t' := h.selected

instance {t : Tree} {s : S} {P} [h : ITreeTStepI t s P] :
    RuleResult (ITreeTStepI t s) P := ⟨h⟩

@[default_instance] theorem ITreeTStepI.select {t : Tree} {s : S} {P}
    [h : RuleResult (ITreeTStepI t s) P] : ITreeTStepI t s P := h.selected

variable {t : itree (moduleE EV S) void} {s : S} {κ : Option EV}
  {P : (itree (moduleE EV S) void → S → Prop) → Prop}

instance {K : Type _} {key : Option EV → ((Tree → S → Prop) → Prop) → K}
    [h : ITreeTStepS t s κ P] : RuleResults (ITreeTStepS t s) key (key κ P) κ P := ⟨h⟩

@[default_instance] theorem ITreeTStepS.byEvent
    [h : RuleResults (ITreeTStepS t s) (fun k _ => k) κ κ P] : ITreeTStepS t s κ P := h.selected

@[default_instance] theorem ITreeTStepS.byPost
    [h : RuleResults (ITreeTStepS t s) (fun _ p => p) P κ P] : ITreeTStepS t s κ P := h.selected

@[default_instance low] theorem ITreeTStepS.select
    [h : RuleResults (ITreeTStepS t s) (fun _ _ => ()) () κ P] : ITreeTStepS t s κ P := h.selected

end Inference

@[rocq_alias dimsum.core.itree_mod.itree_tstep_bind]
instance (priority := 650) itree_tstep_bind (A : Type s) (B : Type t) (R : Type r)
    (h : B → itree E R)
    (k : A → itree E B) (t : itree E A) (cont : Bool) :
    ITreeTStep cont (ITree.bind (ITree.bind t k) h) (ITree.bind t (fun r => ITree.bind (k r) h)) :=
  ⟨by rw [ITree.bind_bind]; exact eqit_refl _⟩

@[rocq_alias dimsum.core.itree_mod.itree_tstep_bind_rec]
instance (priority := 800) itree_tstep_bind_rec (A : Type s) (R : Type r)
    (h : A → itree E R)
    (t t' : itree E A) (cont : Bool) [ht : ITreeTStep cont t t'] :
    ITreeTStep cont (ITree.bind t h) (ITree.bind t' h) :=
  ⟨eqit_bind ht.itree_tstep_proof (fun _ => eqit_refl _)⟩

@[rocq_alias dimsum.core.itree_mod.itree_tstep_bind_tau]
instance itree_tstep_bind_tau (A : Type s) (h : A → itree E R) (x : itree E A) (cont : Bool) :
    ITreeTStep cont (ITree.bind (Tau x) h) (Tau (ITree.bind x h)) :=
  ⟨by rw [ITree.bind_tau]; exact eqit_refl _⟩

@[rocq_alias dimsum.core.itree_mod.itree_tstep_ret]
instance itree_tstep_ret (A : Type s) (h : A → itree E R) (x : A) (cont : Bool) :
    ITreeTStep cont (ITree.bind (Ret x) h) (h x) :=
  ⟨by rw [ITree.bind_ret_l]; exact eqit_refl _⟩

section RecSteps

variable {X : Type s} {A : Type w} {B : Type u} (f : A → itree (callE A B +' E) B)

@[rocq_alias dimsum.core.itree_mod.itree_tstep_interp_ret]
instance itree_tstep_interp_ret (x : R) (cont : Bool) :
    ITreeTStep cont (interp (recursive' f) (Ret x)) (Ret x) :=
  ⟨by rw [interp_ret]; exact eqit_refl _⟩

@[rocq_alias dimsum.core.itree_mod.itree_tstep_interp_bind]
instance itree_tstep_interp_bind (g₁ : itree (callE A B +' E) X)
    (g₂ : X → itree (callE A B +' E) R) (cont : Bool) :
    ITreeTStep cont (interp (recursive' f) (ITree.bind g₁ g₂))
      (ITree.bind (interp (recursive' f) g₁) (fun x => interp (recursive' f) (g₂ x))) :=
  ⟨by rw [interp_bind]; exact eqit_refl _⟩

@[rocq_alias dimsum.core.itree_mod.itree_tstep_interp_iter]
instance itree_tstep_interp_iter (g : X → itree (callE A B +' E) (X ⊕ R)) (s : X) :
    ITreeTStep false (interp (recursive' f) (ITree.iter g s))
      (ITree.bind (interp (recursive' f) (g s)) (fun lr => match lr with
        | .inl l => Tau (interp (recursive' f) (ITree.iter g l))
        | .inr r => Ret r)) where
  itree_tstep_proof := by
    rw [ITree.unfold_iter,interp_bind]
    apply eqit_bind (eqit_refl _)
    rintro (l|r)
    · simp only [ITree.onLeft,interp_tau]
      exact eqit_refl _
    · simp only [ITree.onLeft,interp_ret]
      exact eqit_refl _

@[rocq_alias dimsum.core.itree_mod.itree_tstep_interp_rec_call]
instance itree_tstep_interp_rec_call (x : A) :
    ITreeTStep false (interp (recursive' f) (call x)) (Tau (rec' f x)) where
  itree_tstep_proof := by
    rw [eq_itree_eq (interp_recursive'_call_eq f x)]
    apply eqit_tau
    conv => rhs; rw [← ITree.bind_ret_r (rec' f x)]
    exact eqit_bind (eqit_refl _) (fun _ => tau_euttge _)

@[rocq_alias dimsum.core.itree_mod.itree_tstep_interp_rec_inr]
instance itree_tstep_interp_rec_inr (g : itree (callE A B +' E) R) (g' : itree E R)
    (cont : Bool) [ht : ITreeToTranslate g (⟨fun _ e => inr1 e⟩ : E -< (callE A B +' E)) g'] :
    ITreeTStep cont (interp (recursive' f) g) g' where
  itree_tstep_proof := by
    rw [eq_itree_eq ht.itree_to_translate,eq_itree_eq (interp_translate _ _ _)]
    exact interp_trigger_h_ge _

@[rocq_alias dimsum.core.itree_mod.itree_tstep_rec]
instance itree_tstep_rec (x : A) :
    ITreeTStep false (rec' f x) (interp (recursive' f) (f x)) :=
  ⟨by rw [eq_itree_eq (rec'_as_interp_eq _ _)]; exact eqit_refl _⟩

end RecSteps

@[rocq_alias dimsum.core.itree_mod.itree_tstep_forever]
instance itree_tstep_forever (E : Type u → Type v) (R : Type r) (R' : Type s) (t : itree E R) :
    ITreeTStep false (ITree.forever (S := R') t)
      (ITree.bind t (fun _ => Tau (ITree.forever t))) :=
  ⟨by
    conv => lhs; rw [ITree.unfold_forever]
    exact eqit_refl _⟩

@[rocq_alias dimsum.core.itree_mod.itree_tstep_eq_bind]
instance (priority := 650) itree_tstep_eq_bind (A : Type s) (B : Type t) (R : Type r)
    (h : B → itree E R)
    (k : A → itree E B) (t : itree E A) (cont : Bool) :
    ITreeTStepEq cont (ITree.bind (ITree.bind t k) h) (ITree.bind t (fun r => ITree.bind (k r) h)) :=
  ⟨by rw [ITree.bind_bind]; exact eqit_refl _⟩

@[rocq_alias dimsum.core.itree_mod.itree_tstep_eq_bind_rec]
instance (priority := 800) itree_tstep_eq_bind_rec (A : Type s) (R : Type r)
    (h : A → itree E R)
    (t t' : itree E A) (cont : Bool) [ht : ITreeTStepEq cont t t'] :
    ITreeTStepEq cont (ITree.bind t h) (ITree.bind t' h) :=
  ⟨eqit_bind ht.itree_tstep_eq_proof (fun _ => eqit_refl _)⟩

@[rocq_alias dimsum.core.itree_mod.itree_tstep_eq_bind_tau]
instance itree_tstep_eq_bind_tau (A : Type s) (h : A → itree E R) (x : itree E A) (cont : Bool) :
    ITreeTStepEq cont (ITree.bind (Tau x) h) (Tau (ITree.bind x h)) :=
  ⟨by rw [ITree.bind_tau]; exact eqit_refl _⟩

@[rocq_alias dimsum.core.itree_mod.itree_tstep_eq_ret]
instance itree_tstep_eq_ret (A : Type s) (h : A → itree E R) (x : A) (cont : Bool) :
    ITreeTStepEq cont (ITree.bind (Ret x) h) (h x) :=
  ⟨by rw [ITree.bind_ret_l]; exact eqit_refl _⟩

section Rules
variable (EV S)

@[rocq_alias dimsum.core.itree_mod.itree_step_Tau_s]
instance itree_step_Tau_s (k : Tree) (s : S) :
    ITreeTStepS (Tau k) s none (fun G => G k s) where
  itree_tsteps_proof G h := by
    refine steps_spec_step_end _ _ _ _ _ (ITauS _ k s (Std.Refl.refl _)) ?_
    rintro _ rfl
    exact h

@[rocq_alias dimsum.core.itree_mod.itree_step_Tau_i]
instance itree_step_Tau_i (k : Tree) (s : S) :
    ITreeTStepI (Tau k) s (fun G => G true none (fun G' => G' k s)) where
  itree_tstepi_proof G h := by
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨rfl,hk⟩ := itree_step_inv_Tau (Std.Refl.refl _) hs
    exact ⟨_,_,h,id,fun _ hg => ⟨_,_,_,hk,Std.Refl.refl _,hg⟩⟩

@[rocq_alias dimsum.core.itree_mod.itree_step_Tau_maybe_s]
instance itree_step_Tau_maybe_s (k : Tree) (s : S) (b : Bool) :
    ITreeTStepS (Tau? b k) s none (fun G => G k s) := by
  cases b
  · exact ⟨fun _ h => steps_spec_end _ _ _ h⟩
  exact itree_step_Tau_s EV S _ _

@[rocq_alias dimsum.core.itree_mod.itree_step_Tau_maybe_i]
instance itree_step_Tau_maybe_i (k : Tree) (s : S) (b : Bool) :
    ITreeTStepI (Tau? b k) s (fun G => G false none (fun G' => G' k s)) where
  itree_tstepi_proof G h := by
    cases b
    · apply steps_impl_end
      exact ⟨_,_,h,id,fun _ hg => ⟨_,_,_,rfl,Std.Refl.refl _,hg⟩⟩
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨rfl,hk⟩ := itree_step_inv_Tau (u := k) (Std.Refl.refl _) hs
    exact ⟨_,_,h,fun _ => rfl,fun _ hg => ⟨_,_,_,hk,Std.Refl.refl _,hg⟩⟩

variable {EV S} in
theorem itree_step_inv_visible {k : PUnit.{b+1} → Tree} {s : S} {e : EV} {κ : Option EV}
    {Q : ITreeState EV S → Prop}
    (hs : itree_step EV S (↓ᵢ(ITree.bind (visible e) k),s) κ Q) :
    κ = some e ∧ Q (↓ᵢ(k .unit),s) := by
  unfold visible send at hs
  rw [bind_trigger] at hs
  change itree_step EV S (↓ᵢ(Vis (inr1 (inl1 (EVisible e))) k),s) κ Q at hs
  cases hs <;> rename_i he <;>
    have hv := moduleE_eq_itree_inv _ _ (equiv_from_itree.mp he) <;>
    simp only [moduleE_eq_itree_,observe_tau,observe_vis,moduleE_eq_itree_view] at hv
  rw [hv.1,eq_itree_eq hv.2]
  exact ⟨rfl,rfl⟩

@[rocq_alias dimsum.core.itree_mod.itree_step_Vis_s]
instance itree_step_Vis_s (k : PUnit.{b+1} → Tree) (s : S) (e : EV) :
    ITreeTStepS (ITree.bind (visible e) k) s (some e) (fun G => G (k .unit) s) where
  itree_tsteps_proof G h := by
    unfold visible send
    rw [bind_trigger]
    refine steps_spec_step_end _ _ _ _ _ (IVisS _ k s e (Std.Refl.refl _)) ?_
    rintro _ rfl
    exact h

@[rocq_alias dimsum.core.itree_mod.itree_step_Vis_i]
instance itree_step_Vis_i (k : PUnit.{b+1} → Tree) (s : S) (e : EV) :
    ITreeTStepI (ITree.bind (visible e) k) s (fun G => G true (some e) (fun G' => G' (k .unit) s)) where
  itree_tstepi_proof G h := by
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨rfl,hk⟩ := itree_step_inv_visible hs
    exact ⟨_,_,h,id,fun _ hg => ⟨_,_,_,hk,Std.Refl.refl _,hg⟩⟩

variable {EV S} in
theorem itree_step_inv_angelic {T : Type b} {k : T → Tree} {s : S} {κ : Option EV}
    {Q : ITreeState EV S → Prop} (hs : itree_step EV S (↓ᵢ(ITree.bind (angelic T) k),s) κ Q) :
    κ = none ∧ ∀ x, Q (↓ᵢ(k x),s) := by
  unfold angelic send at hs
  rw [bind_trigger] at hs
  change itree_step EV S (↓ᵢ(Vis (inl1 (EAngelic T)) k),s) κ Q at hs
  cases hs <;> rename_i he <;>
    have hv := moduleE_eq_itree_inv _ _ (equiv_from_itree.mp he) <;>
    simp only [moduleE_eq_itree_,observe_tau,observe_vis,moduleE_eq_itree_view] at hv
  obtain ⟨rfl,hk⟩ := hv
  unfold pweqeq at hk
  refine ⟨rfl,fun x => ⟨x,?_⟩⟩
  rw [eq_itree_eq (hk x)]

@[rocq_alias dimsum.core.itree_mod.itree_step_All_s]
instance itree_step_All_s (T : Type b) (k : T → Tree) (s : S) :
    ITreeTStepS (ITree.bind (angelic T) k) s none (fun G => ∀ x, G (k x) s) where
  itree_tsteps_proof G h := by
    unfold angelic send
    rw [bind_trigger]
    refine steps_spec_step_end _ _ _ _ _ (IAngelicS T _ k s (Std.Refl.refl _)) ?_
    rintro _ ⟨x,rfl⟩
    exact h x

@[rocq_alias dimsum.core.itree_mod.itree_step_All_i]
instance itree_step_All_i (T : Type b) (k : T → Tree) (s : S) :
    ITreeTStepI (ITree.bind (angelic T) k) s
      (fun G => G true none (fun G' => ∃ x, G' (k x) s)) where
  itree_tstepi_proof G h := by
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨rfl,hk⟩ := itree_step_inv_angelic hs
    refine ⟨_,_,h,id,?_⟩
    rintro _ ⟨x,hg⟩
    exact ⟨_,_,_,hk x,Std.Refl.refl _,hg⟩

variable {EV S} in
theorem itree_step_inv_demonic {T : Type b} {k : T → Tree} {s : S} {κ : Option EV}
    {Q : ITreeState EV S → Prop} (hs : itree_step EV S (↓ᵢ(ITree.bind (demonic T) k),s) κ Q) :
    κ = none ∧ ∃ x, Q (↓ᵢ(k x),s) := by
  unfold demonic send at hs
  rw [bind_trigger] at hs
  change itree_step EV S (↓ᵢ(Vis (inl1 (EDemonic T)) k),s) κ Q at hs
  cases hs <;> rename_i he <;>
    have hv := moduleE_eq_itree_inv _ _ (equiv_from_itree.mp he) <;>
    simp only [moduleE_eq_itree_,observe_tau,observe_vis,moduleE_eq_itree_view] at hv
  rename_i y l
  obtain ⟨rfl,hk⟩ := hv
  unfold pweqeq at hk
  refine ⟨rfl,y,?_⟩
  rw [eq_itree_eq (hk y)]

@[rocq_alias dimsum.core.itree_mod.itree_step_Exist_s]
instance itree_step_Exist_s (T : Type b) (k : T → Tree) (s : S) :
    ITreeTStepS (ITree.bind (demonic T) k) s none (fun G => ∃ x, G (k x) s) where
  itree_tsteps_proof G h := by
    obtain ⟨x,h⟩ := h
    unfold demonic send
    rw [bind_trigger]
    refine steps_spec_step_end _ _ _ _ _ (IDemonicS T x _ k s (Std.Refl.refl _)) ?_
    rintro _ rfl
    exact h

@[rocq_alias dimsum.core.itree_mod.itree_step_Exist_i]
instance itree_step_Exist_i (T : Type b) (k : T → Tree) (s : S) :
    ITreeTStepI (ITree.bind (demonic T) k) s
      (fun G => ∀ x, G true none (fun G' => G' (k x) s)) where
  itree_tstepi_proof G h := by
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨rfl,x,hk⟩ := itree_step_inv_demonic hs
    exact ⟨_,_,h x,id,fun _ hg => ⟨_,_,_,hk,Std.Refl.refl _,hg⟩⟩

variable {EV S} in
theorem itree_step_inv_get_state {k : S → Tree} {s : S} {κ : Option EV}
    {Q : ITreeState EV S → Prop} (hs : itree_step EV S (↓ᵢ(ITree.bind (get_state (S := S)) k),s) κ Q) :
    κ = none ∧ Q (↓ᵢ(k s),s) := by
  unfold get_state send at hs
  rw [bind_trigger] at hs
  change itree_step EV S (↓ᵢ(Vis (inr1 (inr1 EGetState)) k),s) κ Q at hs
  cases hs <;> rename_i he <;>
    have hv := moduleE_eq_itree_inv _ _ (equiv_from_itree.mp he) <;>
    simp only [moduleE_eq_itree_,observe_tau,observe_vis,moduleE_eq_itree_view] at hv
  rw [eq_itree_eq (hv s)]
  exact ⟨rfl,rfl⟩

@[rocq_alias dimsum.core.itree_mod.itree_step_Get_s]
instance itree_step_Get_s (k : S → Tree) (s : S) :
    ITreeTStepS (ITree.bind (get_state (S := S)) k) s none (fun G => G (k s) s) where
  itree_tsteps_proof G h := by
    unfold get_state send
    rw [bind_trigger]
    refine steps_spec_step_end _ _ _ _ _ (IGetS _ k s (Std.Refl.refl _)) ?_
    rintro _ rfl
    exact h

@[rocq_alias dimsum.core.itree_mod.itree_step_Get_i]
instance itree_step_Get_i (k : S → Tree) (s : S) :
    ITreeTStepI (ITree.bind (get_state (S := S)) k) s
      (fun G => G true none (fun G' => G' (k s) s)) where
  itree_tstepi_proof G h := by
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨rfl,hk⟩ := itree_step_inv_get_state hs
    exact ⟨_,_,h,id,fun _ hg => ⟨_,_,_,hk,Std.Refl.refl _,hg⟩⟩

variable {EV S} in
theorem itree_step_inv_set_state {k : PUnit.{b+1} → Tree} {s : S} {s' : S} {κ : Option EV}
    {Q : ITreeState EV S → Prop} (hs : itree_step EV S (↓ᵢ(ITree.bind (set_state s') k),s) κ Q) :
    κ = none ∧ Q (↓ᵢ(k .unit),s') := by
  unfold set_state send at hs
  rw [bind_trigger] at hs
  change itree_step EV S (↓ᵢ(Vis (inr1 (inr1 (ESetState s'))) k),s) κ Q at hs
  cases hs <;> rename_i he <;>
    have hv := moduleE_eq_itree_inv _ _ (equiv_from_itree.mp he) <;>
    simp only [moduleE_eq_itree_,observe_tau,observe_vis,moduleE_eq_itree_view] at hv
  rw [hv.1,eq_itree_eq hv.2]
  exact ⟨rfl,rfl⟩

@[rocq_alias dimsum.core.itree_mod.itree_step_Put_s]
instance itree_step_Put_s (k : PUnit.{b+1} → Tree) (s : S) (s' : S) :
    ITreeTStepS (ITree.bind (set_state s') k) s none (fun G => G (k .unit) s') where
  itree_tsteps_proof G h := by
    unfold set_state send
    rw [bind_trigger]
    refine steps_spec_step_end _ _ _ _ _ (ISetS _ k s s' (Std.Refl.refl _)) ?_
    rintro _ rfl
    exact h

@[rocq_alias dimsum.core.itree_mod.itree_step_Put_i]
instance itree_step_Put_i (k : PUnit.{b+1} → Tree) (s : S) (s' : S) :
    ITreeTStepI (ITree.bind (set_state s') k) s
      (fun G => G true none (fun G' => G' (k .unit) s')) where
  itree_tstepi_proof G h := by
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨rfl,hk⟩ := itree_step_inv_set_state hs
    exact ⟨_,_,h,id,fun _ hg => ⟨_,_,_,hk,Std.Refl.refl _,hg⟩⟩

@[rocq_alias dimsum.core.itree_mod.itree_step_Ub_s]
instance itree_step_Ub_s (T : Type r) (k : T → Tree) (s : S) :
    ITreeTStepS (ITree.bind UB k) s none (fun _ => True) where
  itree_tsteps_proof G _ := by
    rw [UB,ITree.bind_bind]
    unfold angelic send
    rw [bind_trigger]
    refine steps_spec_step_end _ _ _ _ _ (IAngelicS PEmpty _ _ s (Std.Refl.refl _)) ?_
    rintro _ ⟨x,_⟩
    nomatch x

@[rocq_alias dimsum.core.itree_mod.itree_step_Ub_end_s]
instance itree_step_Ub_end_s (s : S) :
    ITreeTStepS (UB : Tree) s none (fun _ => True) where
  itree_tsteps_proof G _ := by
    unfold UB
    unfold angelic send
    rw [bind_trigger]
    refine steps_spec_step_end _ _ _ _ _ (IAngelicS PEmpty _ _ s (Std.Refl.refl _)) ?_
    rintro _ ⟨x,_⟩
    nomatch x

@[rocq_alias dimsum.core.itree_mod.itree_step_Nb_i]
instance itree_step_Nb_i (T : Type r) (k : T → Tree) (s : S) :
    ITreeTStepI (ITree.bind NB k) s (fun G => G true none (fun _ => True)) where
  itree_tstepi_proof G _ := by
    rw [NB,ITree.bind_bind]
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨_,x,_⟩ := itree_step_inv_demonic hs
    nomatch x

@[rocq_alias dimsum.core.itree_mod.itree_step_Nb_end_i]
instance itree_step_Nb_end_i (s : S) :
    ITreeTStepI (NB : Tree) s (fun G => G true none (fun _ => True)) where
  itree_tstepi_proof G _ := by
    unfold NB
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨_,x,_⟩ := itree_step_inv_demonic hs
    nomatch x

@[rocq_alias dimsum.core.itree_mod.itree_step_Assume_s]
instance itree_step_Assume_s (P : Prop) (k : PUnit.{b+1} → Tree) (s : S) :
    ITreeTStepS (ITree.bind (assume P) k) s none (fun G => P → G (k .unit) s) where
  itree_tsteps_proof G h := by
    rw [assume,ITree.bind_bind]
    simp only [ITree.bind_ret_l]
    unfold angelic send
    rw [bind_trigger]
    refine steps_spec_step_end _ _ _ _ _ (IAngelicS (ULift (PLift P)) _ (fun _ => k .unit) s (Std.Refl.refl _)) ?_
    rintro _ ⟨x,rfl⟩
    exact h x.down.down

@[rocq_alias dimsum.core.itree_mod.itree_step_Assume_i]
instance itree_step_Assume_i (P : Prop) (k : PUnit.{b+1} → Tree) (s : S) :
    ITreeTStepI (ITree.bind (assume P) k) s (fun G => G true none (fun G' => P ∧ G' (k .unit) s)) where
  itree_tstepi_proof G h := by
    rw [assume,ITree.bind_bind]
    simp only [ITree.bind_ret_l]
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨rfl,hk⟩ := itree_step_inv_angelic hs
    exact ⟨_,_,h,id,fun _ hg => ⟨_,_,_,hk ⟨⟨hg.1⟩⟩,Std.Refl.refl _,hg.2⟩⟩

@[rocq_alias dimsum.core.itree_mod.itree_step_Assert_s]
instance itree_step_Assert_s (P : Prop) (k : PUnit.{b+1} → Tree) (s : S) :
    ITreeTStepS (ITree.bind (assert P) k) s none (fun G => P ∧ G (k .unit) s) where
  itree_tsteps_proof G h := by
    rw [assert,ITree.bind_bind]
    simp only [ITree.bind_ret_l]
    unfold demonic send
    rw [bind_trigger]
    refine steps_spec_step_end _ _ _ _ _
      (IDemonicS (ULift (PLift P)) ⟨⟨h.1⟩⟩ _ (fun _ => k .unit) s (Std.Refl.refl _)) ?_
    rintro _ rfl
    exact h.2

@[rocq_alias dimsum.core.itree_mod.itree_step_Assert_i]
instance itree_step_Assert_i (P : Prop) (k : PUnit.{b+1} → Tree) (s : S) :
    ITreeTStepI (ITree.bind (assert P) k) s (fun G => P → G true none (fun G' => G' (k .unit) s)) where
  itree_tstepi_proof G h := by
    rw [assert,ITree.bind_bind]
    simp only [ITree.bind_ret_l]
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨rfl,x,hk⟩ := itree_step_inv_demonic hs
    exact ⟨_,_,h x.down.down,id,fun _ hg => ⟨_,_,_,hk,Std.Refl.refl _,hg⟩⟩

@[rocq_alias dimsum.core.itree_mod.itree_step_AssumeOpt_s]
instance itree_step_AssumeOpt_s (T : Type r) (o : Option T) (k : T → Tree) (s : S) :
    ITreeTStepS (ITree.bind (assume_option o) k) s none
      (fun G => ∀ x, o = some x → G (k x) s) where
  itree_tsteps_proof G h := by
    cases o with
    | some x =>
      rw [assume_option,ITree.bind_ret_l]
      exact steps_spec_end _ _ _ (h x rfl)
    | none => exact (itree_step_Ub_s EV S T k s).itree_tsteps_proof G trivial

@[rocq_alias dimsum.core.itree_mod.itree_step_AssumeOpt_i]
instance itree_step_AssumeOpt_i (T : Type r) (o : Option T) (k : T → Tree) (s : S) :
    ITreeTStepI (ITree.bind (assume_option o) k) s
      (fun G => G false none (fun G' => ∃ x, o = some x ∧ G' (k x) s)) where
  itree_tstepi_proof G h := by
    cases o with
    | some x =>
      rw [assume_option,ITree.bind_ret_l]
      apply steps_impl_end
      refine ⟨_,_,h,id,?_⟩
      rintro _ ⟨y,he,hg⟩
      cases he
      exact ⟨_,_,_,rfl,Std.Refl.refl _,hg⟩
    | none =>
      rw [assume_option,UB,ITree.bind_bind]
      apply steps_impl_step_end
      intro κ Q hs
      obtain ⟨rfl,_⟩ := itree_step_inv_angelic hs
      refine ⟨_,_,h,fun _ => rfl,?_⟩
      rintro _ ⟨_,⟨⟩,_⟩

@[rocq_alias dimsum.core.itree_mod.itree_step_AssertOpt_s]
instance itree_step_AssertOpt_s (T : Type r) (o : Option T) (k : T → Tree) (s : S) :
    ITreeTStepS (ITree.bind (assert_option o) k) s none
      (fun G => ∃ x, o = some x ∧ G (k x) s) where
  itree_tsteps_proof G h := by
    obtain ⟨x,rfl,h⟩ := h
    rw [assert_option,ITree.bind_ret_l]
    exact steps_spec_end _ _ _ h

@[rocq_alias dimsum.core.itree_mod.itree_step_AssertOpt_i]
instance itree_step_AssertOpt_i (T : Type r) (o : Option T) (k : T → Tree) (s : S) :
    ITreeTStepI (ITree.bind (assert_option o) k) s
      (fun G => ∀ x, o = some x → G false none (fun G' => G' (k x) s)) where
  itree_tstepi_proof G h := by
    cases o with
    | some x =>
      rw [assert_option,ITree.bind_ret_l]
      apply steps_impl_end
      exact ⟨_,_,h x rfl,id,fun _ hg => ⟨_,_,_,rfl,Std.Refl.refl _,hg⟩⟩
    | none =>
      rw [assert_option,NB,ITree.bind_bind]
      apply steps_impl_step_end
      intro κ Q hs
      obtain ⟨_,x,_⟩ := itree_step_inv_demonic hs
      nomatch x

end Rules

@[rocq_alias dimsum.core.itree_mod.tac_itree_step]
theorem tac_itree_step [ShrinkEvents.{u,v,b,w} E] (t t' : itree E R) (x : SmallITree.itree E R)
    (hx : x ⊒ ↓ᵢt) (ht : ITreeTStep true t t') : x ⊒ ↓ᵢt' :=
  Trans.trans hx (supseteq_from_itree.mpr ht.itree_tstep_proof)

theorem tac_itree_step_auto [ShrinkEvents.{u,v,b,w} E] {t t' : itree E R} {x : SmallITree.itree E R}
    (hx : x ⊒ ↓ᵢt) [ht : ITreeTStep true t t'] : x ⊒ ↓ᵢt' :=
  tac_itree_step t t' x hx ht

meta section
open Lean Meta Elab Tactic

/-- Identify the hypothesis by its local declaration, even when a later
binder shadows its name. A dependent use prevents the clear, so the
caller can try the next candidate just as in the upstream match. -/
def stepSmallTree (v : FVarId) : TacticM Unit := withoutRecover do
  let decl ← v.getDecl
  let name ← RelationHints.retainedName decl
  let arg ← Term.exprToSyntax decl.toExpr
  let proof ← elabTerm (← `(tac_itree_step_auto $arg)) none
  let g ← getMainGoal
  let (_,g) ← g.note name proof
  let g ← g.clear v
  replaceMainGoal [← RelationHints.refresh g smallTreeHints false]

scoped elab "itree_step_hyp " h:ident : tactic => withMainContext do
  stepSmallTree (← getFVarId h)

scoped elab &"itree_step" : tactic => withMainContext do
  for v in (← getLCtx).getFVarIds.reverse do
    let decl ← v.getDecl
    let type ← instantiateMVars decl.type
    if !decl.isImplementationDetail && type.consumeMData.isAppOf ``sqsupseteq then
      if ← tryTactic (stepSmallTree v) then return
  throwError "no small tree hypothesis admits another silent rewrite"

end

end StepClasses

namespace itree_test

@[rocq_alias dimsum.core.itree_mod.itree_test.test_itree]
protected def test_itree : itree (moduleE Nat Nat) void :=
  ITree.bind (get_state (S := Nat)) fun s => ITree.bind (set_state (s+1)) fun _ =>
    ITree.bind
      (ITree.bind
        (ITree.bind (get_state (S := Nat)) fun s => ITree.bind (set_state (s+1)) fun _ => Ret ())
        (fun _ => ITree.bind (visible (1 : Nat)) fun _ => Ret ()))
      (fun _ => NB)

end itree_test

end DimSum
