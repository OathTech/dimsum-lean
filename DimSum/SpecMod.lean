/-
DimSum, dimsum/spec_mod.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
public import DimSum.Spec
import DimSum.Axioms
public meta import DimSum.RelationHints

/-! Module semantics, congruence and step rules for specifications. -/

@[expose] public section

namespace DimSum

universe e b r t u
variable {EV : TypeEvent.{e}} {S : TypeBelowState.{b}} {R : Type r}

abbrev SpecState (EV : Type e) (S : Type b) := spec EV S void × S

@[rocq_alias dimsum.core.spec_mod.spec_step]
inductive spec_step (EV : Type e) (S : Type b) :
    SpecState EV S → Option EV → (SpecState EV S → Prop) → Prop where
  | SVisS (t t' s e) (he : t ≈ SVis e t') :
      spec_step EV S (t,s) (some e) (fun σ => σ = (t',s))
  | SAllS {X : Type} (t) (k : X → spec EV S void) (s) (he : t ≈ SAll k) :
      spec_step EV S (t,s) none (fun σ => ∃ x, σ = (k x,s))
  | SExS {X : Type} (t) (k : X → spec EV S void) (s) (x : X) (he : t ≈ SExist k) :
      spec_step EV S (t,s) none (fun σ => σ = (k x,s))
  | SGetS (t k s) (he : t ≈ SGet k) :
      spec_step EV S (t,s) none (fun σ => σ = (k s,s))
  | SPutS (t k s s') (he : t ≈ SPut s' k) :
      spec_step EV S (t,s) none (fun σ => σ = (k,s'))

attribute [rocq_alias dimsum.core.spec_mod.SVisS] spec_step.SVisS
attribute [rocq_alias dimsum.core.spec_mod.SAllS] spec_step.SAllS
attribute [rocq_alias dimsum.core.spec_mod.SExS] spec_step.SExS
attribute [rocq_alias dimsum.core.spec_mod.SGetS] spec_step.SGetS
attribute [rocq_alias dimsum.core.spec_mod.SPutS] spec_step.SPutS
export spec_step (SVisS SAllS SExS SGetS SPutS)

@[instance_reducible, rocq_alias dimsum.core.spec_mod.spec_trans]
def spec_trans (EV : Type e) (S : Type b) : ModTrans.{max (b+1) e,e} EV :=
  ⟨spec_step EV S⟩

@[rocq_alias dimsum.core.spec_mod.spec_vis_no_all]
instance spec_vis_no_all (EV : Type e) (S : Type b) : VisNoAng (spec_trans EV S) where
  vis_no_all _ _ _ hs := by
    cases hs with
    | SVisS => exact ⟨_,fun _ => Iff.rfl⟩

@[rocq_alias dimsum.core.spec_mod.spec_mod]
abbrev spec_mod (t : spec EV S void) (s : S) : Module EV := ⟨spec_trans EV S,(t,s)⟩

@[rocq_alias dimsum.core.spec_mod.spec_step_mono]
theorem spec_step_mono (σ₁ σ₂ : SpecState EV S) (κ : Option EV) (P : SpecState EV S → Prop)
    (hs : spec_step EV S σ₁ κ P) (he : σ₁.1 ≈ σ₂.1) (hs' : σ₁.2 = σ₂.2) :
    spec_step EV S σ₂ κ P := by
  rcases σ₂ with ⟨u,s⟩
  cases hs <;> change _ = s at hs' <;> subst s
  · exact .SVisS u _ _ _ (spec_equiv_equiv.trans (spec_equiv_equiv.symm he) (by assumption))
  · exact .SAllS u _ _ (spec_equiv_equiv.trans (spec_equiv_equiv.symm he) (by assumption))
  · exact .SExS u _ _ _ (spec_equiv_equiv.trans (spec_equiv_equiv.symm he) (by assumption))
  · exact .SGetS u _ _ (spec_equiv_equiv.trans (spec_equiv_equiv.symm he) (by assumption))
  · exact .SPutS u _ _ _ (spec_equiv_equiv.trans (spec_equiv_equiv.symm he) (by assumption))

abbrev SpecPost (EV : Type e) (S : Type b) := Bool → Option EV → (SpecState EV S → Prop) → Prop

def specStateRel (σ τ : spec EV S R × S) := σ.1 ≈ τ.1 ∧ σ.2 = τ.2

theorem specStateRel.refl (σ : spec EV S R × S) : specStateRel σ σ :=
  ⟨spec_equiv_equiv.refl _,rfl⟩

theorem specStateRel.symm {σ τ : spec EV S R × S} (h : specStateRel σ τ) : specStateRel τ σ :=
  ⟨spec_equiv_equiv.symm h.1,h.2.symm⟩

def SpecPredRel (P Q : spec EV S R × S → Prop) :=
  ∀ σ τ, specStateRel σ τ → (P σ ↔ Q τ)

theorem SpecPredRel.symm {P Q : spec EV S R × S → Prop} (h : SpecPredRel P Q) : SpecPredRel Q P :=
  fun σ τ he => (h τ σ he.symm).symm

@[rocq_alias dimsum.core.spec_mod.steps_impl_spec_equiv_rel]
def steps_impl_spec_equiv_rel (P Q : SpecPost EV S) : Prop :=
  ∀ (b b' : Bool) κ (P₁ P₂ : SpecState EV S → Prop), (∀ t s, P₁ (t,s) → ∃ t', t ≈ t' ∧ P₂ (t',s)) →
    (b → b') → P b κ P₁ → Q b' κ P₂

@[rocq_alias dimsum.core.spec_mod.steps_impl_spec_equiv_mono]
theorem steps_impl_spec_equiv_mono (t' : spec EV S void) (σ : SpecState EV S)
    (P Q : SpecPost EV S) (hp : steps_impl_spec_equiv_rel P Q)
    (ht : σ -{spec_trans EV S}-> P) (he : σ.1 ≈ t') : (t',σ.2) -{spec_trans EV S}-> Q := by
  rcases (steps_impl_unfold _ _ _).mp ht with h|h
  · apply steps_impl_end
    refine hp _ _ _ _ _ ?_ id h
    rintro t s hx
    change σ = (t,s) at hx
    subst σ
    exact ⟨_,he,rfl⟩
  apply steps_impl_step
  intro κ P' hs
  exploit h
  · exact spec_step_mono _ _ _ _ hs (spec_equiv_equiv.symm he) rfl
  rintro (h₁|⟨y,hy,hk,hr⟩)
  · exact .inl (hp _ _ _ _ _ (fun t s h => ⟨_,spec_equiv_equiv.refl _,h⟩) id h₁)
  · refine .inr ⟨y,hy,hk,steps_impl_mono _ _ _ (fun _ => P true) hr ?_⟩
    exact fun _ k G => hp _ _ k G G (fun _ _ h => ⟨_,spec_equiv_equiv.refl _,h⟩) id

@[rocq_alias dimsum.core.spec_mod.steps_impl_spec_proper]
theorem steps_impl_spec_proper (EV : Type e) (S : Type b)
    {σ τ : SpecState EV S} (he : specStateRel σ τ)
    {P Q : SpecPost EV S} (hp : steps_impl_spec_equiv_rel P Q) (ht : σ -{spec_trans EV S}-> P) :
    τ -{spec_trans EV S}-> Q := by
  have h := steps_impl_spec_equiv_mono _ _ _ _ hp ht he.1
  rwa [he.2] at h

@[rocq_alias dimsum.core.spec_mod.steps_impl_spec_proper_flip]
theorem steps_impl_spec_proper_flip (EV : Type e) (S : Type b)
    {σ τ : SpecState EV S} (he : specStateRel σ τ)
    {P Q : SpecPost EV S} (hp : steps_impl_spec_equiv_rel Q P) (ht : τ -{spec_trans EV S}-> Q) :
    σ -{spec_trans EV S}-> P := by
  have h := steps_impl_spec_equiv_mono _ _ _ _ hp ht (spec_equiv_equiv.symm he.1)
  rwa [← he.2] at h

@[rocq_alias dimsum.core.spec_mod.steps_spec_spec_equiv_mono]
theorem steps_spec_spec_equiv_mono (t' : spec EV S void) (σ : SpecState EV S) (κ : Option EV)
    (P Q : SpecState EV S → Prop) (hp : ∀ x y, specStateRel x y → P x → Q y)
    (ht : σ -{spec_trans EV S, κ}->ₛ P) (he : σ.1 ≈ t') :
    (t',σ.2) -{spec_trans EV S, κ}->ₛ Q := by
  rcases (steps_spec_unfold _ _ _ _).mp ht with ⟨hk,h⟩|⟨k,V,hs,hk,hv⟩
  · subst κ
    exact steps_spec_end _ _ _ (hp _ _ ⟨he,rfl⟩ h)
  apply (steps_spec_unfold _ _ _ _).mpr
  refine .inr ⟨k,V,spec_step_mono _ _ _ _ hs he rfl,hk,?_⟩
  intro y hy
  rcases hv y hy with ⟨hk',h⟩|⟨hk',h⟩
  · exact .inl ⟨hk',hp _ _ (.refl _) h⟩
  · exact .inr ⟨hk',steps_spec_mono _ _ _ _ _ h fun z => hp z z (.refl z)⟩

@[rocq_alias dimsum.core.spec_mod.steps_spec_spec_proper]
theorem steps_spec_spec_proper (EV : Type e) (S : Type b)
    {σ τ : SpecState EV S} (he : specStateRel σ τ)
    {κ κ' : Option EV} (hk : κ = κ') {P Q : SpecState EV S → Prop} (hp : SpecPredRel P Q) :
    (σ -{spec_trans EV S, κ}->ₛ P) ↔ (τ -{spec_trans EV S, κ'}->ₛ Q) := by
  subst κ'
  constructor
  · intro ht
    have h := steps_spec_spec_equiv_mono _ _ _ _ _ (fun x y hr => (hp x y hr).mp) ht he.1
    rwa [he.2] at h
  · intro ht
    have h := steps_spec_spec_equiv_mono _ _ _ _ _ (fun x y hr => (hp.symm x y hr).mp) ht he.symm.1
    rwa [he.symm.2] at h

@[rocq_alias dimsum.core.spec_mod.tnhas_trace_spec_equiv_mono]
theorem tnhas_trace_spec_equiv_mono (t t' : spec EV S void) (s : S) (xs : Trace EV)
    (P Q : SpecState EV S → Prop) (n : Ordinal) (hp : ∀ x y, specStateRel x y → P x → Q y)
    (ht : (t,s) ~{spec_trans EV S, xs, n}~>ₜ P) (he : t ≈ t') :
    (t',s) ~{spec_trans EV S, xs, n}~>ₜ Q := by
  have hv := tnhas_trace_inv _ _ _ _ _ ht
  refine tnhas_trace_under_tall _ _ _ _ _ _ _ hv (subtrace.refl _) ?_
  rintro ys (⟨hy,h⟩|⟨k,zs,V,fn,hs,hv,hy,hn⟩)
  · exact TNTraceEnd (hp (t,s) _ ⟨he,rfl⟩ h) hy
  refine TNTraceStep (fn := fn) (xs' := zs) (spec_step_mono _ _ _ _ hs he rfl) ?_ hn hy
  intro τ hτ
  exact tnhas_trace_mono _ _ _ _ _ _ _ (hv τ hτ) (subtrace.refl _) (o_le.refl _) fun x => hp x x (.refl _)

@[rocq_alias dimsum.core.spec_mod.tnhas_trace_spec_proper]
theorem tnhas_trace_spec_proper (EV : Type e) (S : Type b)
    {σ τ : SpecState EV S} (he : specStateRel σ τ)
    {xs ys : Trace EV} (hs : xs = ys) {n m : Ordinal} (hn : n = m) {P Q : SpecState EV S → Prop}
    (hp : SpecPredRel P Q) :
    (σ ~{spec_trans EV S, xs, n}~>ₜ P) ↔ (τ ~{spec_trans EV S, ys, m}~>ₜ Q) := by
  rcases σ with ⟨t,s⟩
  rcases τ with ⟨t',s'⟩
  obtain ⟨he,hs'⟩ := he
  change s = s' at hs'
  subst s' ys m
  exact ⟨fun ht => tnhas_trace_spec_equiv_mono _ _ _ _ _ _ _
    (fun x y hr => (hp x y hr).mp) ht he,
    fun ht => tnhas_trace_spec_equiv_mono _ _ _ _ _ _ _
      (fun x y hr => (hp.symm x y hr).mp) ht (spec_equiv_equiv.symm he)⟩

@[rocq_alias dimsum.core.spec_mod.thas_trace_spec_equiv_mono]
theorem thas_trace_spec_equiv_mono (t t' : spec EV S void) (s : S) (xs : Trace EV)
    (P Q : SpecState EV S → Prop) (hp : ∀ x y, specStateRel x y → P x → Q y)
    (ht : (t,s) ~{spec_trans EV S, xs}~>ₜ P) (he : t ≈ t') :
    (t',s) ~{spec_trans EV S, xs}~>ₜ Q := by
  have hv := thas_trace_inv _ _ _ _ ht
  refine thas_trace_under_tall _ _ _ _ _ _ hv (subtrace.refl _) ?_
  rintro ys (⟨hy,h⟩|⟨k,zs,V,hs,hv,hy⟩)
  · exact TTraceEnd (hp (t,s) _ ⟨he,rfl⟩ h) hy
  refine TTraceStep (xs' := zs) (spec_step_mono _ _ _ _ hs he rfl) ?_ hy
  intro τ hτ
  exact thas_trace_mono _ _ _ _ _ (hv τ hτ) (subtrace.refl _) fun x => hp x x (.refl _)

@[rocq_alias dimsum.core.spec_mod.spec_trans_proper]
theorem spec_trans_proper (EV : Type e) (S : Type b)
    {σ τ : SpecState EV S} (he : specStateRel σ τ)
    {xs ys : Trace EV} (hs : xs = ys) {P Q : SpecState EV S → Prop}
    (hp : SpecPredRel P Q) :
    (σ ~{spec_trans EV S, xs}~>ₜ P) ↔ (τ ~{spec_trans EV S, ys}~>ₜ Q) := by
  rcases σ with ⟨t,s⟩
  rcases τ with ⟨t',s'⟩
  obtain ⟨he,hs'⟩ := he
  change s = s' at hs'
  subst s' ys
  exact ⟨fun ht => thas_trace_spec_equiv_mono _ _ _ _ _ _
    (fun x y hr => (hp x y hr).mp) ht he,
    fun ht => thas_trace_spec_equiv_mono _ _ _ _ _ _
      (fun x y hr => (hp.symm x y hr).mp) ht (spec_equiv_equiv.symm he)⟩

@[rocq_alias dimsum.core.spec_mod.spec_rel]
def spec_rel {EV : Type e} {R : Type r} {S : Type b} (P : spec EV S R × S → Prop) (σ : spec EV S R × S) : Prop :=
  ∀ t, t ≈ σ.1 → P (t,σ.2)

@[rocq_alias dimsum.core.spec_mod.spec_rel_proper]
theorem spec_rel_proper (EV : Type e) (R : Type r) (S : Type b)
    (P : spec EV S R × S → Prop) : SpecPredRel (spec_rel P) (spec_rel P) := by
  rintro ⟨x,s⟩ ⟨y,t⟩ ⟨he,hs⟩
  change s = t at hs
  subst t
  refine spec_equiv_rewrite (P := fun t => spec_rel P (t,s)) (x := x) (y := y) he ?_
  intro a b hab
  exact ⟨fun h z hz => h z (spec_equiv_equiv.trans hz (spec_equiv_equiv.symm hab)),
    fun h z hz => h z (spec_equiv_equiv.trans hz hab)⟩

@[rocq_alias dimsum.core.spec_mod.spec_rel_elim]
theorem spec_rel_elim (EV : Type e) (S : Type b)
    (σ : SpecState EV S) (xs : Trace EV) (P : SpecState EV S → Prop)
    (ht : σ ~{spec_trans EV S, xs}~>ₜ spec_rel P) : σ ~{spec_trans EV S, xs}~>ₜ P :=
  thas_trace_mono _ _ _ _ _ ht (subtrace.refl _) fun _ h => h _ (spec_equiv_equiv.refl _)

@[rocq_alias dimsum.core.spec_mod.spec_rel_spec_elim]
theorem spec_rel_spec_elim (EV : Type e) (S : Type b)
    (σ : SpecState EV S) (κ : Option EV) (P : SpecState EV S → Prop)
    (ht : σ -{spec_trans EV S, κ}->ₛ spec_rel P) : σ -{spec_trans EV S, κ}->ₛ P :=
  steps_spec_mono _ _ _ _ _ ht fun _ h => h _ (spec_equiv_equiv.refl _)

@[rocq_alias dimsum.core.spec_mod.spec_impl_rel]
def spec_impl_rel (P : SpecPost EV S) : SpecPost EV S :=
  fun b κ Pσ => ∀ (b' : Bool) (Pσ' : SpecState EV S → Prop),
    (∀ t s, Pσ (t,s) → ∃ t', t ≈ t' ∧ Pσ' (t',s)) → (b → b') → P b' κ Pσ'

@[rocq_alias dimsum.core.spec_mod.spec_impl_rel_proper]
theorem spec_impl_rel_proper (EV : Type e) (S : Type b)
    (P : SpecPost EV S) :
    steps_impl_spec_equiv_rel (spec_impl_rel P) (spec_impl_rel P) := by
  intro b b' κ P₁ P₂ hp hb h b'' P₃ hq hc
  refine h _ _ ?_ (fun h => hc (hb h))
  intro t s ht
  obtain ⟨u,hu,h₂⟩ := hp t s ht
  obtain ⟨v,hv,h₃⟩ := hq u s h₂
  exact ⟨v,spec_equiv_equiv.trans hu hv,h₃⟩

@[rocq_alias dimsum.core.spec_mod.spec_impl_rel_elim]
theorem spec_impl_rel_elim (EV : Type e) (S : Type b)
    (σ : SpecState EV S) (P : SpecPost EV S)
    (ht : σ -{spec_trans EV S}-> spec_impl_rel P) : σ -{spec_trans EV S}-> P :=
  steps_impl_mono _ _ _ _ ht fun _ _ _ h =>
    h _ _ (fun _ _ h' => ⟨_,spec_equiv_equiv.refl _,h'⟩) id

@[rocq_alias dimsum.core.spec_mod.tsim_spec_l_proper]
theorem tsim_spec_l_proper (EV : Type e) (S : Type b)
    (m : ModTrans EV) (n : Ordinal) (b : Bool)
    {σ τ : SpecState EV S} (he : specStateRel σ τ) {p q : Trace EV} (hp : p = q)
    {x y : m.m_state} (hx : x = y) :
    (σ ⪯{spec_trans EV S,m,n,b,p} x) ↔ (τ ⪯{spec_trans EV S,m,n,b,q} y) := by
  subst q y
  constructor
  · intro h xs n' hn ht
    exact h xs n' hn ((tnhas_trace_spec_proper EV S he rfl rfl (fun _ _ _ => Iff.rfl)).mpr ht)
  · intro h xs n' hn ht
    exact h xs n' hn ((tnhas_trace_spec_proper EV S he rfl rfl (fun _ _ _ => Iff.rfl)).mp ht)

@[rocq_alias dimsum.core.spec_mod.tsim_spec_r_proper]
theorem tsim_spec_r_proper (EV : Type e) (S : Type b)
    (m : ModTrans EV) (n : Ordinal) (b : Bool)
    {x y : m.m_state} (hx : x = y) {p q : Trace EV} (hp : p = q)
    {σ τ : SpecState EV S} (he : specStateRel σ τ) :
    (x ⪯{m,spec_trans EV S,n,b,p} σ) ↔ (y ⪯{m,spec_trans EV S,n,b,q} τ) := by
  subst q y
  constructor
  · intro h xs n' hn ht
    exact (spec_trans_proper EV S he rfl (fun _ _ _ => Iff.rfl)).mp (h xs n' hn ht)
  · intro h xs n' hn ht
    exact (spec_trans_proper EV S he rfl (fun _ _ _ => Iff.rfl)).mpr (h xs n' hn ht)

@[rocq_alias dimsum.core.spec_mod.SpecEq]
class SpecEq (t : spec EV S R) (t' : semiOutParam (spec EV S R)) : Prop where
  spec_eq_proof : t ≈ t'

attribute [rocq_alias dimsum.core.spec_mod.Build_SpecEq] SpecEq.mk
attribute [rocq_alias dimsum.core.spec_mod.spec_eq_proof] SpecEq.spec_eq_proof
export SpecEq (spec_eq_proof)

@[rocq_alias dimsum.core.spec_mod.SpecEq_refl]
instance (priority := 50) SpecEq_refl (t : spec EV S R) : SpecEq t t :=
  ⟨spec_equiv_equiv.refl _⟩

@[rocq_alias dimsum.core.spec_mod.SpecTStep]
class SpecTStep (cont : Bool) (t : spec EV S void) (t' : semiOutParam (spec EV S void)) : Prop where
  spec_tstep_proof : t ≈ t'

attribute [rocq_alias dimsum.core.spec_mod.Build_SpecTStep] SpecTStep.mk
attribute [rocq_alias dimsum.core.spec_mod.spec_tstep_proof] SpecTStep.spec_tstep_proof
export SpecTStep (spec_tstep_proof)

@[rocq_alias dimsum.core.spec_mod.SpecTStepS]
class SpecTStepS (t : spec EV S void) (s : S) (κ : semiOutParam (Option EV))
    (P : semiOutParam ((spec EV S void → S → Prop) → Prop)) : Prop where
  spec_tsteps_proof (G : SpecState EV S → Prop) :
    P (fun t' s' => spec_rel G (t',s')) → (t,s) -{spec_trans EV S, κ}->ₛ spec_rel G

attribute [rocq_alias dimsum.core.spec_mod.Build_SpecTStepS] SpecTStepS.mk
attribute [rocq_alias dimsum.core.spec_mod.spec_tsteps_proof] SpecTStepS.spec_tsteps_proof
export SpecTStepS (spec_tsteps_proof)

@[rocq_alias dimsum.core.spec_mod.spec_step_s_spec_step_cont]
instance (priority := 200) spec_step_s_spec_step_cont (EV : Type e) (S : Type b)
    (t t' : spec EV S void) (s : S)
    (κ : Option EV) (P) [ht : SpecTStep true t t'] [hs : SpecTStepS t' s κ P] :
    SpecTStepS t s κ P where
  spec_tsteps_proof G h :=
    (steps_spec_spec_proper EV S (σ := (t,s)) (τ := (t',s)) ⟨ht.spec_tstep_proof,rfl⟩ rfl (spec_rel_proper EV void S G)).mpr
      (hs.spec_tsteps_proof G h)

@[rocq_alias dimsum.core.spec_mod.spec_step_s_spec_step_no_cont]
instance (priority := 100) spec_step_s_spec_step_no_cont (EV : Type e) (S : Type b)
    (t t' : spec EV S void)
    (s : S) [ht : SpecTStep false t t'] : SpecTStepS t s none (fun G => G t' s) where
  spec_tsteps_proof G h :=
    (steps_spec_spec_proper EV S (σ := (t,s)) (τ := (t',s)) ⟨ht.spec_tstep_proof,rfl⟩ rfl (spec_rel_proper EV void S G)).mpr
      (steps_spec_end _ _ _ h)

@[rocq_alias dimsum.core.spec_mod.spec_tstep_s]
instance (priority := 980) spec_tstep_s (s : S) (t t' : spec EV S void) (κ : Option EV)
    [ht : SpecEq t t'] {P} [hs : SpecTStepS t' s κ P] :
    TStepS (spec_trans EV S) (t,s)
      (fun G => G κ (fun G' => P (fun u s' => spec_rel G' (u,s')))) where
  tsteps_proof G h := by
    refine ⟨_,_,h,?_⟩
    intro G' hp
    apply spec_rel_spec_elim
    exact (steps_spec_spec_proper EV S (σ := (t,s)) (τ := (t',s)) ⟨ht.spec_eq_proof,rfl⟩ rfl (spec_rel_proper EV void S G')).mpr
      (hs.spec_tsteps_proof G' hp)

@[rocq_alias dimsum.core.spec_mod.SpecTStepI]
class SpecTStepI (t : spec EV S void) (s : S)
    (P : semiOutParam ((Bool → Option EV → ((spec EV S void → S → Prop) → Prop) → Prop) → Prop)) :
    Prop where
  spec_tstepi_proof (G : Bool → Option EV → ((spec EV S void → S → Prop) → Prop) → Prop) :
    P G → (t,s) -{spec_trans EV S}-> (fun b κ Q => ∃ (b' : Bool), ∃ P',
      G b' κ P' ∧ (b' → b) ∧ ∀ G', P' G' → ∃ t t' s, Q (t,s) ∧ t ≈ t' ∧ G' t' s)

attribute [rocq_alias dimsum.core.spec_mod.Build_SpecTStepI] SpecTStepI.mk
attribute [rocq_alias dimsum.core.spec_mod.spec_tstepi_proof] SpecTStepI.spec_tstepi_proof
export SpecTStepI (spec_tstepi_proof)

@[rocq_alias dimsum.core.spec_mod.spec_step_i_spec_step_cont]
instance (priority := 200) spec_step_i_spec_step_cont (EV : Type e) (S : Type b)
    (t t' : spec EV S void) (s : S)
    (P) [ht : SpecTStep true t t'] [hi : SpecTStepI t' s P] :
    SpecTStepI t s P where
  spec_tstepi_proof G h := by
    apply spec_impl_rel_elim
    apply steps_impl_spec_proper_flip EV S (σ := (t,s)) (τ := (t',s)) ⟨ht.spec_tstep_proof,rfl⟩ (spec_impl_rel_proper EV S _)
    refine steps_impl_mono _ _ _ _ (hi.spec_tstepi_proof G h) ?_
    rintro b κ Q ⟨b',V,hg,hb,hv⟩ b'' Q' hq hb'
    refine ⟨b',V,hg,fun h => hb' (hb h),?_⟩
    intro G' h'
    obtain ⟨u,v,a,hu,he,hv'⟩ := hv G' h'
    obtain ⟨w,hw,hq'⟩ := hq u a hu
    exact ⟨w,v,a,hq',spec_equiv_equiv.trans (spec_equiv_equiv.symm hw) he,hv'⟩

@[rocq_alias dimsum.core.spec_mod.spec_step_i_spec_step_no_cont]
instance (priority := 100) spec_step_i_spec_step_no_cont (EV : Type e) (S : Type b)
    (t t' : spec EV S void) (s : S)
    [ht : SpecTStep false t t'] : SpecTStepI t s (fun G => G false none (fun G' => G' t' s)) where
  spec_tstepi_proof G h := by
    apply steps_impl_end
    exact ⟨_,_,h,id,fun _ hg => ⟨t,t',s,rfl,ht.spec_tstep_proof,hg⟩⟩

@[rocq_alias dimsum.core.spec_mod.spec_tstep_i]
instance (priority := 980) spec_tstep_i (s : S) (t t' : spec EV S void)
    [ht : SpecEq t t'] {P} [hi : SpecTStepI t' s P] :
    TStepI (spec_trans EV S) (t,s) (fun G =>
      P (fun b κ V => G b κ (fun G' => V (fun u s' => spec_rel G' (u,s'))))) where
  tstepi_proof G h := by
    apply spec_impl_rel_elim
    apply steps_impl_spec_proper_flip EV S (σ := (t,s)) (τ := (t',s)) ⟨ht.spec_eq_proof,rfl⟩ (spec_impl_rel_proper EV S _)
    refine steps_impl_mono _ _ _ _ (hi.spec_tstepi_proof _ h) ?_
    rintro b κ Q ⟨b',V,hg,hb,hv⟩ b'' Q' hq hb'
    refine ⟨b',_,hg,fun h => hb' (hb h),?_⟩
    intro G' h'
    obtain ⟨u,v,a,hu,he,hv'⟩ := hv _ h'
    obtain ⟨w,hw,hq'⟩ := hq u a hu
    exact ⟨(w,a),hq',hv' w (spec_equiv_equiv.trans (spec_equiv_equiv.symm hw) he)⟩

section Inference

instance {t : spec EV S R} {t'} [h : SpecEq t t'] :
    RuleResult (SpecEq t) t' := ⟨h⟩

@[default_instance] theorem SpecEq.select {t : spec EV S R} {t'}
    [h : RuleResult (SpecEq t) t'] : SpecEq t t' := h.selected

instance {cont : Bool} {t : spec EV S void} {t'} [h : SpecTStep cont t t'] :
    RuleResult (SpecTStep cont t) t' := ⟨h⟩

@[default_instance] theorem SpecTStep.select {cont : Bool} {t : spec EV S void} {t'}
    [h : RuleResult (SpecTStep cont t) t'] : SpecTStep cont t t' := h.selected

instance {t : spec EV S void} {s : S} {P} [h : SpecTStepI t s P] :
    RuleResult (SpecTStepI t s) P := ⟨h⟩

@[default_instance] theorem SpecTStepI.select {t : spec EV S void} {s : S} {P}
    [h : RuleResult (SpecTStepI t s) P] : SpecTStepI t s P := h.selected

variable {t : spec EV S void} {s : S} {κ : Option EV}
  {P : (spec EV S void → S → Prop) → Prop}

instance {K : Type _} {key : Option EV → ((spec EV S void → S → Prop) → Prop) → K}
    [h : SpecTStepS t s κ P] : RuleResults (SpecTStepS t s) key (key κ P) κ P := ⟨h⟩

@[default_instance] theorem SpecTStepS.byEvent
    [h : RuleResults (SpecTStepS t s) (fun k _ => k) κ κ P] : SpecTStepS t s κ P := h.selected

@[default_instance] theorem SpecTStepS.byPost
    [h : RuleResults (SpecTStepS t s) (fun _ p => p) P κ P] : SpecTStepS t s κ P := h.selected

@[default_instance low] theorem SpecTStepS.select
    [h : RuleResults (SpecTStepS t s) (fun _ _ => ()) () κ P] : SpecTStepS t s κ P := h.selected

end Inference

@[rocq_alias dimsum.core.spec_mod.spec_tstep_bind]
instance spec_tstep_bind (A : Type t) (B : Type u) (h : B → spec EV S void)
    (k : A → spec EV S B) (t : spec EV S A) (cont : Bool) :
    SpecTStep cont (Spec.bind (Spec.bind t k) h) (Spec.bind t (fun r => Spec.bind (k r) h)) :=
  ⟨bind_bind _ _ _⟩

-- Setoid rewriting of a bind at a constructor, with the inner return exposed as well.
theorem spec_bind_sgo (p : spec' EV S R) (k : R → spec EV S void) :
    Spec.bind (sgo p) k ≈ Spec.bindBody k p := by
  have h := unfold_bind k (sgo p)
  rwa [bind_,sobserve_sgo] at h

@[rocq_alias dimsum.core.spec_mod.spec_tstep_ret]
instance spec_tstep_ret (R : Type r) (h : R → spec EV S void) (x : R) (cont : Bool) :
    SpecTStep cont (Spec.bind (TRet x) h) (h x) := ⟨spec_bind_sgo (SRetF x) h⟩

@[rocq_alias dimsum.core.spec_mod.spec_tstep_forever]
instance spec_tstep_forever (EV : Type e) (S : Type b) (R : Type r) (t : spec EV S R) :
    SpecTStep false (Spec.forever t) (Spec.bind t (fun _ => Spec.forever t)) :=
  ⟨unfold_forever _⟩

@[rocq_alias dimsum.core.spec_mod.spec_tstep_iter]
instance spec_tstep_iter (EV : Type e) (S : Type b) (I : Type t)
    (step : I → spec EV S (I ⊕ void)) (i : I) :
    SpecTStep false (Spec.iter step i) (Spec.bind (step i) (fun z => match z with
      | .inl j => Spec.iter step j
      | .inr r => TRet r)) :=
  ⟨by
    refine spec_equiv_equiv.trans (unfold_iter step i) (bind_Proper (spec_equiv_equiv.refl _) ?_)
    intro z
    cases z <;> exact spec_equiv_equiv.refl _⟩

@[rocq_alias dimsum.core.spec_mod.spec_tstep_Tau]
instance spec_tstep_Tau (t : spec EV S void) (cont : Bool) :
    SpecTStep cont (STau t) t := ⟨stau_equiv _⟩

section inversions

variable {s : S} {κ : Option EV} {Q : SpecState EV S → Prop}

theorem spec_step_inv_Vis {e : EV} {t : spec EV S void} (hs : spec_step EV S (SVis e t,s) κ Q) :
    ∃ t', κ = some e ∧ t ≈ t' ∧ Q (t',s) := by
  cases hs with
  | SVisS _ _ _ _ h =>
    have hv := spec_equiv_inv _ _ h
    rw [spec_equiv_,sobserve_sgo,sobserve_sgo,specView] at hv
    exact ⟨_,congrArg some hv.1.symm,hv.2,rfl⟩
  | _ =>
    rename_i h
    have hv := spec_equiv_inv _ _ h
    simp only [spec_equiv_,sobserve_sgo,specView] at hv

theorem spec_step_inv_All {X : Type} {k : X → spec EV S void} (hs : spec_step EV S (SAll k,s) κ Q) :
    κ = none ∧ ∀ x, ∃ t', k x ≈ t' ∧ Q (t',s) := by
  cases hs with
  | @SAllS Y _ l _ h =>
    have hv := spec_equiv_inv _ _ h
    rw [spec_equiv_,sobserve_sgo,sobserve_sgo,specView] at hv
    obtain ⟨rfl,hk⟩ := hv
    exact ⟨rfl,fun x => ⟨_,hk x,⟨x,rfl⟩⟩⟩
  | _ =>
    rename_i h
    have hv := spec_equiv_inv _ _ h
    simp only [spec_equiv_,sobserve_sgo,specView] at hv

theorem spec_step_inv_Exist {X : Type} {k : X → spec EV S void}
    (hs : spec_step EV S (SExist k,s) κ Q) : κ = none ∧ ∃ x t', k x ≈ t' ∧ Q (t',s) := by
  cases hs with
  | @SExS Y _ l _ x h =>
    have hv := spec_equiv_inv _ _ h
    rw [spec_equiv_,sobserve_sgo,sobserve_sgo,specView] at hv
    obtain ⟨rfl,hk⟩ := hv
    exact ⟨rfl,x,_,hk x,rfl⟩
  | _ =>
    rename_i h
    have hv := spec_equiv_inv _ _ h
    simp only [spec_equiv_,sobserve_sgo,specView] at hv

theorem spec_step_inv_Get {k : S → spec EV S void} (hs : spec_step EV S (SGet k,s) κ Q) :
    κ = none ∧ ∃ t', k s ≈ t' ∧ Q (t',s) := by
  cases hs with
  | SGetS _ _ _ h =>
    have hv := spec_equiv_inv _ _ h
    rw [spec_equiv_,sobserve_sgo,sobserve_sgo,specView] at hv
    exact ⟨rfl,_,hv s,rfl⟩
  | _ =>
    rename_i h
    have hv := spec_equiv_inv _ _ h
    simp only [spec_equiv_,sobserve_sgo,specView] at hv

theorem spec_step_inv_Put {s' : S} {t : spec EV S void}
    (hs : spec_step EV S (SPut s' t,s) κ Q) : κ = none ∧ ∃ t', t ≈ t' ∧ Q (t',s') := by
  cases hs with
  | SPutS _ _ _ _ h =>
    have hv := spec_equiv_inv _ _ h
    rw [spec_equiv_,sobserve_sgo,sobserve_sgo,specView] at hv
    exact ⟨rfl,_,hv.2,Prod.ext rfl hv.1⟩
  | _ =>
    rename_i h
    have hv := spec_equiv_inv _ _ h
    simp only [spec_equiv_,sobserve_sgo,specView] at hv

end inversions

theorem spec_bind_vis (e : EV) (k : Unit → spec EV S void) :
    Spec.bind (TVis e) k ≈ SVis e (k ()) := by
  refine spec_equiv_equiv.trans (spec_bind_sgo _ _) ?_
  rw [Spec.bindBody]
  exact sgo_proper (SVisF_proper rfl (bind_ret_l _ _))

theorem spec_bind_all {X : Type} (k : X → spec EV S void) :
    Spec.bind (TAll X) k ≈ SAll k := by
  refine spec_equiv_equiv.trans (spec_bind_sgo _ _) ?_
  rw [Spec.bindBody]
  exact sgo_proper (SAllF_proper fun i => bind_ret_l i k)

theorem spec_bind_exist {X : Type} (k : X → spec EV S void) :
    Spec.bind (TExist X) k ≈ SExist k := by
  refine spec_equiv_equiv.trans (spec_bind_sgo _ _) ?_
  rw [Spec.bindBody]
  exact sgo_proper (SExistF_proper fun i => bind_ret_l i k)

theorem spec_bind_get (k : S → spec EV S void) : Spec.bind TGet k ≈ SGet k := by
  refine spec_equiv_equiv.trans (spec_bind_sgo _ _) ?_
  rw [Spec.bindBody]
  exact sgo_proper (SGetF_proper fun i => bind_ret_l i k)

theorem spec_bind_put (s : S) (k : Unit → spec EV S void) :
    Spec.bind (TPut s) k ≈ SPut s (k ()) := by
  refine spec_equiv_equiv.trans (spec_bind_sgo _ _) ?_
  rw [Spec.bindBody]
  exact sgo_proper (SPutF_proper rfl (bind_ret_l _ _))

theorem spec_bind_ub (k : R → spec EV S void) : Spec.bind TUb k ≈ TUb := by
  refine spec_equiv_equiv.trans (spec_bind_sgo _ _) ?_
  rw [Spec.bindBody]
  exact sgo_proper (SAllF_proper fun i => nomatch i)

theorem spec_bind_nb (k : R → spec EV S void) : Spec.bind TNb k ≈ TNb := by
  refine spec_equiv_equiv.trans (spec_bind_sgo _ _) ?_
  rw [Spec.bindBody]
  exact sgo_proper (SExistF_proper fun i => nomatch i)

theorem spec_bind_assume (P : Prop) (k : Unit → spec EV S void) :
    Spec.bind (TAssume P) k ≈ SAll (X := PLift P) (fun _ => k ()) := by
  refine spec_equiv_equiv.trans (spec_bind_sgo _ _) ?_
  rw [Spec.bindBody]
  exact sgo_proper (SAllF_proper fun _ => bind_ret_l () k)

theorem spec_bind_assert (P : Prop) (k : Unit → spec EV S void) :
    Spec.bind (TAssert P) k ≈ SExist (X := PLift P) (fun _ => k ()) := by
  refine spec_equiv_equiv.trans (spec_bind_sgo _ _) ?_
  rw [Spec.bindBody]
  exact sgo_proper (SExistF_proper fun _ => bind_ret_l () k)

private theorem spec_step_rewrite {x y : spec EV S void} {s : S} {κ Q}
    (he : x ≈ y) (hs : spec_step EV S (x,s) κ Q) : spec_step EV S (y,s) κ Q :=
  spec_step_mono _ _ _ _ hs he rfl

section Rules
variable (EV S R)

@[rocq_alias dimsum.core.spec_mod.spec_step_Vis_s]
instance spec_step_Vis_s (k : Unit → spec EV S void) (s : S) (e : EV) :
    SpecTStepS (Spec.bind (TVis e) k) s (some e) (fun G => G (k ()) s) where
  spec_tsteps_proof G h := by
    exact steps_spec_step_end _ _ _ _ _ (SVisS _ (k ()) s e (spec_bind_vis e k)) (by rintro _ rfl; exact h)

@[rocq_alias dimsum.core.spec_mod.spec_step_Vis_i]
instance spec_step_Vis_i (k : Unit → spec EV S void) (s : S) (e : EV) :
    SpecTStepI (Spec.bind (TVis e) k) s (fun G => G true (some e) (fun G' => G' (k ()) s)) where
  spec_tstepi_proof G h := by
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨t,rfl,ht,hq⟩ := spec_step_inv_Vis (spec_step_rewrite (spec_bind_vis e k) hs)
    exact ⟨_,_,h,id,fun _ hg => ⟨_,_,_,hq,spec_equiv_equiv.symm ht,hg⟩⟩

@[rocq_alias dimsum.core.spec_mod.spec_step_All_s]
instance spec_step_All_s (X : Type) (k : X → spec EV S void) (s : S) :
    SpecTStepS (Spec.bind (TAll X) k) s none (fun G => ∀ x, G (k x) s) where
  spec_tsteps_proof G h := by
    refine steps_spec_step_end _ _ _ _ _ (SAllS _ k s (spec_bind_all k)) ?_
    rintro _ ⟨x,rfl⟩
    exact h x

@[rocq_alias dimsum.core.spec_mod.spec_step_All_i]
instance spec_step_All_i (X : Type) (k : X → spec EV S void) (s : S) :
    SpecTStepI (Spec.bind (TAll X) k) s (fun G => G true none (fun G' => ∃ x, G' (k x) s)) where
  spec_tstepi_proof G h := by
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨rfl,hq⟩ := spec_step_inv_All (spec_step_rewrite (spec_bind_all k) hs)
    refine ⟨_,_,h,id,?_⟩
    rintro G' ⟨x,hg⟩
    obtain ⟨t,ht,hq'⟩ := hq x
    exact ⟨_,_,_,hq',spec_equiv_equiv.symm ht,hg⟩

@[rocq_alias dimsum.core.spec_mod.spec_step_Exist_s]
instance spec_step_Exist_s (X : Type) (k : X → spec EV S void) (s : S) :
    SpecTStepS (Spec.bind (TExist X) k) s none (fun G => ∃ x, G (k x) s) where
  spec_tsteps_proof G h := by
    obtain ⟨x,hx⟩ := h
    refine steps_spec_step_end _ _ _ _ _ (SExS _ k s x (spec_bind_exist k)) ?_
    rintro _ rfl
    exact hx

@[rocq_alias dimsum.core.spec_mod.spec_step_Exist_i]
instance spec_step_Exist_i (X : Type) (k : X → spec EV S void) (s : S) :
    SpecTStepI (Spec.bind (TExist X) k) s (fun G => ∀ x, G true none (fun G' => G' (k x) s)) where
  spec_tstepi_proof G h := by
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨rfl,x,t,ht,hq⟩ := spec_step_inv_Exist (spec_step_rewrite (spec_bind_exist k) hs)
    exact ⟨_,_,h x,id,fun _ hg => ⟨_,_,_,hq,spec_equiv_equiv.symm ht,hg⟩⟩

@[rocq_alias dimsum.core.spec_mod.spec_step_Get_s]
instance spec_step_Get_s (k : S → spec EV S void) (s : S) :
    SpecTStepS (Spec.bind TGet k) s none (fun G => G (k s) s) where
  spec_tsteps_proof G h := by
    exact steps_spec_step_end _ _ _ _ _ (SGetS _ k s (spec_bind_get k)) (by rintro _ rfl; exact h)

@[rocq_alias dimsum.core.spec_mod.spec_step_Get_i]
instance spec_step_Get_i (k : S → spec EV S void) (s : S) :
    SpecTStepI (Spec.bind TGet k) s (fun G => G true none (fun G' => G' (k s) s)) where
  spec_tstepi_proof G h := by
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨rfl,t,ht,hq⟩ := spec_step_inv_Get (spec_step_rewrite (spec_bind_get k) hs)
    exact ⟨_,_,h,id,fun _ hg => ⟨_,_,_,hq,spec_equiv_equiv.symm ht,hg⟩⟩

@[rocq_alias dimsum.core.spec_mod.spec_step_Put_s]
instance spec_step_Put_s (k : Unit → spec EV S void) (s s' : S) :
    SpecTStepS (Spec.bind (TPut s') k) s none (fun G => G (k ()) s') where
  spec_tsteps_proof G h := by
    exact steps_spec_step_end _ _ _ _ _ (SPutS _ (k ()) s s' (spec_bind_put s' k)) (by rintro _ rfl; exact h)

@[rocq_alias dimsum.core.spec_mod.spec_step_Put_i]
instance spec_step_Put_i (k : Unit → spec EV S void) (s s' : S) :
    SpecTStepI (Spec.bind (TPut s') k) s (fun G => G true none (fun G' => G' (k ()) s')) where
  spec_tstepi_proof G h := by
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨rfl,t,ht,hq⟩ := spec_step_inv_Put (spec_step_rewrite (spec_bind_put s' k) hs)
    exact ⟨_,_,h,id,fun _ hg => ⟨_,_,_,hq,spec_equiv_equiv.symm ht,hg⟩⟩

@[rocq_alias dimsum.core.spec_mod.spec_step_Ub_s]
instance spec_step_Ub_s (k : R → spec EV S void) (s : S) :
    SpecTStepS (Spec.bind TUb k) s none (fun _ => True) where
  spec_tsteps_proof G _ := by
    refine steps_spec_step_end _ _ _ _ _ (SAllS _ _ s (spec_bind_ub k)) ?_
    rintro _ ⟨x,_⟩
    nomatch x

@[rocq_alias dimsum.core.spec_mod.spec_step_Ub_end_s]
instance spec_step_Ub_end_s (s : S) : SpecTStepS (EV := EV) TUb s none (fun _ => True) where
  spec_tsteps_proof G _ := by
    rw [TUb]
    refine steps_spec_step_end _ _ _ _ _ (SAllS _ _ s (spec_equiv_equiv.refl _)) ?_
    rintro _ ⟨x,_⟩
    nomatch x

@[rocq_alias dimsum.core.spec_mod.spec_step_Nb_i]
instance spec_step_Nb_i (k : R → spec EV S void) (s : S) :
    SpecTStepI (Spec.bind TNb k) s (fun G => G true none (fun _ => True)) where
  spec_tstepi_proof G _ := by
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨_,x,_⟩ := spec_step_inv_Exist (spec_step_rewrite (spec_bind_nb k) hs)
    nomatch x

@[rocq_alias dimsum.core.spec_mod.spec_step_Nb_end_i]
instance spec_step_Nb_end_i (s : S) :
    SpecTStepI (EV := EV) TNb s (fun G => G true none (fun _ => True)) where
  spec_tstepi_proof G _ := by
    rw [TNb]
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨_,x,_⟩ := spec_step_inv_Exist hs
    nomatch x

@[rocq_alias dimsum.core.spec_mod.spec_step_Assume_s]
instance spec_step_Assume_s (P : Prop) (k : Unit → spec EV S void) (s : S) :
    SpecTStepS (Spec.bind (TAssume P) k) s none (fun G => P → G (k ()) s) where
  spec_tsteps_proof G h := by
    refine steps_spec_step_end _ _ _ _ _ (SAllS _ _ s (spec_bind_assume P k)) ?_
    rintro _ ⟨x,rfl⟩
    exact h x.down

@[rocq_alias dimsum.core.spec_mod.spec_step_Assume_i]
instance spec_step_Assume_i (P : Prop) (k : Unit → spec EV S void) (s : S) :
    SpecTStepI (Spec.bind (TAssume P) k) s (fun G => G true none (fun G' => P ∧ G' (k ()) s)) where
  spec_tstepi_proof G h := by
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨rfl,hq⟩ := spec_step_inv_All (spec_step_rewrite (spec_bind_assume P k) hs)
    refine ⟨_,_,h,id,?_⟩
    rintro G' ⟨hp,hg⟩
    obtain ⟨t,ht,hq'⟩ := hq ⟨hp⟩
    exact ⟨_,_,_,hq',spec_equiv_equiv.symm ht,hg⟩

@[rocq_alias dimsum.core.spec_mod.spec_step_Assert_s]
instance spec_step_Assert_s (P : Prop) (k : Unit → spec EV S void) (s : S) :
    SpecTStepS (Spec.bind (TAssert P) k) s none (fun G => P ∧ G (k ()) s) where
  spec_tsteps_proof G h := by
    refine steps_spec_step_end _ _ _ _ _ (SExS _ _ s (PLift.up h.1) (spec_bind_assert P k)) ?_
    rintro _ rfl
    exact h.2

@[rocq_alias dimsum.core.spec_mod.spec_step_Assert_i]
instance spec_step_Assert_i (P : Prop) (k : Unit → spec EV S void) (s : S) :
    SpecTStepI (Spec.bind (TAssert P) k) s (fun G => P → G true none (fun G' => G' (k ()) s)) where
  spec_tstepi_proof G h := by
    apply steps_impl_step_end
    intro κ Q hs
    obtain ⟨rfl,x,t,ht,hq⟩ := spec_step_inv_Exist (spec_step_rewrite (spec_bind_assert P k) hs)
    exact ⟨_,_,h x.down,id,fun _ hg => ⟨_,_,_,hq,spec_equiv_equiv.symm ht,hg⟩⟩

@[rocq_alias dimsum.core.spec_mod.spec_step_AssumeOpt_s]
instance spec_step_AssumeOpt_s (o : Option R) (k : R → spec EV S void) (s : S) :
    SpecTStepS (Spec.bind (TAssumeOpt o) k) s none (fun G => ∀ x, o = some x → G (k x) s) where
  spec_tsteps_proof G h := by
    cases o with
    | some x =>
      exact steps_spec_end _ _ _ fun t he => h x rfl t (spec_equiv_equiv.trans he (spec_bind_sgo (SRetF x) k))
    | none =>
      refine steps_spec_step_end _ _ _ _ _ (SAllS _ _ s (spec_bind_ub k)) ?_
      rintro _ ⟨x,_⟩
      nomatch x

@[rocq_alias dimsum.core.spec_mod.spec_step_AssumeOpt_i]
instance spec_step_AssumeOpt_i (o : Option R) (k : R → spec EV S void) (s : S) :
    SpecTStepI (Spec.bind (TAssumeOpt o) k) s
      (fun G => G false none (fun G' => ∃ x, o = some x ∧ G' (k x) s)) where
  spec_tstepi_proof G h := by
    cases o with
    | some x =>
      apply steps_impl_end
      refine ⟨_,_,h,id,?_⟩
      rintro G' ⟨_,he,hg⟩
      cases he
      exact ⟨_,_,_,rfl,spec_bind_sgo (SRetF x) k,hg⟩
    | none =>
      apply steps_impl_step_end
      intro κ Q hs
      obtain ⟨rfl,_⟩ := spec_step_inv_All (spec_step_rewrite (spec_bind_ub k) hs)
      refine ⟨_,_,h,fun _ => rfl,?_⟩
      rintro G' ⟨_,he,_⟩
      contradiction

@[rocq_alias dimsum.core.spec_mod.spec_step_AssertOpt_s]
instance spec_step_AssertOpt_s (o : Option R) (k : R → spec EV S void) (s : S) :
    SpecTStepS (Spec.bind (TAssertOpt o) k) s none (fun G => ∃ x, o = some x ∧ G (k x) s) where
  spec_tsteps_proof G h := by
    obtain ⟨x,rfl,hx⟩ := h
    exact steps_spec_end _ _ _ fun t he => hx t (spec_equiv_equiv.trans he (spec_bind_sgo (SRetF x) k))

@[rocq_alias dimsum.core.spec_mod.spec_step_AssertOpt_i]
instance spec_step_AssertOpt_i (o : Option R) (k : R → spec EV S void) (s : S) :
    SpecTStepI (Spec.bind (TAssertOpt o) k) s
      (fun G => ∀ x, o = some x → G false none (fun G' => G' (k x) s)) where
  spec_tstepi_proof G h := by
    cases o with
    | some x =>
      apply steps_impl_end
      exact ⟨_,_,h _ rfl,id,fun _ hg => ⟨_,_,_,rfl,spec_bind_sgo (SRetF x) k,hg⟩⟩
    | none =>
      apply steps_impl_step_end
      intro κ Q hs
      obtain ⟨_,x,_⟩ := spec_step_inv_Exist (spec_step_rewrite (spec_bind_nb k) hs)
      nomatch x

end Rules

theorem spec_rel_tsim_l {m : ModTrans EV} {n : Ordinal} {b : Bool} {p : Trace EV}
    {σ : SpecState EV S} {y : m.m_state} (h : σ ⪯{spec_trans EV S,m,n,b,p} y) :
    spec_rel (fun x => x ⪯{spec_trans EV S,m,n,b,p} y) σ := by
  intro t he
  exact (tsim_spec_l_proper EV S m n b (σ := (t,σ.2)) (τ := σ) ⟨he,rfl⟩ rfl rfl).mpr h

theorem spec_rel_tsim_r {m : ModTrans EV} {n : Ordinal} {b : Bool} {p : Trace EV}
    {x : m.m_state} {σ : SpecState EV S} (h : x ⪯{m,spec_trans EV S,n,b,p} σ) :
    spec_rel (fun y => x ⪯{m,spec_trans EV S,n,b,p} y) σ := by
  intro t he
  exact (tsim_spec_r_proper EV S m n b rfl rfl (σ := (t,σ.2)) (τ := σ) ⟨he,rfl⟩).mpr h

theorem chainSpec {x y z : spec EV S R}
    (h : x ≈ y) (k : y ≈ z) : x ≈ z := spec_equiv_equiv.trans h k

open Lean Elab Tactic in
scoped elab "clear_spec" : tactic => focus do
  if (← getMainTarget).headBeta.isAppOf ``spec_rel then
    evalTactic (← `(tactic| first
      | apply spec_rel_tsim_l
      | apply spec_rel_tsim_r
      | intro t ht))
  liftMetaTactic fun g => do
    return [← RelationHints.refresh g
      ⟨``HasEquiv.Equiv, ``spec_equiv, ``chainSpec, ``SpecEq.mk, none⟩ true]

namespace spec_test

@[rocq_alias dimsum.core.spec_mod.spec_test.test_spec]
protected def test_spec : spec Nat Nat void :=
  Spec.bind TGet fun s => Spec.bind (TPut (s+1)) fun _ =>
    Spec.bind
      (Spec.bind (Spec.bind TGet fun s => Spec.bind (TPut (s+1)) fun _ => TRet ())
        (fun _ => Spec.bind (TVis 1) (fun _ => TRet ())))
      (fun _ => TNb)

end spec_test

end DimSum
