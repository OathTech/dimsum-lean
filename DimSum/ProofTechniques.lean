/-
DimSum, dimsum/proof_techniques.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.HintMode
public import DimSum.Module
public import DimSum.TRefines
import DimSum.Axioms
public meta import Lean.Elab.Tactic.ElabTerm

/-! Proof techniques for tree refinement. -/

@[expose] public section

namespace DimSum

universe s e
variable {EV : Type e}

/-! ## Characteristic traces (8–40) -/

@[rocq_alias dimsum.core.proof_techniques.mod_to_trace]
def mod_to_trace (m : ModTrans.{max s e,e} EV) :
    Ordinal.{max s e} → m.m_state → Trace.{max s e,e} EV
  | oO, _ => tnb
  | oS n, σ => tall {x : Option EV × (m.m_state → Prop) // m.m_step σ x.1 x.2}
      (fun x => tapp (option_trace x.val.1)
        (tex (Subtype x.val.2) fun y => mod_to_trace m n y.val))
  | oChoice T f, σ => tall T fun i => mod_to_trace m (f i) σ

@[rocq_alias dimsum.core.proof_techniques.thas_trace_mod_to_trace]
theorem thas_trace_mod_to_trace (m : ModTrans.{max s e,e} EV) (n : Ordinal.{max s e})
    (σ : m.m_state) : σ ~{m, mod_to_trace m n σ}~>ₜ - := by
  induction n generalizing σ with
  | oO => exact TTraceEnd trivial (tnb_sub _)
  | oS n ih =>
    rw [mod_to_trace]
    apply thas_trace_all
    rintro ⟨⟨k,P⟩,hs⟩
    refine TTraceStep hs ?_ (subtrace.refl _)
    intro x hx
    exact thas_trace_ex (⟨x,hx⟩ : Subtype P) _ m x _ (ih x)
  | oChoice T f ih =>
    rw [mod_to_trace]
    exact thas_trace_all _ _ _ _ fun i => ih i σ

@[rocq_alias dimsum.core.proof_techniques.mod_to_trace_mono]
theorem mod_to_trace_mono (m : ModTrans.{max s e,e} EV) (n n' : Ordinal.{max s e})
    (σ : m.m_state) :
    n' ⊆ n → mod_to_trace m n σ ⊆ mod_to_trace m n' σ := by
  intro h
  induction h generalizing σ with
  | O => exact tnb_sub _
  | S_S h ih =>
    rw [mod_to_trace, mod_to_trace]
    apply tall_mono
    rintro ⟨⟨k,P⟩,hs⟩
    apply tapp_mono _ _ _ _ (subtrace.refl _)
    exact tex_mono _ _ _ fun y => ih y.val
  | choice_l _ ih =>
    rw [mod_to_trace]
    exact .all_r fun i => ih i σ
  | choice_r i _ ih =>
    rw [mod_to_trace]
    exact .all_l i (ih σ)

/-! ## Invariants (42–86) -/

@[rocq_alias dimsum.core.proof_techniques.inv_implies_trefines]
theorem inv_implies_trefines (m₁ m₂ : Module EV)
    (inv : m₁.m_trans.m_state → m₂.m_trans.m_state → Prop) :
    inv m₁.m_init m₂.m_init →
    (∀ i s P k, inv i s → m₁.m_trans.m_step i k P →
      s ~{m₂.m_trans, option_trace k}~>ₜ (fun y => ∃ x, P x ∧ inv x y)) →
    trefines m₁ m₂ := by
  rcases m₁ with ⟨mi,i⟩
  rcases m₂ with ⟨ms,s⟩
  intro hinit hstep
  dsimp only at inv hstep
  constructor
  intro xs ht
  change i ~{mi, xs}~>ₜ - at ht
  change inv i s at hinit
  change s ~{ms, xs}~>ₜ (fun _ => True)
  generalize (fun _ : mi.m_state => True) = post at ht
  induction ht generalizing s with
  | TTraceEnd _ he => exact TTraceEnd trivial he
  | @TTraceStep x P _ k _ ys hs _ he ih =>
    have h := hstep x s P k hinit hs
    refine thas_trace_mono _ _ (fun _ => True) _ _ ?_ he (fun _ => id)
    refine thas_trace_trans _ ys ms s _ _ h ?_
    rintro y ⟨z,hz,hv⟩
    exact ih z hz y hv
  | TTraceAll _ he ih =>
    refine thas_trace_mono _ _ (fun _ => True) _ _ ?_ he (fun _ => id)
    exact thas_trace_all _ ms s _ fun x => ih x s hinit

@[rocq_alias dimsum.core.proof_techniques.inv'_implies_trefines]
theorem inv'_implies_trefines (m₁ m₂ : Module.{s,e} EV)
    (inv : m₁.m_trans.m_state → m₂.m_trans.m_state → Trace.{s,e} EV → Prop) :
    (∀ xs, m₁.m_init ~{m₁.m_trans, xs}~>ₜ - → inv m₁.m_init m₂.m_init xs) →
    (∀ i s P k xs ys, inv i s xs → m₁.m_trans.m_step i k P → tapp (option_trace k) ys ⊆ xs →
      s ~{m₂.m_trans, option_trace k}~>ₜ (fun y => ∃ x, P x ∧ inv x y ys)) →
    (∀ i s xs T f, inv i s xs → tall T f ⊆ xs → ∀ a, inv i s (f a)) →
    trefines m₁ m₂ := by
  rcases m₁ with ⟨mi,i⟩
  rcases m₂ with ⟨ms,s⟩
  intro hinit hstep hall
  dsimp only at inv hstep hall
  constructor
  intro xs ht
  have hv := hinit xs ht
  clear hinit
  change i ~{mi, xs}~>ₜ - at ht
  change inv i s xs at hv
  change s ~{ms, xs}~>ₜ (fun _ => True)
  generalize (fun _ : mi.m_state => True) = post at ht
  induction ht generalizing s with
  | TTraceEnd _ he => exact TTraceEnd trivial he
  | @TTraceStep x P _ k xs ys hs _ he ih =>
    have h := hstep x s P k xs ys hv hs he
    refine thas_trace_mono _ _ (fun _ => True) _ _ ?_ he (fun _ => id)
    refine thas_trace_trans _ ys ms s _ _ h ?_
    rintro y ⟨z,hz,hv'⟩
    exact ih z hz y hv'
  | TTraceAll _ he ih =>
    refine thas_trace_mono _ _ (fun _ => True) _ _ ?_ he (fun _ => id)
    exact thas_trace_all _ ms s _ fun a => ih a s (hall _ _ _ _ _ hv he a)

/-! ## Ordinal-indexed weakest precondition (88–160) -/

-- Lean rejects nested Exists depending on local constructor arguments.
-- The two auxiliary inductives are precisely the two existential conjunctions.
mutual
  @[rocq_alias dimsum.core.proof_techniques.wp]
  inductive wp (m₁ m₂ : ModTrans.{s,e} EV) : Ordinal.{s} → m₁.m_state → m₂.m_state → Prop where
    | intro {i t n} :
        (∀ P κ n', oS n' ⊆ n → m₁.m_step i κ P → wp.Response m₁ m₂ t P κ n') →
        wp m₁ m₂ n i t

  inductive wp.Response (m₁ m₂ : ModTrans.{s,e} EV) :
      m₂.m_state → (m₁.m_state → Prop) → Option EV → Ordinal.{s} → Prop where
    | intro {t P κ n'} (Q : m₂.m_state → Prop) :
        t ~{m₂, option_trace κ}~>ₜ Q →
        (∀ y, Q y → wp.Next m₁ m₂ P n' y) → wp.Response m₁ m₂ t P κ n'

  inductive wp.Next (m₁ m₂ : ModTrans.{s,e} EV) :
      (m₁.m_state → Prop) → Ordinal.{s} → m₂.m_state → Prop where
    | intro {P : m₁.m_state → Prop} {n' y} (x : m₁.m_state) :
        P x → wp m₁ m₂ n' x y → wp.Next m₁ m₂ P n' y
end

theorem wp.Wp_step' {m₁ m₂ : ModTrans EV} {i : m₁.m_state} {t : m₂.m_state} {n : Ordinal} :
    (∀ P κ n', oS n' ⊆ n → m₁.m_step i κ P →
      ∃ Q, t ~{m₂, option_trace κ}~>ₜ Q ∧ ∀ y, Q y → ∃ x, P x ∧ wp m₁ m₂ n' x y) →
    wp m₁ m₂ n i t := by
  intro h
  constructor
  intro P κ n' ho hs
  obtain ⟨Q,ht,hq⟩ := h P κ n' ho hs
  refine ⟨Q,ht,?_⟩
  intro y hy
  obtain ⟨x,hx,hw⟩ := hq y hy
  exact ⟨x,hx,hw⟩

theorem wp.unfold {m₁ m₂ : ModTrans EV} {i : m₁.m_state} {t : m₂.m_state} {n : Ordinal} :
    wp m₁ m₂ n i t ↔
    ∀ P κ n', oS n' ⊆ n → m₁.m_step i κ P →
      ∃ Q, t ~{m₂, option_trace κ}~>ₜ Q ∧ ∀ y, Q y → ∃ x, P x ∧ wp m₁ m₂ n' x y := by
  refine ⟨?_,wp.Wp_step'⟩
  rintro ⟨h⟩ P κ n' ho hs
  obtain ⟨Q,ht,hq⟩ := h P κ n' ho hs
  refine ⟨Q,ht,?_⟩
  intro y hy
  obtain ⟨x,hx,hw⟩ := hq y hy
  exact ⟨x,hx,hw⟩

@[rocq_alias dimsum.core.proof_techniques.wp_ind]
theorem wp_ind (m₁ m₂ : ModTrans EV) (R : Ordinal → m₁.m_state → m₂.m_state → Prop)
    (step : ∀ i t n,
      (∀ P κ n', oS n' ⊆ n → m₁.m_step i κ P →
        ∃ Q, t ~{m₂, option_trace κ}~>ₜ Q ∧ ∀ y, Q y → ∃ x, P x ∧ wp m₁ m₂ n' x y) →
      R n i t) : ∀ n i t, wp m₁ m₂ n i t → R n i t :=
  fun n i t h => step i t n (wp.unfold.mp h)

attribute [rocq_alias dimsum.core.proof_techniques.Wp_step'] wp.Wp_step'
export wp (Wp_step')

@[rocq_alias dimsum.core.proof_techniques.Wp_step]
theorem Wp_step (m₁ m₂ : ModTrans EV) (i : m₁.m_state) (t : m₂.m_state) (n : Ordinal) :
    (∀ P n' κ, oS n' ⊆ n → m₁.m_step i κ P →
      t ~{m₂, option_trace κ}~>ₜ (fun y => ∃ x, P x ∧ wp m₁ m₂ n' x y)) →
    wp m₁ m₂ n i t :=
  fun h => Wp_step' fun P k n' ho hs => ⟨_,h P n' k ho hs,fun _ => id⟩

@[rocq_alias dimsum.core.proof_techniques.wp_mono]
theorem wp_mono (m₁ m₂ : ModTrans EV) (n₁ n₂ : Ordinal) (i : m₁.m_state) (t : m₂.m_state) :
    wp m₁ m₂ n₁ i t → n₂ ⊆ n₁ → wp m₁ m₂ n₂ i t := by
  intro hwp hle
  apply Wp_step'
  intro P k n' ho hs
  obtain ⟨Q,ht,hq⟩ := wp.unfold.mp hwp P k n' (o_le.trans ho hle) hs
  exact ⟨Q,ht,hq⟩

@[rocq_alias dimsum.core.proof_techniques.wp_implies_refines]
theorem wp_implies_refines (m₁ m₂ : Module EV) :
    (∀ n, wp m₁.m_trans m₂.m_trans n m₁.m_init m₂.m_init) → trefines m₁ m₂ := by
  rcases m₁ with ⟨mi,i⟩
  rcases m₂ with ⟨ms,t⟩
  intro hw
  constructor
  intro xs ht
  obtain ⟨n,hn⟩ := (thas_trace_n mi i xs (fun _ => True)).mp ht
  have hwp : wp mi ms n i t := hw n
  clear ht hw
  change t ~{ms, xs}~>ₜ (fun _ => True)
  generalize (fun _ : mi.m_state => True) = post at hn
  induction hn generalizing t with
  | TNTraceEnd _ he => exact TTraceEnd trivial he
  | @TNTraceStep P f i _ k _ ys _ hs _ ho he ih =>
    obtain ⟨Q,hq,hc⟩ := wp.unfold.mp hwp P k _ ho hs
    refine thas_trace_mono' _ _ _ _ (thas_trace_trans _ ys ms t Q _ hq ?_) he
    intro y hy
    obtain ⟨x,hx,hw'⟩ := hc y hy
    exact ih x hx y (wp_mono mi ms _ _ x y hw' (.choice_r ⟨x,hx⟩ (o_le.refl _)))
  | TNTraceAll _ he ho ih =>
    refine thas_trace_mono' _ _ _ _ (thas_trace_all _ ms t _ ?_) he
    exact fun x => ih x t (wp_mono mi ms _ _ _ t hwp
      (o_le.trans (.choice_r x (o_le.refl _)) ho))

@[rocq_alias dimsum.core.proof_techniques.wp_complete]
theorem wp_complete (m₁ m₂ : Module.{max s e,e} EV) :
    trefines m₁ m₂ → ∀ n, wp m₁.m_trans m₂.m_trans n m₁.m_init m₂.m_init := by
  rcases m₁ with ⟨mi,i⟩
  rcases m₂ with ⟨ms,t⟩
  rintro ⟨href⟩ n
  have ht := href (mod_to_trace mi n i) (thas_trace_mod_to_trace mi n i)
  refine o_lt_ind (fun n => ∀ i t, t ~{ms, mod_to_trace mi n i}~>ₜ - → wp mi ms n i t)
    ?_ n i t ht
  intro n ih i t ht
  apply Wp_step
  intro P n' k hsub hs
  have ht' := thas_trace_mono _ _ _ (fun _ => True) _ ht
    (mod_to_trace_mono mi n (oS n') i hsub) (fun _ => id)
  rw [mod_to_trace] at ht'
  have ha := thas_trace_all_inv _ _ ms t _ ht' ⟨(k,P),hs⟩
  have hp := thas_trace_app_inv (option_trace k)
    (tex (Subtype P) fun x => mod_to_trace mi n' x.val) ms t _ ha
  rw [← tapp_tnil_r (option_trace k)]
  refine thas_trace_trans _ _ _ _ _ _ hp ?_
  intro y hy
  have he := thas_trace_ex_inv _ _ ms y _ hy
  refine thas_trace_mono _ _ _ _ _ he .nil ?_
  rintro z ⟨⟨x,hx⟩,hz⟩
  exact ⟨x,hx,ih n' hsub x z hz⟩

/-! ## Coinductive simulation (163–277) -/

def simF (m₁ m₂ : ModTrans EV) (R : m₁.m_state → m₂.m_state → Prop)
    (i : m₁.m_state) (t : m₂.m_state) : Prop :=
  ∀ P κ, m₁.m_step i κ P →
    ∃ Q, t ~{m₂, option_trace κ}~>ₜ Q ∧ ∀ y, Q y → ∃ x, P x ∧ R x y

coinductive sim (m₁ m₂ : ModTrans.{s,e} EV) : m₁.m_state → m₂.m_state → Prop where
  | sim_step {i t} :
      (∀ P κ, m₁.m_step i κ P →
        ∃ Q, t ~{m₂, option_trace κ}~>ₜ Q ∧ ∀ y, Q y → ∃ x, P x ∧ sim m₁ m₂ x y) →
      sim m₁ m₂ i t

attribute [rocq_alias dimsum.core.proof_techniques.sim] sim
attribute [rocq_alias dimsum.core.proof_techniques.sim_step] sim.sim_step
export sim (sim_step)

theorem sim.unfold {m₁ m₂ : ModTrans EV} {i : m₁.m_state} {t : m₂.m_state} :
    sim m₁ m₂ i t ↔ simF m₁ m₂ (sim m₁ m₂) i t :=
  iff_of_eq (congrFun (congrFun (sim.eq_1 m₁ m₂) i) t)

@[rocq_alias dimsum.core.proof_techniques.sim_wp]
theorem sim_wp (m₁ m₂ : ModTrans EV) (i : m₁.m_state) (t : m₂.m_state) :
    sim m₁ m₂ i t → ∀ n, wp m₁ m₂ n i t := by
  intro hsim n
  induction n generalizing i t with
  | oO =>
    apply Wp_step'
    intro _ _ n' ho
    exact False.elim (o_not_le_S n' (o_le.trans ho .O))
  | oS n ih =>
    apply Wp_step'
    intro P k n' ho hs
    obtain ⟨Q,ht,hq⟩ := sim.unfold.mp hsim P k hs
    refine ⟨Q,ht,?_⟩
    intro y hy
    obtain ⟨x,hx,h⟩ := hq y hy
    cases ho with | S_S he => exact ⟨x,hx,wp_mono m₁ m₂ n n' x y (ih x y h) he⟩
  | oChoice T f ih =>
    apply Wp_step'
    intro P k n' ho hs
    obtain ⟨Q,ht,hq⟩ := sim.unfold.mp hsim P k hs
    refine ⟨Q,ht,?_⟩
    intro y hy
    obtain ⟨x,hx,h⟩ := hq y hy
    obtain ⟨a,ha⟩ := o_le_choice_inv n' T f ho
    exact ⟨x,hx,wp_mono m₁ m₂ _ n' x y (ih a x y h) (o_le.trans (o_le_S _) ha)⟩

@[rocq_alias dimsum.core.proof_techniques.existential_property]
theorem existential_property {X : Type s} (P : Ordinal.{s} → X → Prop) :
    (∀ n, ∃ x, P n x) →
    (∀ n n' x, P n x → n' ⊆ n → P n' x) →
    ∃ x, ∀ n, P n x := by
  intro hp hdown
  rcases AxClassic (∃ x, ∀ n, P n x) with h | hnex
  · exact h
  have hnp : ∀ x, ∃ n, ¬P n x := by
    intro x
    rcases AxClassic (∃ n, ¬P n x) with h | hn
    · exact h
    · exact False.elim (hnex ⟨x,fun n => (AxClassic _).resolve_right fun h => hn ⟨n,h⟩⟩)
  obtain ⟨f,hf⟩ := AxChoice _ _ _ hnp
  let sup := oChoice X f
  have hsup : ∀ x, ¬P sup x :=
    fun x h => hf x (hdown sup (f x) x h (.choice_r x (o_le.refl _)))
  obtain ⟨x,hx⟩ := hp sup
  exact False.elim (hsup x hx)

@[rocq_alias dimsum.core.proof_techniques.forall_forall]
theorem forall_forall {X Y : Sort _} (P : X → Y → Prop) :
    (∀ x y, P x y) → ∀ y x, P x y :=
  fun h y x => h x y

@[rocq_alias dimsum.core.proof_techniques.wp_sim_inner]
theorem wp_sim_inner (m₁ m₂ : ModTrans EV) (i : m₁.m_state) (t : m₂.m_state) :
    (∀ n, wp m₁ m₂ n i t) →
    ∀ P κ, m₁.m_step i κ P →
      ∃ Q, t ~{m₂, option_trace κ}~>ₜ Q ∧
        ∀ y, Q y → ∃ x, P x ∧ ∀ n, wp m₁ m₂ n x y := by
  intro hw P k hs
  have hnext : ∀ n n', oS n' ⊆ n →
      ∃ Q, t ~{m₂, option_trace k}~>ₜ Q ∧ ∀ y, Q y → ∃ x, P x ∧ wp m₁ m₂ n' x y :=
    fun n n' ho => wp.unfold.mp (hw n) P k n' ho hs
  have hw' := fun n => hnext (oS n) n (o_le.refl _)
  obtain ⟨Q,hq⟩ := existential_property _ hw' (by
    rintro n n' Q ⟨ht,hp⟩ ho
    refine ⟨ht,?_⟩
    intro y hy
    obtain ⟨x,hx,h⟩ := hp y hy
    exact ⟨x,hx,wp_mono m₁ m₂ n n' x y h ho⟩)
  obtain ⟨ht,hcont⟩ := forall_and.mp hq
  refine ⟨Q,ht oO,?_⟩
  intro y hy
  have hcont' := forall_forall _ hcont y
  have hp := forall_forall _ hcont' hy
  obtain ⟨x,hx⟩ := existential_property _ hp (by
    rintro n n' x ⟨h,hwp⟩ ho
    exact ⟨h,wp_mono m₁ m₂ n n' x y hwp ho⟩)
  obtain ⟨hx',hwx⟩ := forall_and.mp hx
  exact ⟨x,hx' oO,hwx⟩

@[rocq_alias dimsum.core.proof_techniques.wp_sim]
theorem wp_sim (m₁ m₂ : ModTrans EV) (i : m₁.m_state) (t : m₂.m_state) :
    (∀ n, wp m₁ m₂ n i t) → sim m₁ m₂ i t := by
  refine sim.coinduct m₁ m₂ (fun x y => ∀ n, wp m₁ m₂ n x y) ?_ i t
  intro x y hw P k hs
  obtain ⟨Q,ht,hq⟩ := wp_sim_inner m₁ m₂ x y hw P k hs
  exact ⟨Q,ht,hq⟩

@[rocq_alias dimsum.core.proof_techniques.sim_wp_iff]
theorem sim_wp_iff (m₁ m₂ : ModTrans EV) (i : m₁.m_state) (t : m₂.m_state) :
    (∀ n, wp m₁ m₂ n i t) ↔ sim m₁ m₂ i t :=
  ⟨wp_sim m₁ m₂ i t, sim_wp m₁ m₂ i t⟩

@[rocq_alias dimsum.core.proof_techniques.sim_trefines]
theorem sim_trefines (m₁ m₂ : Module.{max s e,e} EV) :
    sim m₁.m_trans m₂.m_trans m₁.m_init m₂.m_init ↔ trefines m₁ m₂ := by
  rw [← sim_wp_iff]
  exact ⟨wp_implies_refines m₁ m₂, wp_complete m₁ m₂⟩

/-! ## Bounded trace simulation (279–330) -/

@[rocq_alias dimsum.core.proof_techniques.tsim]
def tsim (n : Ordinal.{s}) (b : Bool) (mi ms : ModTrans.{s,e} EV)
    (i : mi.m_state) (pending : Trace.{s,e} EV) (t : ms.m_state) : Prop :=
  ∀ xs n', oS? b n' ⊆ n → i ~{mi, xs, n'}~>ₜ - → t ~{ms, tapp pending xs}~>ₜ -

scoped notation:40 i:41 " ⪯{" mi ", " ms ", " n ", " b ", " pending "} " t:41 =>
  tsim n b mi ms i pending t
scoped notation:40 i:41 " ⪯{" mi ", " ms ", " n ", " b "} " t:41 =>
  tsim n b mi ms i tnil t

@[rocq_alias dimsum.core.proof_techniques.tsim_implies_trefines]
theorem tsim_implies_trefines (mi ms : Module EV) :
    (∀ n, mi.m_init ⪯{mi.m_trans, ms.m_trans, n, false} ms.m_init) → trefines mi ms := by
  intro hsim
  constructor
  intro xs ht
  obtain ⟨n,hn⟩ := (thas_trace_n _ _ _ _).mp ht
  exact hsim n xs n (o_le.refl _) hn

@[rocq_alias dimsum.core.proof_techniques.trefines_implies_tsim]
theorem trefines_implies_tsim (mi ms : ModTrans EV) (i : mi.m_state) (t : ms.m_state)
    (n : Ordinal) (b : Bool) :
    trefines ⟨mi,i⟩ ⟨ms,t⟩ → i ⪯{mi, ms, n, b} t :=
  fun h xs n' _ ht => h.tref_subset xs (thas_trace_n_2 mi i xs _ n' ht)

section Remember
variable {A : Type _} {mi ms : ModTrans.{s,e} EV}

@[rocq_alias dimsum.core.proof_techniques.tsim_mono_to_true]
theorem tsim_mono_to_true (i : mi.m_state) (t : ms.m_state) (n n' : Ordinal)
    (xs : Trace EV) (b : Bool) :
    i ⪯{mi, ms, n', true, xs} t → oS n ⊆ n' → i ⪯{mi, ms, n, b, xs} t :=
  fun hsim hn ys m hm => hsim ys m
    (o_le.trans (.S_S (o_le.trans (o_le_S_maybe m b) hm)) hn)

@[rocq_alias dimsum.core.proof_techniques.tsim_mono_to_tiS]
theorem tsim_mono_to_tiS (i : mi.m_state) (t : ms.m_state) (n : Ordinal) (xs : Trace EV) :
    (∀ n', oS n' ⊆ n → i ⪯{mi, ms, n', false, xs} t) → i ⪯{mi, ms, n, true, xs} t :=
  fun hsim ys m hm => hsim m hm ys m (o_le.refl _)

@[rocq_alias dimsum.core.proof_techniques.tsim_mono]
theorem tsim_mono (i : mi.m_state) (t : ms.m_state) (b : Bool) (n n' : Ordinal) (xs : Trace EV) :
    i ⪯{mi, ms, n', b, xs} t → n ⊆ n' → i ⪯{mi, ms, n, b, xs} t :=
  fun hsim hn ys m hm => hsim ys m (o_le.trans hm hn)

@[rocq_alias dimsum.core.proof_techniques.tsim_mono_b]
theorem tsim_mono_b (i : mi.m_state) (t : ms.m_state) (n : Ordinal) (xs : Trace EV) (b : Bool) :
    i ⪯{mi, ms, n, b, xs} t → i ⪯{mi, ms, n, true, xs} t := by
  intro hsim ys m hm
  apply hsim ys m
  cases b
  · exact o_lt_impl_le _ _ hm
  · exact hm

@[rocq_alias dimsum.core.proof_techniques.tsim_mono_b_false]
theorem tsim_mono_b_false (i : mi.m_state) (t : ms.m_state) (n : Ordinal) (xs : Trace EV)
    (b : Bool) :
    i ⪯{mi, ms, n, false, xs} t → i ⪯{mi, ms, n, b, xs} t := by
  intro hsim ys m hm
  apply hsim ys m
  cases b
  · exact hm
  · exact o_lt_impl_le _ _ hm

@[rocq_alias dimsum.core.proof_techniques.Plater]
def Plater (P : Bool → Prop) : Prop := P true → P false

/-! ## Remembering states and the call stack (332–463) -/

@[rocq_alias dimsum.core.proof_techniques.tsim_remember']
theorem tsim_remember' (P : Ordinal.{s} → mi.m_state → ms.m_state → Prop)
    (i : mi.m_state) (t : ms.m_state) (b : Bool) (n : Ordinal) :
    (∀ n', oS? b n' ⊆ n → P n' i t) →
    (∀ n', oS? b n' ⊆ n →
      (∀ m x y, m ⊆ n' → (∀ k, oS k ⊆ m → P k x y) → x ⪯{mi, ms, m, true} y) →
      ∀ x y, P n' x y → x ⪯{mi, ms, n', false} y) →
    i ⪯{mi, ms, n, b} t := by
  intro hp hsim xs n' hn ht
  refine o_lt_ind (fun m => ∀ xs x y, oS? b m ⊆ n → P m x y →
    x ~{mi, xs, m}~>ₜ - → y ~{ms, xs}~>ₜ -) ?_ n' xs i t hn (hp n' hn) ht
  intro m ih xs x y hm hp ht
  refine hsim m hm ?_ x y hp xs m (o_le.refl _) ht
  intro k i t hk hp' ys j hj hy
  have hjm := o_le.trans hj hk
  exact ih j hjm ys i t
    (o_le.trans (oS_maybe_mono j m b b id (o_le.trans (o_le_S _) hjm)) hm)
    (hp' j hj) hy

@[rocq_alias dimsum.core.proof_techniques.tsim_remember]
theorem tsim_remember (P : Ordinal.{s} → mi.m_state → ms.m_state → Prop)
    (i : mi.m_state) (t : ms.m_state) (b : Bool) (n : Ordinal) :
    P n i t →
    (∀ n n' x y, oS? b n' ⊆ n → P n x y → P n' x y) →
    (∀ n', oS? b n' ⊆ n →
      (∀ m x y, m ⊆ n' → P m x y → x ⪯{mi, ms, m, true} y) →
      ∀ x y, P n' x y → x ⪯{mi, ms, n', false} y) →
    i ⪯{mi, ms, n, b} t := by
  intro hp hmono hsim
  refine tsim_remember' P i t b n (fun m hm => hmono n m i t hm hp) ?_
  intro m hm hrec x y h
  refine hsim m hm ?_ x y h
  intro k i t hk ht
  refine hrec k i t hk ?_
  intro j hj
  exact hmono k j i t (o_le.trans (oS_maybe_mono j j b true (fun _ => rfl) (o_le.refl _)) hj) ht

@[rocq_alias dimsum.core.proof_techniques.tsim_remember_all]
theorem tsim_remember_all (i : A → mi.m_state) (t : A → ms.m_state)
    (b : Bool) (n : Ordinal) :
    (∀ n', oS? b n' ⊆ n → Plater (fun b' => ∀ x, i x ⪯{mi, ms, n', b'} t x)) →
    ∀ x, i x ⪯{mi, ms, n, b} t x := by
  intro hsim x
  refine tsim_remember (fun _ i' t' => ∃ a, i' = i a ∧ t' = t a) _ _ _ _ ⟨x,rfl,rfl⟩
    (fun _ _ _ _ _ => id) ?_
  rintro m hm hrec _ _ ⟨a,rfl,rfl⟩
  exact hsim m hm (fun y => hrec m _ _ (o_le.refl _) ⟨y,rfl,rfl⟩) a

end Remember

@[rocq_alias dimsum.core.proof_techniques.tsim_remember_call_stack]
inductive tsim_remember_call_stack (n : Ordinal.{s}) (mi ms : ModTrans.{s,e} EV)
    (R : Nat → Bool → mi.m_state × ms.m_state → mi.m_state × ms.m_state → Prop)
    (RR : mi.m_state → ms.m_state → mi.m_state → ms.m_state → Prop) :
    Nat → mi.m_state → ms.m_state → Prop where
  | IPSNil {i t} : tsim_remember_call_stack n mi ms R RR 0 i t
  | IPSStep {d i₀ t₀ i₁ t₁} :
      tsim_remember_call_stack n mi ms R RR d i₀ t₀ →
      (∀ i₂ t₂ i₃ t₃, R (d+1) true (i₁,t₁) (i₂,t₂) → RR i₂ t₂ i₃ t₃ →
        i₃ ⪯{mi, ms, n, true} t₃) →
      tsim_remember_call_stack n mi ms R RR (d+1) i₁ t₁

attribute [rocq_alias dimsum.core.proof_techniques.IPSNil] tsim_remember_call_stack.IPSNil
attribute [rocq_alias dimsum.core.proof_techniques.IPSStep] tsim_remember_call_stack.IPSStep
export tsim_remember_call_stack (IPSNil IPSStep)

@[rocq_alias dimsum.core.proof_techniques.tsim_remember_call_stack_mono]
theorem tsim_remember_call_stack_mono (EV : Type e) (mi ms : ModTrans.{s,e} EV)
    (n n' : Ordinal)
    (R : Nat → Bool → mi.m_state × ms.m_state → mi.m_state × ms.m_state → Prop)
    (RR : mi.m_state → ms.m_state → mi.m_state → ms.m_state → Prop)
    (d : Nat) (i : mi.m_state) (t : ms.m_state) :
    tsim_remember_call_stack n mi ms R RR d i t → n' ⊆ n →
    tsim_remember_call_stack n' mi ms R RR d i t := by
  intro hs
  induction hs generalizing n' with
  | IPSNil => exact fun _ => IPSNil
  | IPSStep _ hsim ih =>
    intro hn
    exact IPSStep (ih n' hn) fun x y z w hr hrr =>
      tsim_mono z w true n' n tnil (hsim x y z w hr hrr) hn

@[rocq_alias dimsum.core.proof_techniques.tsim_remember_call_stack_mono_R]
theorem tsim_remember_call_stack_mono_R (EV : Type e) (mi ms : ModTrans.{s,e} EV)
    (n : Ordinal)
    (R : Nat → Bool → mi.m_state × ms.m_state → mi.m_state × ms.m_state → Prop)
    (RR : mi.m_state → ms.m_state → mi.m_state → ms.m_state → Prop)
    (i : mi.m_state) (t : ms.m_state) (i' : mi.m_state) (t' : ms.m_state) (d : Nat)
    [tr : Trans (R d true) (R d true) (R d true)] :
    tsim_remember_call_stack n mi ms R RR d i t →
    R d true (i,t) (i',t') →
    tsim_remember_call_stack n mi ms R RR d i' t' := by
  intro hs
  induction hs generalizing i' t' tr with
  | IPSNil => exact fun _ => IPSNil
  | IPSStep h hc _ =>
    intro hr
    exact IPSStep h fun x y z w hr' hrr => hc x y z w (Trans.trans hr hr') hrr

@[rocq_alias dimsum.core.proof_techniques.tsim_remember_call]
theorem tsim_remember_call (mi ms : ModTrans.{s,e} EV)
    (R : Nat → Bool → mi.m_state × ms.m_state → mi.m_state × ms.m_state → Prop)
    [∀ d b, Trans (R d b) (R d b) (R d b)] (i₀ : mi.m_state) (t₀ : ms.m_state)
    (RR : mi.m_state → ms.m_state → mi.m_state → ms.m_state → Prop)
    (b : Bool) (n₀ : Ordinal) :
    (∀ d i t i' t', R d true (i,t) (i',t') → R d false (i,t) (i',t')) →
    R 0 false (i₀,t₀) (i₀,t₀) →
    (∀ n i₁ t₁ d, oS? b n ⊆ n₀ → R d false (i₀,t₀) (i₁,t₁) →
      (∀ n' i₂ t₂, n' ⊆ n → R d true (i₁,t₁) (i₂,t₂) → i₂ ⪯{mi, ms, n', true} t₂) →
      (∀ n' i₂ t₂, n' ⊆ n → R (d+1) false (i₀,t₀) (i₂,t₂) →
        (∀ i₃ t₃ i₄ t₄, R (d+1) true (i₂,t₂) (i₃,t₃) → RR i₃ t₃ i₄ t₄ →
          i₄ ⪯{mi, ms, n', true} t₄) →
        i₂ ⪯{mi, ms, n', true} t₂) →
      (∀ n' i₂ t₂, n' ⊆ n → d ≠ 0 → R d true (i₁,t₁) (i₁,t₁) → RR i₁ t₁ i₂ t₂ →
        i₂ ⪯{mi, ms, n', true} t₂) →
      i₁ ⪯{mi, ms, n, false} t₁) →
    i₀ ⪯{mi, ms, n₀, b} t₀ := by
  intro hr hinit hcall
  refine tsim_remember (fun n i t => ∃ d, R d false (i₀,t₀) (i,t) ∧
    tsim_remember_call_stack n mi ms R RR d i t) i₀ t₀ b n₀ ⟨0,hinit,IPSNil⟩ ?_ ?_
  · rintro n m i t hn ⟨d,hd,hs⟩
    exact ⟨d,hd,tsim_remember_call_stack_mono EV mi ms n m R RR d i t hs
      (o_le.trans (o_le_S_maybe m b) hn)⟩
  rintro n hn hloop i t ⟨d,hd,hs⟩
  refine hcall n i t d hn hd ?_ ?_ ?_
  · intro m x y hm hxy
    have hs' := tsim_remember_call_stack_mono_R EV mi ms n R RR i t x y d hs hxy
    exact hloop m x y hm ⟨d,Trans.trans hd (hr d i t x y hxy),
      tsim_remember_call_stack_mono EV mi ms n m R RR d x y hs' hm⟩
  · intro m x y hm hxy hret
    exact hloop m x y hm ⟨d+1,hxy,
      IPSStep (tsim_remember_call_stack_mono EV mi ms n m R RR d i t hs hm) hret⟩
  · intro m x y hm hd' he hret
    cases hs with
    | IPSNil => exact False.elim (hd' rfl)
    | IPSStep _ hc => exact tsim_mono x y true m n tnil (hc i t x y he hret) hm

section Step
variable {mi ms : ModTrans.{s,e} EV}

@[rocq_alias dimsum.core.proof_techniques.tsim_step_l]
theorem tsim_step_l (i : mi.m_state) (t : ms.m_state) (n : Ordinal) (b : Bool) :
    (∀ κ P, mi.m_step i κ P → ∃ x, P x ∧ x ⪯{mi, ms, n, true, option_trace κ} t) →
    i ⪯{mi, ms, n, b} t := by
  intro hsim xs n' hn ht
  refine thas_trace_under_tall ms xs xs _ _ t (tnhas_trace_inv mi xs _ i n' ht)
    (subtrace.refl _) ?_
  rintro ys (⟨he,_⟩ | ⟨k,zs,P,f,hs,hp,he,ho⟩)
  · exact TTraceEnd trivial he
  obtain ⟨x,hx,h⟩ := hsim k P hs
  refine thas_trace_mono' _ _ _ _ (h zs _ ?_ (hp x hx)) he
  have hle : oS (f ⟨x,hx⟩) ⊆ n' :=
    o_le.trans (.S_S (.choice_r ⟨x,hx⟩ (o_le.refl _))) ho
  cases b
  · exact o_le.trans hle hn
  · exact o_le.trans (.S_S (o_lt_impl_le _ _ hle)) hn

@[rocq_alias dimsum.core.proof_techniques.tsim_step_r]
theorem tsim_step_r (i : mi.m_state) (t : ms.m_state) (n : Ordinal) (b : Bool)
    (xs ys zs : Trace EV) :
    xs = tapp ys zs →
    t ~{ms, ys}~>ₜ (fun y => i ⪯{mi, ms, n, b, zs} y) →
    i ⪯{mi, ms, n, b, xs} t := by
  rintro rfl hsim ws n' hn ht
  rw [← tapp_assoc]
  exact thas_trace_trans _ _ _ _ _ _ hsim fun _ h => h ws n' hn ht

end Step

/-! ## Step classes and proof rules (490–616) -/

@[rocq_alias dimsum.core.proof_techniques.TStepI]
class TStepI (mi : ModTrans EV) (i : mi.m_state)
    (P : semiOutParam ((Bool → Option EV → ((mi.m_state → Prop) → Prop) → Prop) → Prop)) : Prop where
  tstepi_proof (G : Bool → Option EV → ((mi.m_state → Prop) → Prop) → Prop) :
    P G → i -{mi}-> (fun b κ Q => ∃ b' P', G b' κ P' ∧ (b' → b) ∧
      ∀ G', P' G' → ∃ x, Q x ∧ G' x)

attribute [rocq_alias dimsum.core.proof_techniques.Build_TStepI] TStepI.mk
attribute [rocq_alias dimsum.core.proof_techniques.tstepi_proof] TStepI.tstepi_proof
export TStepI (tstepi_proof)

@[rocq_alias dimsum.core.proof_techniques.tsim_tstep_i]
theorem tsim_tstep_i (mi : ModTrans EV) (i : mi.m_state) (P) [h : TStepI mi i P]
    (ms : ModTrans EV) (t : ms.m_state) (n : Ordinal) (b : Bool) :
    P (fun b' κ Q => Q (fun x => x ⪯{mi, ms, n, b' || b, option_trace κ} t)) →
    i ⪯{mi, ms, n, b} t := by
  intro hp xs m hn hi
  have hd := steps_impl_elim_n mi xs _ i m (h.tstepi_proof _ hp) hi
  refine thas_trace_under_tall ms xs xs _ _ t hd (subtrace.refl _) ?_
  rintro ys (he | ⟨a,k,zs,Q,j,⟨b',P',hg,hb,hg'⟩,he,ho,hq⟩)
  · exact TTraceEnd trivial he
  obtain ⟨x,hx,hs⟩ := hg' _ hg
  refine thas_trace_mono' _ _ _ _ (hs zs j ?_ (hq x hx)) he
  rw [Bool.or_comm]
  exact o_le.trans (oS_maybe_orb j b b') (o_le.trans
    (oS_maybe_mono _ _ b b id (o_le.trans (oS_maybe_mono j j b' a hb (o_le.refl _)) ho)) hn)

@[rocq_alias dimsum.core.proof_techniques.tsim_tstep_both]
theorem tsim_tstep_both (mi : ModTrans EV) (i : mi.m_state) (P) [h : TStepI mi i P]
    (ms : ModTrans EV) (t : ms.m_state) (n : Ordinal) (b : Bool) :
    P (fun b' κ Q => t ~{ms, option_trace κ}~>ₜ
      (fun y => Q (fun x => x ⪯{mi, ms, n, b' || b, tnil} y))) →
    i ⪯{mi, ms, n, b} t := by
  intro hp xs m hn hi
  have hd := steps_impl_elim_n mi xs _ i m (h.tstepi_proof _ hp) hi
  refine thas_trace_under_tall ms xs xs _ _ t hd (subtrace.refl _) ?_
  rintro ys (he | ⟨a,k,zs,Q,j,⟨b',P',hg,hb,hg'⟩,he,ho,hq⟩)
  · exact TTraceEnd trivial he
  refine thas_trace_mono' _ _ _ _ (thas_trace_trans _ zs ms t _ _ hg ?_) he
  intro y hy
  obtain ⟨x,hx,hs⟩ := hg' _ hy
  refine hs zs j ?_ (hq x hx)
  rw [Bool.or_comm]
  exact o_le.trans (oS_maybe_orb j b b') (o_le.trans
    (oS_maybe_mono _ _ b b id (o_le.trans (oS_maybe_mono j j b' a hb (o_le.refl _)) ho)) hn)

@[rocq_alias dimsum.core.proof_techniques.TStepS]
class TStepS (ms : ModTrans EV) (t : ms.m_state)
    (P : semiOutParam ((Option EV → ((ms.m_state → Prop) → Prop) → Prop) → Prop)) : Prop where
  tsteps_proof (G : Option EV → ((ms.m_state → Prop) → Prop) → Prop) :
    P G → ∃ κ P', G κ P' ∧ ∀ G', P' G' → t -{ms, κ}->ₛ G'

attribute [rocq_alias dimsum.core.proof_techniques.Build_TStepS] TStepS.mk
attribute [rocq_alias dimsum.core.proof_techniques.tsteps_proof] TStepS.tsteps_proof
export TStepS (tsteps_proof)

@[rocq_alias dimsum.core.proof_techniques.tsim_tstep_s]
theorem tsim_tstep_s (ms : ModTrans EV) (t : ms.m_state) (xs : Trace EV) (P)
    [h : TStepS ms t P] (mi : ModTrans EV) (i : mi.m_state) (n : Ordinal) (b : Bool) :
    P (fun κ Q => match κ with
      | some e => match xs with
        | tcons e' ys => e = e' ∧ Q (fun y => i ⪯{mi, ms, n, b, ys} y)
        | _ => False
      | none => Q (fun y => i ⪯{mi, ms, n, b, xs} y)) →
    i ⪯{mi, ms, n, b, xs} t := by
  intro hp
  obtain ⟨k,Q,hq,hg⟩ := h.tsteps_proof _ hp
  intro zs m hn ht
  cases k with
  | some e =>
    cases xs with
    | tcons e' ys =>
      obtain ⟨rfl,hq⟩ := hq
      have hs := steps_spec_has_trace' ms (some e) t _ (hg _ hq)
      exact thas_trace_trans (tcons e tnil) (tapp ys zs) ms t _ _ hs fun _ h => h zs m hn ht
    | _ => exact False.elim hq
  | none =>
    have hs := steps_spec_has_trace' ms none t _ (hg _ hq)
    exact thas_trace_trans tnil (tapp xs zs) ms t _ _ hs fun _ h => h zs m hn ht

@[rocq_alias dimsum.core.proof_techniques.thas_trace_tstep_s]
theorem thas_trace_tstep_s (m : ModTrans EV) (σ : m.m_state) (xs : Trace EV)
    (Pσ : m.m_state → Prop) {P} [h : TStepS m σ P] :
    P (fun κ Q => match κ with
      | some e => ∃ ys, tcons e ys ⊆ xs ∧ Q (fun y => y ~{m, ys}~>ₜ Pσ)
      | none => Q (fun y => y ~{m, xs}~>ₜ Pσ)) →
    σ ~{m, xs}~>ₜ Pσ := by
  intro hp
  obtain ⟨k,Q,hq,hg⟩ := h.tsteps_proof _ hp
  cases k with
  | some e =>
    obtain ⟨ys,he,hq⟩ := hq
    have hs := steps_spec_has_trace' m (some e) σ _ (hg _ hq)
    exact thas_trace_mono' _ _ _ _ (thas_trace_trans (tcons e tnil) ys m σ _ _ hs (fun _ => id)) he
  | none =>
    have hs := steps_spec_has_trace' m none σ _ (hg _ hq)
    exact thas_trace_trans tnil xs m σ _ _ hs fun _ => id

@[rocq_alias dimsum.core.proof_techniques.steps_spec_tstep_s]
theorem steps_spec_tstep_s (m : ModTrans EV) (σ : m.m_state) (κ : Option EV)
    (Pσ : m.m_state → Prop) {P} [h : TStepS m σ P] :
    P (fun κ' Q => κ = κ' ∧ Q Pσ) → σ -{m, κ}->ₛ Pσ := by
  intro hp
  obtain ⟨_,_,⟨rfl,hq⟩,hg⟩ := h.tsteps_proof _ hp
  exact hg _ hq

@[rocq_alias dimsum.core.proof_techniques.steps_impl_tstep_i]
theorem steps_impl_tstep_i (m : ModTrans EV) (σ : m.m_state)
    (Pσ : Bool → Option EV → (m.m_state → Prop) → Prop) {P} [h : TStepI m σ P] :
    P (fun b κ' Q => ∀ (b' : Bool) (R : m.m_state → Prop),
      (b → b') → Q (fun y => R y → Pσ b' κ' R)) →
    σ -{m}-> Pσ := by
  intro hp
  refine steps_impl_mono m σ Pσ _ (h.tstepi_proof _ hp) ?_
  rintro b k R ⟨b',Q,hq,hb,hg⟩
  obtain ⟨x,hx,hp'⟩ := hg _ (hq b R hb)
  exact hp' hx

-- A fixed postcondition participates in search, even when a higher-priority
-- step for this state would produce a different one. With no postcondition,
-- retry the same search with a fresh output (Rocq's final "-" mode).
-- Package m and σ together so the retry need not unfold m to match the
-- type of σ before looking for a specialised rule.
def TStepI.atState (s : Σ m : ModTrans EV, m.m_state) := TStepI s.1 s.2

instance {s : Σ m : ModTrans EV, m.m_state} {P} [h : TStepI s.1 s.2 P] :
    RuleResult (TStepI.atState s) P := ⟨h⟩

@[default_instance] theorem TStepI.select {mi : ModTrans EV} {i : mi.m_state} {P}
    [h : RuleResult (TStepI.atState ⟨mi,i⟩) P] : TStepI mi i P := h.selected

def TStepS.atState (s : Σ m : ModTrans EV, m.m_state) := TStepS s.1 s.2

instance {s : Σ m : ModTrans EV, m.m_state} {P} [h : TStepS s.1 s.2 P] :
    RuleResult (TStepS.atState s) P := ⟨h⟩

@[default_instance] theorem TStepS.select {ms : ModTrans EV} {t : ms.m_state} {P}
    [h : RuleResult (TStepS.atState ⟨ms,t⟩) P] : TStepS ms t P := h.selected

namespace StepInput

meta section
open Lean Elab Tactic Meta

-- Languages can expose just the constructors that select a step. Rocq
-- conversion sees ordinary definitions during class search, Lean does not.
scoped syntax "prepare_step " ident : tactic

elab_rules : tactic
  | `(tactic| prepare_step $_:ident) => pure ()

def constructorHead (e : Expr) : MetaM Expr := do
  let v ← whnf e
  return if ← isConstructorApp v then v else e

def changeArg (t : Expr) (i : Nat) (f : Expr → MetaM Expr) : MetaM Expr := do
  let args := t.getAppArgs
  let a := args[i]!
  let b ← f a
  if a == b then return t
  return mkAppN t.getAppFn (args.set! i b)

/-- Only expose the state being stepped. Keep the other state, the pending
trace, local step hypotheses and suspended continuations as written. -/
def prepare (side lang : Name) (f : Expr → MetaM Expr)
    (other : Expr → MetaM Expr := pure) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let t := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  let isSpec := side == `spec || t.isAppOf ``TStepS
  let args := t.getAppArgs
  let state := fun (m i : Nat) => do
    if !args[m]!.isAppOf lang then return t
    let cls := if isSpec then ``TStepS else ``TStepI
    for inst in ← getLocalInstances do
      if inst.className != cls then continue
      let ty := (← inferType inst.fvar).consumeMData
      if ty.isAppOf cls && (← withoutModifyingState <| withReducibleAndInstances
          (isDefEq ty.appFn!.appArg! args[i]!)) then return t
    changeArg t i f
  let t' ← if t.isAppOf ``tsim then
      if isSpec then state 4 7 else state 3 5
    else if [``TStepI, ``TStepS, ``steps_impl, ``steps_spec, ``thas_trace].any t.isAppOf then
      state 1 2
    else other t
  if t == t' then throwUnsupportedSyntax
  replaceMainGoal [← goal.replaceTargetDefEq t']

end
end StepInput

section
open scoped StepInput

-- If the caller has simplified the postcondition, infer the preferred
-- step first and compare its output at ordinary elaboration transparency.
scoped macro "eauto_tstep" : tactic =>
  `(tactic| focus
    first
    | exact inferInstance
    | (prepare_step impl; first | exact inferInstance | exact TStepI.select | exact TStepS.select))

scoped macro "tstep_s" : tactic =>
  `(tactic| focus
    prepare_step spec
    first
      | refine tsim_tstep_s _ _ _ _ _ _ _ _ ?_
      | refine thas_trace_tstep_s _ _ _ _ ?_
      | refine steps_spec_tstep_s _ _ _ _ ?_
    try dsimp only)

scoped macro "tstep_i" : tactic =>
  `(tactic| focus
    prepare_step impl
    first
      | refine tsim_tstep_i _ _ _ _ _ _ _ ?_
      | refine steps_impl_tstep_i _ _ _ ?_
    try dsimp only)

scoped macro "tstep_both" : tactic =>
  `(tactic| focus
    prepare_step impl
    refine tsim_tstep_both _ _ _ _ _ _ _ ?_
    try dsimp only)

end

@[rocq_alias dimsum.core.proof_techniques.tstep_i_generic]
theorem tstep_i_generic (EV : Type e) (m : ModTrans EV) (σ : m.m_state) :
    TStepI m σ (fun G => σ -{m}-> (fun b κ Q => G b κ (fun G' => ∃ x, Q x ∧ G' x))) := by
  constructor
  intro G hg
  refine steps_impl_mono m σ _ _ hg ?_
  exact fun b _ _ h => ⟨b,_,h,id,fun _ => id⟩

attribute [instance 10] tstep_i_generic

@[rocq_alias dimsum.core.proof_techniques.tstep_s_generic]
theorem tstep_s_generic (EV : Type e) (m : ModTrans EV) (σ : m.m_state) :
    TStepS m σ (fun G => ∃ κ, G κ (fun G' => σ -{m, κ}->ₛ G')) := by
  constructor
  rintro G ⟨k,h⟩
  exact ⟨k,_,h,fun _ => id⟩

attribute [instance 10] tstep_s_generic

/-! ## Mirroring a component (618–681) -/

@[rocq_alias dimsum.core.proof_techniques.tsim_mirror]
theorem tsim_mirror {EV₁ EV₂ : Type _} (m : ModTrans EV₁) (σ : m.m_state)
    (fm₁ fm₂ : ModTrans EV₁ → ModTrans EV₂)
    (f₁ : m.m_state → (fm₁ m).m_state) (f₂ : m.m_state → (fm₂ m).m_state)
    (n : Ordinal) (b : Bool) :
    (∀ x n', oS? b n' ⊆ n →
      (∀ P : Bool → Option EV₁ → (m.m_state → Prop) → Prop,
        (∀ κ Q, m.m_step x κ Q → (∀ y, f₁ y ⪯{fm₁ m, fm₂ m, n', true} f₂ y) → P true κ Q) →
        x -{m}-> P) →
      f₁ x ⪯{fm₁ m, fm₂ m, n', false} f₂ x) →
    f₁ σ ⪯{fm₁ m, fm₂ m, n, b} f₂ σ := by
  intro h
  refine tsim_remember (fun _ i t => ∃ x, i = f₁ x ∧ t = f₂ x) _ _ _ _ ⟨σ,rfl,rfl⟩
    (fun _ _ _ _ _ => id) ?_
  rintro n' hn ih _ _ ⟨x,rfl,rfl⟩
  refine h x n' hn ?_
  intro P hc
  apply steps_impl_step_end
  exact fun k Q hs => hc k Q hs fun y => ih n' _ _ (o_le.refl _) ⟨y,rfl,rfl⟩

@[rocq_alias dimsum.core.proof_techniques.tsim_mirror_s]
theorem tsim_mirror_s {EV₁ EV₂ : Type _} (m : ModTrans EV₁) (σ : m.m_state)
    (fm₁ fm₂ : ModTrans EV₁ → ModTrans EV₂)
    (f₁ : m.m_state → (fm₁ m).m_state) (f₂ : m.m_state → (fm₂ m).m_state)
    (n : Ordinal) (P : m.m_state → Prop) :
    m.m_step σ none P →
    (∀ y, f₁ y ⪯{fm₁ m, fm₂ m, n, true} f₂ y) →
    σ -{m, none}->ₛ (fun t => f₂ t ~{fm₂ m, tnil}~>ₜ
      (fun u => ∃ x, P x ∧ f₁ x ⪯{fm₁ m, fm₂ m, n, true} u)) :=
  fun hs h => steps_spec_step_end m σ _ P none hs fun x hx => TTraceEnd ⟨x,hx,h x⟩ .nil

open Lean Meta Elab Tactic in
scoped elab "tsim_mirror " m:term:max σ:term:max : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOfArity ``tsim 8 do
    throwError "expected a bounded trace simulation"
  let args := target.getAppArgs
  let mod ← elabTerm m none
  let state ← elabTerm σ (some (← mkAppM ``ModTrans.m_state #[mod]))
  let context := fun (whole part : Expr) => do
    let body ← kabstract whole part
    unless body.hasLooseBVars do throwError "component {part} absent from {whole}"
    return mkLambda `x .default (← inferType part) body
  let fm₁ ← context args[3]! mod
  let fm₂ ← context args[4]! mod
  let f₁ ← context args[5]! state
  let f₂ ← context args[7]! state
  let rule ← mkAppM ``tsim_mirror #[mod,state,fm₁,fm₂,f₁,f₂,args[1]!,args[2]!]
  liftMetaTactic fun g => g.apply rule
  let fm₁ ← Term.exprToSyntax fm₁
  let fm₂ ← Term.exprToSyntax fm₂
  let f₁ ← Term.exprToSyntax f₁
  let f₂ ← Term.exprToSyntax f₂
  evalTactic (← `(tactic| (
    intro x n hn hc
    tstep_both
    apply hc
    clear hc
    intro k
    cases k
    case' some e =>
      intro Q hs hloop
      clear hloop
      revert x n hn e Q hs
    case' none =>
      intro Q hs hloop
      have hend := tsim_mirror_s $m x $fm₁ $fm₂ $f₁ $f₂ n Q hs hloop
      clear hs hloop)))

/-! ## Proving one refinement from another (684–797) -/

@[rocq_alias dimsum.core.proof_techniques.forall_to_ex1]
theorem forall_to_ex1 (A B : Sort _) (P₁ : A → Prop) (P₂ : A → B → Sort _) (Q : B → Prop) :
    (∃ a, P₁ a ∧ ∀ y, P₂ a y → Q y) → ∀ y, (∀ a, P₁ a → P₂ a y) → Q y :=
  fun ⟨a,ha,h⟩ y hp => h y (hp a ha)

-- This deliberately uses the exploratory witness construction, even
-- though the conclusion restates its hypothesis.
@[rocq_alias dimsum.core.proof_techniques.trefines_implies_trefines]
theorem trefines_implies_trefines (m₁ m₂ : Module EV) :
    trefines m₁ m₂ → trefines m₁ m₂ := by
  rcases m₁ with ⟨mi,i⟩
  rcases m₂ with ⟨ms,t⟩
  rintro ⟨href⟩
  constructor
  intro xs ht
  refine forall_to_ex1 _ _ (fun ys => i ~{mi, ys}~>ₜ -) (fun ys y => y ~{ms, ys}~>ₜ -)
    (fun y => y ~{ms, xs}~>ₜ -) ?_ t href
  clear href
  change i ~{mi, xs}~>ₜ - at ht
  generalize (fun _ : mi.m_state => True) = post at ht
  induction ht with
  | TTraceEnd h he => exact ⟨tnil,TTraceEnd h .nil,fun _ _ => TTraceEnd trivial he⟩
  | @TTraceStep i P _ k xs ys hs _ he ih =>
    obtain ⟨f,hf⟩ := AxChoice1 ih
    refine ⟨tapp (option_trace k) (tex _ f),TTraceStep hs ?_ (subtrace.refl _),?_⟩
    · exact fun x hx => thas_trace_ex ⟨x,hx⟩ f mi x _ (hf x hx).1
    intro t
    cases k with
    | some e =>
      intro ht
      have hc := thas_trace_cons_inv (tex _ f) e ms t _ ht
      refine thas_trace_trans tnil xs ms t _ _ hc ?_
      rintro u ⟨Q,hq,hc⟩
      refine thas_trace_mono' _ _ _ _ (TTraceStepSome ms u Q _ e ys hq ?_) he
      intro y hy
      have hex := thas_trace_ex_inv _ f ms y _ (hc y hy)
      refine thas_trace_trans tnil ys ms y _ _ hex ?_
      rintro z ⟨⟨x,hx⟩,hz⟩
      exact thas_trace_mono _ _ _ _ _ ((hf x hx).2 z hz) (subtrace.refl _) fun _ => id
    | none =>
      intro ht
      have hex := thas_trace_ex_inv _ f ms t _ ht
      refine thas_trace_trans tnil xs ms t _ _ hex ?_
      rintro z ⟨⟨x,hx⟩,hz⟩
      exact thas_trace_mono _ _ _ _ _ ((hf x hx).2 z hz) he fun _ => id
  | @TTraceAll T f i _ _ _ he ih =>
    obtain ⟨g,hg⟩ := AxChoice _ _ _ ih
    refine ⟨tall T g,thas_trace_all g mi i _ (fun a => (hg a).1),?_⟩
    intro t ht
    have hall := thas_trace_all_inv T g ms t _ ht
    exact thas_trace_mono' _ _ _ _ (thas_trace_all f ms t _ fun a => (hg a).2 t (hall a)) he

@[rocq_alias dimsum.core.proof_techniques.forall_to_ex2]
theorem forall_to_ex2 (A B₁ B₂ : Sort _) (P₁ : A → Prop) (P₂ : A → B₁ → B₂ → Sort _)
    (Q : B₁ → B₂ → Prop) (R : B₁ → B₂ → Sort _) :
    (∃ a, P₁ a ∧ ∀ y₁ y₂, R y₁ y₂ → P₂ a y₁ y₂ → Q y₁ y₂) →
    ∀ y₁ y₂, R y₁ y₂ → (∀ a, P₁ a → P₂ a y₁ y₂) → Q y₁ y₂ :=
  fun ⟨a,ha,h⟩ y₁ y₂ hr hp => h y₁ y₂ hr (hp a ha)

@[rocq_alias dimsum.core.proof_techniques.trefines1_implies_trefines2]
theorem trefines1_implies_trefines2 {EV₁ EV₂ : Type _}
    (mi₁ ms₁ : Module.{s,_} EV₁) (mi₂ ms₂ : Module.{s,_} EV₂)
    (iinv : mi₁.m_trans.m_state → mi₂.m_trans.m_state → Prop)
    (sinv : ms₁.m_trans.m_state → ms₂.m_trans.m_state → Prop) :
    trefines mi₁ ms₁ →
    iinv mi₁.m_init mi₂.m_init →
    sinv ms₁.m_init ms₂.m_init →
    (∀ i₁ i₂ κ P, iinv i₁ i₂ → mi₂.m_trans.m_step i₂ κ P → ∃ κ',
      (match κ' with
        | some _ => ∀ t₁ t₂ Q, sinv t₁ t₂ → ms₁.m_trans.m_step t₁ κ' Q →
            t₂ ~{ms₂.m_trans, option_trace κ}~>ₜ (fun y => ∃ x, Q x ∧ sinv x y)
        | none => κ = none) ∧
      i₁ ~{mi₁.m_trans, option_trace κ'}~>ₜ (fun x => ∃ y, P y ∧ iinv x y)) →
    (∀ t₁ t₂ Q, sinv t₁ t₂ → ms₁.m_trans.m_step t₁ none Q →
      t₂ ~{ms₂.m_trans, tnil}~>ₜ (fun y => ∃ x, Q x ∧ sinv x y)) →
    trefines mi₂ ms₂ := by
  rcases mi₁ with ⟨mi₁,i₁⟩
  rcases mi₂ with ⟨mi₂,i₂⟩
  rcases ms₁ with ⟨ms₁,t₁⟩
  rcases ms₂ with ⟨ms₂,t₂⟩
  rintro ⟨href⟩ hi ht histep hsnil
  dsimp only at iinv sinv hi ht histep hsnil href
  have hnil : ∀ x y Q, sinv x y → x ~{ms₁, tnil}~>ₜ Q →
      y ~{ms₂, tnil}~>ₜ (fun v => ∃ u, Q u ∧ sinv u v) := by
    intro x y Q hv hx
    have hs := thas_trace_nil_inv ms₁ x Q hx
    clear hx
    suffices h : ∀ x y Q xs, sinv x y → xs ⊆ tnil → x ~{ms₁, xs}~>ₜₛ Q →
        y ~{ms₂, tnil}~>ₜ (fun v => ∃ u, Q u ∧ sinv u v) from h x y Q _ hv .nil hs
    intro x y Q xs hv he hs
    induction hs generalizing y with
    | TSTraceEnd h _ => exact TTraceEnd ⟨_,h,hv⟩ .nil
    | @TSTraceStep x P _ k _ _ h _ hsub ih =>
      have hs' := subtrace.trans hsub he
      cases k with
      | some _ => cases hs'
      | none =>
        refine thas_trace_trans tnil tnil ms₂ y _ _ (hsnil x y P hv h) ?_
        rintro v ⟨u,hu,huv⟩
        exact ih u hu v huv hs'
  constructor
  intro xs hi₂
  refine forall_to_ex2 _ _ _ (fun ys => i₁ ~{mi₁, ys}~>ₜ -)
    (fun ys x _ => x ~{ms₁, ys}~>ₜ -) (fun _ y => y ~{ms₂, xs}~>ₜ -)
    sinv ?_ t₁ t₂ ht href
  clear href ht
  change i₂ ~{mi₂, xs}~>ₜ - at hi₂
  generalize (fun _ : mi₂.m_state => True) = post at hi₂
  induction hi₂ generalizing i₁ with
  | TTraceEnd _ he => exact ⟨tnil,TTraceEnd trivial .nil,fun _ _ _ _ => TTraceEnd trivial he⟩
  | @TTraceStep i₂ P _ k xs ys hs _ he ih =>
    obtain ⟨k',hsend,hsteps⟩ := histep i₁ i₂ k P hi hs
    have hnext : ∀ x, (∃ y, P y ∧ iinv x y) →
        ∃ zs, x ~{mi₁, zs}~>ₜ - ∧
          ∀ u v, sinv u v → u ~{ms₁, zs}~>ₜ - → v ~{ms₂, ys}~>ₜ - := by
      rintro x ⟨y,hy,hxy⟩
      exact ih y hy x hxy
    obtain ⟨f,hf⟩ := AxChoice1 hnext
    refine ⟨tapp (option_trace k') (tex _ f),?_,?_⟩
    · refine thas_trace_trans _ _ _ _ _ _ hsteps ?_
      exact fun x hx => thas_trace_ex ⟨x,hx⟩ f mi₁ x _ (hf x hx).1
    intro u v huv hu
    have happ := thas_trace_app_inv (option_trace k') (tex _ f) ms₁ u _ hu
    refine thas_trace_mono _ _ (fun _ => True) _ _ ?_ he (fun _ => id)
    have resume : ∀ a b, sinv a b → a ~{ms₁, tex _ f}~>ₜ - → b ~{ms₂, ys}~>ₜ - := by
      intro a b hab ha
      have hex := hnil _ _ _ hab (thas_trace_ex_inv _ f ms₁ a _ ha)
      refine thas_trace_trans tnil ys ms₂ b _ _ hex ?_
      rintro b' ⟨a',⟨⟨x,hx⟩,ha'⟩,hab'⟩
      exact (hf x hx).2 a' b' hab' ha'
    cases k' with
    | some e =>
      have hc := hnil _ _ _ huv (thas_trace_cons_inv tnil e ms₁ u _ happ)
      refine thas_trace_trans tnil (tapp (option_trace k) ys) ms₂ v _ _ hc ?_
      rintro b ⟨a,⟨Q,hq,hc⟩,hab⟩
      refine thas_trace_trans _ _ _ _ _ _ (hsend a b Q hab hq) ?_
      rintro b' ⟨a',ha',hab'⟩
      refine thas_trace_trans tnil ys ms₂ b' _ _ (hnil _ _ _ hab' (hc a' ha')) ?_
      rintro b'' ⟨a'',ha'',hab''⟩
      exact resume a'' b'' hab'' ha''
    | none =>
      change k = none at hsend
      subst k
      refine thas_trace_trans tnil ys ms₂ v _ _ (hnil _ _ _ huv happ) ?_
      rintro b ⟨a,ha,hab⟩
      exact resume a b hab ha
  | @TTraceAll T f _ _ _ _ he ih =>
    obtain ⟨g,hg⟩ := AxChoice _ _ _ fun a => ih a i₁ hi
    refine ⟨tall T g,thas_trace_all g mi₁ i₁ _ (fun a => (hg a).1),?_⟩
    intro x y hxy hx
    have hall := thas_trace_all_inv T g ms₁ x _ hx
    exact thas_trace_mono' _ _ _ _
      (thas_trace_all f ms₂ y _ fun a => (hg a).2 x y hxy (hall a)) he

end DimSum
