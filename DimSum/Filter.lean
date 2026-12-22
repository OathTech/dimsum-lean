/-
DimSum, dimsum/filter.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
import DimSum.SRefines
import DimSum.Axioms

/-! Filtering and relabelling visible steps. -/

@[expose] public section

namespace DimSum

universe s e₁ e₂
variable {EV₁ : Type e₁} {EV₂ : Type e₂}

@[rocq_alias dimsum.core.filter.filter_step]
inductive filter_step (m : ModTrans EV₁) (R : EV₁ → Option EV₂ → Prop) :
    m.m_state → Option EV₂ → (m.m_state → Prop) → Prop where
  | FilterStep {σ e e' P} :
      m.m_step σ e P →
      (match e with | some k => R k e' | none => e' = none) →
      filter_step m R σ e' P

attribute [rocq_alias dimsum.core.filter.FilterStep] filter_step.FilterStep
export filter_step (FilterStep)

@[rocq_alias dimsum.core.filter.filter_trans, instance_reducible]
def filter_trans (m : ModTrans EV₁) (R : EV₁ → Option EV₂ → Prop) : ModTrans EV₂ :=
  ⟨filter_step m R⟩

@[rocq_alias dimsum.core.filter.filter_vis_no_all]
instance filter_vis_no_all (m : ModTrans EV₁) (R : EV₁ → Option EV₂ → Prop) [VisNoAng m] :
    VisNoAng (filter_trans m R) where
  vis_no_all σ k P h := by
    cases h with
    | FilterStep hs hr =>
      rename_i e
      cases e with
      | none => cases hr
      | some x => exact vis_no_all (m := m) σ x P hs

@[rocq_alias dimsum.core.filter.filter_mod]
abbrev filter_mod (m : Module EV₁) (R : EV₁ → Option EV₂ → Prop) : Module EV₂ :=
  ⟨filter_trans m.m_trans R,m.m_init⟩

@[rocq_alias dimsum.core.filter.trace_bind]
def trace_bind (f : EV₁ → Trace.{s,e₂} EV₂) : Trace.{s,e₁} EV₁ → Trace.{s,e₂} EV₂
  | tnil => tnil
  | tcons k xs => tapp (f k) (trace_bind f xs)
  | tex T g => tex T fun x => trace_bind f (g x)
  | tall T g => tall T fun x => trace_bind f (g x)

@[rocq_alias dimsum.core.filter.trace_bind_mono]
theorem trace_bind_mono (f : EV₁ → Trace EV₂) (xs ys : Trace EV₁) :
    xs ⊆ ys → trace_bind f xs ⊆ trace_bind f ys := by
  intro h
  induction h with
  | nil => exact .nil
  | cons _ ih => exact tapp_mono _ _ _ _ (subtrace.refl _) ih
  | ex_l _ ih => exact .ex_l ih
  | all_r _ ih => exact .all_r ih
  | ex_r i _ ih => exact .ex_r i ih
  | all_l i _ ih => exact .all_l i ih

-- Lean has no implicit cumulativity. At the common level the two
-- branch indexings give mutually included traces.
theorem tall_ulift_equiv {A : Type s} (f : A → Trace.{s,e₂} EV₂) :
    tall (ULift.{s} A) (fun x => f x.down) ≈ tall A f :=
  ⟨.all_r fun a => .all_l ⟨a⟩ (subtrace.refl _),
   .all_r fun a => .all_l a.down (subtrace.refl _)⟩

@[rocq_alias dimsum.core.filter.filtered_trace]
def filtered_trace (R : EV₁ → Option EV₂ → Prop) :
    Trace.{max s e₂,e₁} EV₁ → Trace.{max s e₂,e₂} EV₂ :=
  trace_bind fun k => tall (ULift.{max s e₂} (Subtype (R k))) fun x => option_trace x.down.val

@[rocq_alias dimsum.core.filter.filtered_trace_mono]
theorem filtered_trace_mono (R : EV₁ → Option EV₂ → Prop) (xs ys : Trace.{max s e₂,e₁} EV₁) :
    xs ⊆ ys → filtered_trace.{s,e₁,e₂} R xs ⊆ filtered_trace.{s,e₁,e₂} R ys :=
  trace_bind_mono _ xs ys

@[rocq_alias dimsum.core.filter.tmod_filter_to_mod]
theorem tmod_filter_to_mod (m : ModTrans.{max s e₂,e₁} EV₁) (R : EV₁ → Option EV₂ → Prop)
    (σ : (filter_trans m R).m_state) (P : (filter_trans m R).m_state → Prop) (xs : Trace EV₂) :
    σ ~{filter_trans m R, xs}~>ₜ P →
    ∃ ys, filtered_trace.{s,e₁,e₂} R ys ⊆ xs ∧ σ ~{m, ys}~>ₜ P := by
  intro ht
  induction ht with
  | TTraceEnd hp he => exact ⟨tnil,he,TTraceEnd hp .nil⟩
  | @TTraceStep x Q P k xs ys hs _ he ih =>
    cases hs with
    | FilterStep hs hr =>
      rename_i e
      obtain ⟨f,hf⟩ := AxChoice1 ih
      refine ⟨tapp (option_trace e) (tex _ f),subtrace.trans ?_ he,
        TTraceStep hs ?_ (subtrace.refl _)⟩
      · cases e with
        | some a =>
          refine .all_l ⟨⟨k,hr⟩⟩ (tapp_mono _ _ _ _ (subtrace.refl _) ?_)
          exact .ex_l fun i => (hf i.val i.property).1
        | none =>
          change k = none at hr
          subst k
          exact .ex_l fun i => (hf i.val i.property).1
      · exact fun y hy => thas_trace_ex ⟨y,hy⟩ f m y P (hf y hy).2
  | @TTraceAll T g x _ _ _ he ih =>
    obtain ⟨f,hf⟩ := AxChoice _ _ _ ih
    exact ⟨tall T f,subtrace.trans (.all_r fun i => .all_l i (hf i).1) he,
      thas_trace_all f m x _ fun i => (hf i).2⟩

@[rocq_alias dimsum.core.filter.tmod_to_mod_filter]
theorem tmod_to_mod_filter (m : ModTrans.{max s e₂,e₁} EV₁) (R : EV₁ → Option EV₂ → Prop)
    (σ : m.m_state) (P : m.m_state → Prop) (xs : Trace EV₁) :
    σ ~{m, xs}~>ₜ P →
    σ ~{filter_trans m R, filtered_trace.{s,e₁,e₂} R xs}~>ₜ P := by
  intro ht
  induction ht with
  | TTraceEnd hp he =>
    exact TTraceEnd hp (filtered_trace_mono.{s,e₁,e₂} R tnil _ he)
  | @TTraceStep x Q P k xs ys hs _ he ih =>
    refine thas_trace_mono _ _ _ _ _ ?_ (filtered_trace_mono.{s,e₁,e₂} R _ _ he) (fun _ => id)
    cases k with
    | some a =>
      apply thas_trace_all
      rintro ⟨⟨k,hk⟩⟩
      exact TTraceStep (FilterStep hs hk) ih (subtrace.refl _)
    | none =>
      exact TTraceStep (κ := none) (FilterStep hs rfl) ih (subtrace.refl _)
  | TTraceAll _ he ih =>
    refine thas_trace_mono _ _ _ _ _ ?_ (filtered_trace_mono.{s,e₁,e₂} R _ _ he) (fun _ => id)
    exact thas_trace_all _ _ _ _ ih

@[rocq_alias dimsum.core.filter.filter_mod_trefines]
theorem filter_mod_trefines (R : EV₁ → Option EV₂ → Prop)
    (mi ms : Module.{max s e₂,e₁} EV₁) :
    trefines mi ms → trefines (filter_mod mi R) (filter_mod ms R) := by
  rintro ⟨href⟩
  constructor
  intro xs ht
  obtain ⟨ys,hsub,h⟩ := tmod_filter_to_mod.{s,e₁,e₂} mi.m_trans R mi.m_init _ xs ht
  exact thas_trace_mono _ _ _ _ _
    (tmod_to_mod_filter.{s,e₁,e₂} ms.m_trans R ms.m_init _ ys (href ys h)) hsub fun _ => id

@[rocq_alias dimsum.core.filter.mod_filter_trefines']
theorem mod_filter_trefines' (R : EV₁ → Option EV₂ → Prop) (mi ms : Module EV₁) :
    trefines mi ms → trefines (filter_mod mi R) (filter_mod ms R) := by
  intro h
  refine trefines1_implies_trefines2 mi ms (filter_mod mi R) (filter_mod ms R)
    Eq Eq h rfl rfl ?_ ?_
  · rintro x _ k P rfl hs
    cases hs with
    | FilterStep hs hr =>
      rename_i e
      refine ⟨e,?_,TTraceStep (xs' := tnil) hs
        (fun y hy => TTraceEnd ⟨y,hy,rfl⟩ .nil) (by rw [tapp_tnil_r]; exact subtrace.refl _)⟩
      cases e with
      | none => exact hr
      | some a =>
        rintro y _ Q rfl hq
        exact TTraceStep (xs' := tnil) (κ := k) (FilterStep hq hr)
          (fun z hz => TTraceEnd ⟨z,hz,rfl⟩ .nil) (by rw [tapp_tnil_r]; exact subtrace.refl _)
  · rintro x _ Q rfl hs
    exact TTraceStep (xs' := tnil) (κ := none) (FilterStep hs rfl)
      (fun y hy => TTraceEnd ⟨y,hy,rfl⟩ .nil) .nil

end DimSum
