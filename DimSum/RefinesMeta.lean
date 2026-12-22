/-
DimSum, dimsum/refines_meta.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Module
public import DimSum.SRefines
public import DimSum.TRefines
public import DimSum.LRefines
public import DimSum.DemModule
import DimSum.RefinementExamples
import DimSum.Axioms

/-! Relationships between tree, set, demonic and linear refinement. -/

@[expose] public section

namespace DimSum

universe s e
variable {EV : Type e}

/-! ## From tree to set refinement (7–186) -/

@[rocq_alias dimsum.core.refines_meta.thas_trace_rel]
inductive thas_trace_rel : (List (Event EV) → Prop) → Trace.{s,e} EV → Prop where
  | TRel_nil {K : List (Event EV) → Prop} {xs} :
      xs ⊆ tnil → K [] → K [Nb] → thas_trace_rel K xs
  | TRel_cons {K : List (Event EV) → Prop} {a xs ys} :
      ys ⊆ tcons a xs → K [] → K [Vis a] →
      thas_trace_rel (fun zs => K (Vis a :: zs)) xs → thas_trace_rel K ys
  | TRel_ex {K : List (Event EV) → Prop} {T f xs} :
      xs ⊆ tex T f → K [] → (∀ x, thas_trace_rel K (f x)) → thas_trace_rel K xs

attribute [rocq_alias dimsum.core.refines_meta.TRel_nil] thas_trace_rel.TRel_nil
attribute [rocq_alias dimsum.core.refines_meta.TRel_cons] thas_trace_rel.TRel_cons
attribute [rocq_alias dimsum.core.refines_meta.TRel_ex] thas_trace_rel.TRel_ex
export thas_trace_rel (TRel_nil TRel_cons TRel_ex)

@[rocq_alias dimsum.core.refines_meta.thas_trace_rel_mono_l]
theorem thas_trace_rel_mono_l (K L : List (Event EV) → Prop) (xs : Trace EV) :
    thas_trace_rel K xs → (∀ x, K x → L x) → thas_trace_rel L xs := by
  intro hr
  induction hr generalizing L with
  | TRel_nil he h hn => exact fun g => TRel_nil he (g _ h) (g _ hn)
  | TRel_cons he h hv _ ih =>
    exact fun g => TRel_cons he (g _ h) (g _ hv) (ih _ fun _ => g _)
  | TRel_ex he h _ ih => exact fun g => TRel_ex he (g _ h) (fun a => ih a L g)

@[rocq_alias dimsum.core.refines_meta.thas_trace_rel_mono_r]
theorem thas_trace_rel_mono_r (K : List (Event EV) → Prop) (xs ys : Trace EV) :
    thas_trace_rel K xs → ys ⊆ xs → thas_trace_rel K ys := by
  intro hr
  induction hr generalizing ys with
  | TRel_nil he h hn => exact fun g => TRel_nil (subtrace.trans g he) h hn
  | TRel_cons he h hv ht _ => exact fun g => TRel_cons (subtrace.trans g he) h hv ht
  | TRel_ex he h ht _ => exact fun g => TRel_ex (subtrace.trans g he) h ht

@[rocq_alias dimsum.core.refines_meta.thas_trace_rel_tnil]
theorem thas_trace_rel_tnil (K : List (Event EV) → Prop) (xs : Trace EV) :
    thas_trace_rel K xs → tnil ⊆ xs → K [] ∧ K [Nb] := by
  intro hr
  induction hr with
  | TRel_nil _ h hn => exact fun _ => ⟨h,hn⟩
  | TRel_cons he => intro g; cases subtrace.trans g he
  | TRel_ex he _ _ ih =>
    intro g
    cases subtrace.trans g he with
    | ex_r a ha => exact ih a ha

@[rocq_alias dimsum.core.refines_meta.thas_trace_rel_tcons]
theorem thas_trace_rel_tcons (K : List (Event EV) → Prop) (xs ys : Trace EV) (a : EV) :
    thas_trace_rel K xs → tcons a ys ⊆ xs →
    K [Vis a] ∧ thas_trace_rel (fun zs => K (Vis a :: zs)) ys := by
  intro hr
  induction hr with
  | TRel_nil he => intro g; cases subtrace.trans g he
  | TRel_cons he _ hv ht _ =>
    intro g
    cases subtrace.trans g he with
    | cons h => exact ⟨hv,thas_trace_rel_mono_r _ _ _ ht h⟩
  | TRel_ex he _ _ ih =>
    intro g
    cases subtrace.trans g he with
    | ex_r b hb => exact ih b hb

@[rocq_alias dimsum.core.refines_meta.thas_trace_rel_tall]
theorem thas_trace_rel_tall (K : List (Event EV) → Prop) (xs : Trace.{s,e} EV)
    (T : Type s) (f : T → Trace.{s,e} EV) :
    thas_trace_rel K xs → tall T f ⊆ xs → ∃ x, thas_trace_rel K (f x) := by
  intro hr
  induction hr with
  | TRel_nil he h hn =>
    intro g
    cases subtrace.trans g he with
    | all_l a ha => exact ⟨a,TRel_nil ha h hn⟩
  | TRel_cons he h hv ht _ =>
    intro g
    cases subtrace.trans g he with
    | all_l a ha => exact ⟨a,TRel_cons ha h hv ht⟩
  | TRel_ex he h ht ih =>
    intro g
    cases subtrace.trans g he with
    | ex_r b hb => exact ih b hb
    | all_l a ha => exact ⟨a,TRel_ex ha h ht⟩

@[rocq_alias dimsum.core.refines_meta.thas_trace_rel_nil]
theorem thas_trace_rel_nil (K : List (Event EV) → Prop) (xs : Trace EV) :
    thas_trace_rel K xs → K [] := by
  intro h
  cases h with
  | TRel_nil _ h _ | TRel_cons _ h _ _ | TRel_ex _ h _ => exact h

@[rocq_alias dimsum.core.refines_meta.shas_trace_thas_trace]
theorem shas_trace_thas_trace (m : ModTrans EV) (σ : m.m_state)
    (P : m.m_state → Prop) (K : List (Event EV) → Prop) :
    σ ~{m, K}~>ₛ P ↔ ∃ xs, thas_trace_rel K xs ∧ σ ~{m, xs}~>ₜ P := by
  constructor
  · intro ht
    induction ht with
    | STraceEnd h he => exact ⟨tnil,TRel_nil .nil he.1 he.2,TTraceEnd h .nil⟩
    | @STraceStep x K Q P k hs _ he ih =>
      obtain ⟨f,hf⟩ := AxChoice1 ih
      refine ⟨tapp (option_trace k) (tex _ f),?_,?_⟩
      · cases k with
        | some a =>
          refine TRel_cons (a := a) (xs := tex _ f) (subtrace.refl _) he.1 he.2 ?_
          exact TRel_ex (subtrace.refl _) he.2 fun ⟨y,hy⟩ => (hf y hy).1
        | none => exact TRel_ex (subtrace.refl _) he.1 fun ⟨y,hy⟩ => (hf y hy).1
      · refine TTraceStep (xs' := tex _ f) hs ?_ (subtrace.refl _)
        exact fun y hy => thas_trace_ex ⟨y,hy⟩ f m y _ (hf y hy).2
  · rintro ⟨xs,hr,ht⟩
    induction ht generalizing K with
    | TTraceEnd hp he => exact STraceEnd hp (thas_trace_rel_tnil _ _ hr he)
    | @TTraceStep _ _ _ k _ _ hs _ he ih =>
      have h := thas_trace_rel_nil _ _ hr
      refine STraceStep hs ?_ ⟨h,?_⟩
      · intro y hy
        refine ih y hy _ ?_
        cases k with
        | none => exact thas_trace_rel_mono_r _ _ _ hr he
        | some a => exact (thas_trace_rel_tcons _ _ _ a hr he).2
      · cases k with
        | none => exact h
        | some a => exact (thas_trace_rel_tcons _ _ _ a hr he).1
    | TTraceAll _ he ih =>
      obtain ⟨a,ha⟩ := thas_trace_rel_tall _ _ _ _ hr he
      exact ih a K ha

@[rocq_alias dimsum.core.refines_meta.trefines_srefines]
theorem trefines_srefines (m₁ m₂ : Module.{s,e} EV) : trefines m₁ m₂ → srefines m₁ m₂ := by
  rintro ⟨hr⟩
  constructor
  intro K ht
  obtain ⟨xs,he,h⟩ := (shas_trace_thas_trace _ _ _ _).mp ht
  exact (shas_trace_thas_trace _ _ _ _).mpr ⟨xs,he,hr _ h⟩

@[rocq_alias dimsum.core.refines_meta.trace_to_set]
def trace_to_set : Trace EV → List (Event EV) → Prop
  | tnil, ys => ys = [] ∨ ys = [Nb]
  | tcons a xs, ys => ys = [] ∨ ∃ zs, ys = Vis a :: zs ∧ trace_to_set xs zs
  | tex _ f, ys => ∃ x, trace_to_set (f x) ys
  | tall _ f, ys => ∀ x, trace_to_set (f x) ys

-- The proposed equivalence via trace_to_set is aborted at line 179.
@[rocq_alias dimsum.core.refines_meta.srefines_not_trefines]
theorem srefines_not_trefines :
    ¬(∀ (EV : Type) (m₁ m₂ : Module.{0} EV), srefines m₁ m₂ → trefines m₁ m₂) :=
  fun h => mod_ang_comm_not_trefines (h _ _ _ mod_ang_comm_sequiv.2)

/-! ## The demonic fragment (188–321) -/

@[rocq_alias dimsum.core.refines_meta.dem_trace_to_set]
inductive dem_trace_to_set : List (DemEvent EV) → (List (Event EV) → Prop) → Prop where
  | DT2S_nil {K : List (Event EV) → Prop} :
      K [] → K [Nb] → dem_trace_to_set [] K
  | DT2S_vis {a xs} {K : List (Event EV) → Prop} :
      K [] → dem_trace_to_set xs (fun ys => K (Vis a :: ys)) →
      dem_trace_to_set (DVis a :: xs) K
  | DT2S_ub {xs} {K : List (Event EV) → Prop} :
      K [] → dem_trace_to_set (DUb :: xs) K

attribute [rocq_alias dimsum.core.refines_meta.DT2S_nil] dem_trace_to_set.DT2S_nil
attribute [rocq_alias dimsum.core.refines_meta.DT2S_vis] dem_trace_to_set.DT2S_vis
attribute [rocq_alias dimsum.core.refines_meta.DT2S_ub] dem_trace_to_set.DT2S_ub
export dem_trace_to_set (DT2S_nil DT2S_vis DT2S_ub)

@[rocq_alias dimsum.core.refines_meta.dem_trace_to_set_nil]
theorem dem_trace_to_set_nil (xs : List (DemEvent EV)) (K : List (Event EV) → Prop) :
    dem_trace_to_set xs K → K [] := by
  intro h
  cases h with
  | DT2S_nil h _ | DT2S_vis h _ | DT2S_ub h => exact h

@[rocq_alias dimsum.core.refines_meta.dem_trace_to_set_mono]
theorem dem_trace_to_set_mono (xs : List (DemEvent EV)) (K L : List (Event EV) → Prop) :
    dem_trace_to_set xs K → (∀ x, K x → L x) → dem_trace_to_set xs L := by
  intro h
  induction h generalizing L with
  | DT2S_nil h hn => exact fun g => DT2S_nil (g _ h) (g _ hn)
  | DT2S_vis h _ ih => exact fun g => DT2S_vis (g _ h) (ih _ fun _ => g _)
  | DT2S_ub h => exact fun g => DT2S_ub (g _ h)

@[rocq_alias dimsum.core.refines_meta.shas_trace_dem_has_trace]
theorem shas_trace_dem_has_trace (m : DemModTrans EV) (σ : m.dem_state)
    (P : m.dem_state → Prop) (K : List (Event EV) → Prop) :
    σ ~{m, K}~>ₛ P ↔ ∃ xs, dem_trace_to_set xs K ∧ σ ~{m, xs}~>ₘ P := by
  constructor
  · intro ht
    change (m : ModTrans EV).m_state at σ
    change (m : ModTrans EV).m_state → Prop at P
    induction ht with
    | STraceEnd h he => exact ⟨[],DT2S_nil he.1 he.2,DTraceEnd h⟩
    | @STraceStep x K Q P k hs _ he ih =>
      cases hs with
      | MStepStep hs =>
        obtain ⟨xs,hr,h⟩ := ih _ rfl
        refine ⟨_,?_,DTraceStep hs h⟩
        cases k with
        | none => exact hr
        | some a => exact DT2S_vis he.1 hr
      | MStepUb hs => exact ⟨[DUb],DT2S_ub he.1,DTraceUb hs⟩
  · rintro ⟨xs,hr,ht⟩
    induction ht generalizing K with
    | DTraceEnd h =>
      cases hr with
      | DT2S_nil h₁ h₂ => exact STraceEnd h ⟨h₁,h₂⟩
    | @DTraceStep x y P k xs hs _ ih =>
      refine STraceStep (MStepStep hs) ?_ ?_
      · rintro _ rfl
        refine ih _ ?_
        cases k with
        | none => exact hr
        | some a =>
          change dem_trace_to_set (DVis a :: xs) K at hr
          cases hr with
          | DT2S_vis _ h => exact h
      · have h := dem_trace_to_set_nil _ _ hr
        cases k with
        | none => exact ⟨h,h⟩
        | some a =>
          change dem_trace_to_set (DVis a :: xs) K at hr
          cases hr with
          | DT2S_vis _ g => exact ⟨h,dem_trace_to_set_nil _ _ g⟩
    | DTraceUb h =>
      have he := dem_trace_to_set_nil _ _ hr
      exact STraceStep (MStepUb h) (fun _ g => False.elim g) ⟨he,he⟩

@[rocq_alias dimsum.core.refines_meta.events_to_set]
def events_to_set : List (DemEvent EV) → List (Event EV) → Prop
  | [], ys => ys = [] ∨ ys = [Nb]
  | DUb :: _, ys => ys = [] ∨ ys = [Ub]
  | DVis a :: xs, ys => ys = [] ∨ ∃ zs, ys = Vis a :: zs ∧ events_to_set xs zs

@[rocq_alias dimsum.core.refines_meta.events_to_set_nil]
theorem events_to_set_nil (xs : List (DemEvent EV)) : events_to_set xs [] := by
  rcases xs with _ | ⟨(_ | _),_⟩ <;> exact .inl rfl

@[rocq_alias dimsum.core.refines_meta.dem_trace_to_set_events]
theorem dem_trace_to_set_events (xs : List (DemEvent EV)) :
    dem_trace_to_set xs (events_to_set xs) := by
  induction xs with
  | nil => exact DT2S_nil (.inl rfl) (.inr rfl)
  | cons e xs ih =>
    cases e with
    | DUb => exact DT2S_ub (.inl rfl)
    | DVis a =>
      exact DT2S_vis (.inl rfl) (dem_trace_to_set_mono _ _ _ ih fun ys h => .inr ⟨ys,rfl,h⟩)

@[rocq_alias dimsum.core.refines_meta.dem_trace_to_set_inj]
theorem dem_trace_to_set_inj (xs ys : List (DemEvent EV)) :
    dem_trace_to_set ys (events_to_set xs) →
    xs = ys ∨ ∃ zs, zs ++ [DUb] <+: ys ∧ zs <+: xs := by
  induction ys generalizing xs with
  | nil =>
    intro h
    cases h with
    | DT2S_nil _ hn =>
      rcases xs with _ | ⟨(_ | a),xs⟩
      · exact .inl rfl
      · rcases hn with h | h <;> cases h
      · rcases hn with h | ⟨_,h,_⟩ <;> cases h
  | cons e ys ih =>
    intro h
    cases e with
    | DUb => exact .inr ⟨[],⟨ys,rfl⟩,List.nil_prefix⟩
    | DVis b =>
      cases h with
      | DT2S_vis _ hr =>
        have h := dem_trace_to_set_nil _ _ hr
        rcases xs with _ | ⟨(_ | a),xs⟩
        · rcases h with h | h <;> cases h
        · rcases h with h | h <;> cases h
        · rcases h with h | ⟨_,he,_⟩
          · cases h
          cases he
          have ht : dem_trace_to_set ys (events_to_set xs) := by
            refine dem_trace_to_set_mono _ _ _ hr ?_
            rintro zs (h | ⟨_,he,h⟩)
            · cases h
            cases he
            exact h
          rcases ih xs ht with rfl | ⟨zs,hy,hx⟩
          · exact .inl rfl
          · exact .inr ⟨DVis b :: zs,List.cons_prefix_cons.mpr ⟨rfl,hy⟩,
              List.cons_prefix_cons.mpr ⟨rfl,hx⟩⟩

@[rocq_alias dimsum.core.refines_meta.dem_has_trace_shas_trace]
theorem dem_has_trace_shas_trace (m : DemModTrans EV) (σ : m.dem_state)
    (P : m.dem_state → Prop) (xs : List (DemEvent EV)) :
    σ ~{m, xs}~>ₘ P ↔ σ ~{m, events_to_set xs}~>ₛ P := by
  rw [shas_trace_dem_has_trace]
  constructor
  · exact fun h => ⟨xs,dem_trace_to_set_events _,h⟩
  · rintro ⟨ys,hr,ht⟩
    rcases dem_trace_to_set_inj _ _ hr with rfl | ⟨zs,⟨us,rfl⟩,⟨vs,rfl⟩⟩
    · exact ht
    have h := dem_has_trace_app_inv (zs ++ [DUb]) us m σ P ht
    have g := dem_has_trace_ub_app_inv zs m σ _ h
    exact dem_has_trace_trans zs vs m σ _ _ g fun _ h => False.elim h

@[rocq_alias dimsum.core.refines_meta.dem_refines_srefines]
theorem dem_refines_srefines (m₁ m₂ : DemModule EV) :
    dem_refines m₁ m₂ → srefines (EV := EV) m₁ m₂ := by
  rintro ⟨hr⟩
  constructor
  intro K ht
  obtain ⟨xs,he,h⟩ := (shas_trace_dem_has_trace m₁.dem_trans _ _ _).mp ht
  exact (shas_trace_dem_has_trace m₂.dem_trans _ _ _).mpr ⟨xs,he,hr _ h⟩

@[rocq_alias dimsum.core.refines_meta.srefines_dem_refines]
theorem srefines_dem_refines (m₁ m₂ : DemModule EV) :
    srefines (EV := EV) m₁ m₂ → dem_refines m₁ m₂ := by
  rintro ⟨hr⟩
  constructor
  intro xs ht
  exact (dem_has_trace_shas_trace m₂.dem_trans _ _ _).mpr
    (hr _ ((dem_has_trace_shas_trace m₁.dem_trans _ _ _).mp ht))

/-! ## From set to linear refinement (323–355) -/

@[rocq_alias dimsum.core.refines_meta.lhas_trace_shas_trace]
theorem lhas_trace_shas_trace (m : ModTrans EV) (σ : m.m_state) (xs : List EV)
    (P : m.m_state → Prop) :
    σ ~{m, xs}~>ₗ P ↔ ∃ K : List (Event EV) → Prop,
      (∀ ys, K ys → events_to_set (DVis <$> xs) ys) ∧ σ ~{m, K}~>ₛ P := by
  constructor
  · intro ht
    refine ⟨events_to_set (DVis <$> xs),fun _ => id,?_⟩
    induction ht with
    | LTraceEnd h => exact STraceEnd h ⟨.inl rfl,.inr rfl⟩
    | @LTraceStep σ Q P k xs ys hs _ he ih =>
      subst ys
      refine STraceStep hs ?_ ?_
      · intro y hy
        refine shas_trace_mono _ _ _ _ _ (ih y hy) ?_ (fun _ => id)
        intro zs h
        cases k with
        | none => exact h
        | some a => exact .inr ⟨zs,rfl,h⟩
      · cases k with
        | none => exact ⟨events_to_set_nil _,events_to_set_nil _⟩
        | some _ => exact ⟨events_to_set_nil _,.inr ⟨[],rfl,events_to_set_nil _⟩⟩
  · rintro ⟨K,hk,ht⟩
    induction ht generalizing xs with
    | STraceEnd hp he =>
      cases xs with
      | nil => exact LTraceEnd hp
      | cons a xs =>
        rcases hk _ he.2 with h | ⟨_,h,_⟩ <;> cases h
    | @STraceStep x K Q P k hs _ he ih =>
      cases k with
      | none => exact LTraceStep (xs := xs) hs (fun y hy => ih y hy xs hk) rfl
      | some a =>
        cases xs with
        | nil => rcases hk _ he.2 with h | h <;> cases h
        | cons b xs =>
          rcases hk _ he.2 with h | ⟨_,he',_⟩
          · cases h
          cases he'
          refine LTraceStep (xs := xs) hs ?_ rfl
          intro y hy
          refine ih y hy xs ?_
          intro zs hz
          rcases hk _ hz with h | ⟨_,he,h⟩
          · cases h
          cases he
          exact h

@[rocq_alias dimsum.core.refines_meta.srefines_lrefines]
theorem srefines_lrefines (m₁ m₂ : Module EV) : srefines m₁ m₂ → lrefines m₁ m₂ := by
  rintro ⟨hr⟩
  constructor
  intro xs ht
  obtain ⟨K,he,h⟩ := (lhas_trace_shas_trace _ _ _ _).mp ht
  exact (lhas_trace_shas_trace _ _ _ _).mpr ⟨K,he,hr _ h⟩

@[rocq_alias dimsum.core.refines_meta.lrefines_not_srefines]
theorem lrefines_not_srefines :
    ¬(∀ (EV : Type) (m₁ m₂ : Module.{0} EV), lrefines m₁ m₂ → srefines m₁ m₂) :=
  fun h => mod12_ang_not_srefines_mod3' (h _ _ _ mod12_ang_lrefines_mod3')

/-! ## From tree to linear refinement (357–391) -/

@[rocq_alias dimsum.core.refines_meta.list_to_trace]
def list_to_trace : List EV → Trace.{s,e} EV
  | [] => tnil
  | a :: xs => tcons a (list_to_trace xs)

@[rocq_alias dimsum.core.refines_meta.lhas_trace_thas_trace]
theorem lhas_trace_thas_trace (m : ModTrans EV) (σ : m.m_state) (xs : List EV)
    (P : m.m_state → Prop) :
    σ ~{m, xs}~>ₗ P ↔ ∃ ys, ys ⊆ list_to_trace xs ∧ σ ~{m, ys}~>ₜ P := by
  constructor
  · intro ht
    refine ⟨_,subtrace.refl _,?_⟩
    induction ht with
    | LTraceEnd h => exact TTraceEnd h .nil
    | @LTraceStep _ _ _ k _ _ hs _ he ih =>
      subst_vars
      refine TTraceStep hs ih ?_
      cases k <;> exact subtrace.refl _
  · rintro ⟨ys,he,ht⟩
    induction ht generalizing xs with
    | TTraceEnd hp hs =>
      have h := subtrace.trans hs he
      cases xs with
      | nil => exact LTraceEnd hp
      | cons a xs => cases h
    | @TTraceStep _ _ _ k _ _ hs _ g ih =>
      have h := subtrace.trans g he
      cases k with
      | some a =>
        cases xs with
        | nil => cases h
        | cons b xs =>
          cases h with
          | cons h' => exact LTraceStep (xs := xs) hs (fun y hy => ih y hy xs h') rfl
      | none => exact LTraceStep (xs := xs) hs (fun y hy => ih y hy xs h) rfl
    | TTraceAll _ g ih =>
      have h := subtrace.trans g he
      cases xs with
      | nil => cases h with | all_l a ha => exact ih a [] ha
      | cons b xs => cases h with | all_l a ha => exact ih a (b :: xs) ha

@[rocq_alias dimsum.core.refines_meta.trefines_lrefines]
theorem trefines_lrefines (m₁ m₂ : Module.{s,e} EV) : trefines m₁ m₂ → lrefines m₁ m₂ := by
  rintro ⟨hr⟩
  constructor
  intro xs ht
  obtain ⟨ys,he,h⟩ := (lhas_trace_thas_trace _ _ _ _).mp ht
  exact (lhas_trace_thas_trace _ _ _ _).mpr ⟨ys,he,hr _ h⟩

@[rocq_alias dimsum.core.refines_meta.lrefines_not_trefines]
theorem lrefines_not_trefines :
    ¬(∀ (EV : Type) (m₁ m₂ : Module.{0} EV), lrefines m₁ m₂ → trefines m₁ m₂) :=
  fun h => lrefines_not_srefines fun _ _ _ hr => trefines_srefines _ _ (h _ _ _ hr)

end DimSum
