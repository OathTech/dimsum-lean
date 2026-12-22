/-
DimSum, dimsum/filter_srefines.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Module
public import DimSum.SRefines
public import DimSum.Filter
public import DimSum.RefinementExamples

/-! Set refinement under filtering, including the nondeterministic counterexample. -/

@[expose] public section

namespace DimSum

namespace filter_example

@[rocq_alias dimsum.core.filter_srefines.filter_example.test_filter]
def test_filter (n : Nat) (k : Option Nat) : Prop :=
  (n = 1 ∧ (k = some 4 ∨ k = some 5)) ∨
  (n = 2 ∧ k = some 2) ∨ (n = 3 ∧ k = some 3)

private theorem first (k : Option Nat) :
    test_filter 1 k ↔ ∃ n, (n = 4 ∨ n = 5) ∧ k = some n := by
  constructor
  · rintro (⟨_,rfl | rfl⟩ | ⟨h,_⟩ | ⟨h,_⟩)
    · exact ⟨4,.inl rfl,rfl⟩
    · exact ⟨5,.inr rfl,rfl⟩
    · cases h
    · cases h
  · rintro ⟨_,(rfl | rfl),rfl⟩
    · exact .inl ⟨rfl,.inl rfl⟩
    · exact .inl ⟨rfl,.inr rfl⟩

private theorem second (k : Option Nat) : test_filter 2 k ↔ k = some 2 := by
  simp [test_filter]

private theorem third (k : Option Nat) : test_filter 3 k ↔ k = some 3 := by
  simp [test_filter]

-- Keep the state index syntactically at the transition's state type for dependent inversion.
local notation "state " n:max => @id (ModTrans.m_state _) (n : Nat)

@[rocq_alias dimsum.core.filter_srefines.filter_example.mod_ang_comm1_filter_traces]
theorem mod_ang_comm1_filter_traces (K : List (Event Nat) → Prop) :
    (state 0) ~{filter_trans mod_ang_comm1_trans test_filter, K}~>ₛ (fun _ => True) ↔
    K [] ∧ (K [Nb] ∨ ∃ n, (n = 4 ∨ n = 5) ∧ K [Vis n] ∧
      (K [Vis n,Nb] ∨
        (K [Vis n,Vis 2] ∧ K [Vis n,Vis 2,Nb] ∧ K [Vis n,Vis 3] ∧ K [Vis n,Vis 3,Nb]))) := by
  constructor
  · intro ht
    cases ht with
    | STraceEnd _ he => exact ⟨he.1,.inl he.2⟩
    | STraceStep hs ht he =>
      obtain ⟨hs,hr⟩ := hs
      cases hs
      obtain ⟨n,h4,rfl⟩ := (first _).mp hr
      refine ⟨he.1,.inr ⟨n,h4,he.2,?_⟩⟩
      cases ht (state 2) rfl with
      | STraceEnd _ hn => exact .inl hn.2
      | STraceStep hs h _ =>
        obtain ⟨hs,hr⟩ := hs
        cases hs
        obtain rfl := hr
        cases h (state 3) (.inl rfl) with
        | STraceEnd _ hn => exact .inl hn.2
        | STraceStep hs h₂ hv₂ =>
          obtain ⟨hs,hr⟩ := hs
          cases hs
          obtain rfl := (second _).mp hr
          cases h₂ (state 4) rfl with
          | STraceStep hs => obtain ⟨hs,_⟩ := hs; cases hs
          | STraceEnd _ hn₂ =>
            cases h (state 5) (.inr rfl) with
            | STraceEnd _ hn => exact .inl hn.2
            | STraceStep hs h₃ hv₃ =>
              obtain ⟨hs,hr⟩ := hs
              cases hs
              obtain rfl := (third _).mp hr
              cases h₃ (state 6) rfl with
              | STraceStep hs => obtain ⟨hs,_⟩ := hs; cases hs
              | STraceEnd _ hn₃ => exact .inr ⟨hv₂.2,hn₂.2,hv₃.2,hn₃.2⟩
  · rintro ⟨h,hn | ⟨n,h4,hv,h'⟩⟩
    · exact STraceEnd trivial ⟨h,hn⟩
    refine STraceStep (FilterStep (e' := some n) TAC1S1 ((first _).mpr ⟨n,h4,rfl⟩)) ?_ ⟨h,hv⟩
    rintro _ rfl
    rcases h' with hn | ⟨h₂,hn₂,h₃,hn₃⟩
    · exact STraceEnd trivial ⟨hv,hn⟩
    refine STraceStep (FilterStep (e' := none) TAC1S2 rfl) ?_ ⟨hv,hv⟩
    rintro _ (rfl | rfl)
    · refine STraceStep (FilterStep (e' := some 2) TAC1S3 ((second _).mpr rfl)) ?_ ⟨hv,h₂⟩
      rintro _ rfl
      exact STraceEnd trivial ⟨h₂,hn₂⟩
    · refine STraceStep (FilterStep (e' := some 3) TAC1S5 ((third _).mpr rfl)) ?_ ⟨hv,h₃⟩
      rintro _ rfl
      exact STraceEnd trivial ⟨h₃,hn₃⟩

@[rocq_alias dimsum.core.filter_srefines.filter_example.mod_ang_comm2_filter_traces]
theorem mod_ang_comm2_filter_traces (K : List (Event Nat) → Prop) :
    (state 0) ~{filter_trans mod_ang_comm2_trans test_filter, K}~>ₛ (fun _ => True) ↔
    K [] ∧ (K [Nb] ∨ ∃ n₁ n₂, (n₁ = 4 ∨ n₁ = 5) ∧ (n₂ = 4 ∨ n₂ = 5) ∧
      K [Vis n₁] ∧ K [Vis n₂] ∧ ∃ b₁ b₂ : Bool,
        (if b₁ then K [Vis n₁,Nb] else K [Vis n₁,Vis 2] ∧ K [Vis n₁,Vis 2,Nb]) ∧
        (if b₂ then K [Vis n₂,Nb] else K [Vis n₂,Vis 3] ∧ K [Vis n₂,Vis 3,Nb])) := by
  constructor
  · intro ht
    cases ht with
    | STraceEnd _ he => exact ⟨he.1,.inl he.2⟩
    | STraceStep hs h he =>
      obtain ⟨hs,hr⟩ := hs
      cases hs
      obtain rfl := hr
      refine ⟨he.1,?_⟩
      cases h (state 2) (.inl rfl) with
      | STraceEnd _ hn => exact .inl hn.2
      | STraceStep hs h₁ hv =>
        obtain ⟨hs,hr⟩ := hs
        cases hs
        obtain ⟨n₁,ha,rfl⟩ := (first _).mp hr
        cases h (state 5) (.inr rfl) with
        | STraceEnd _ hn => exact .inl hn.2
        | STraceStep hs h₂ hv' =>
          obtain ⟨hs,hr⟩ := hs
          cases hs
          obtain ⟨n₂,hb,rfl⟩ := (first _).mp hr
          refine .inr ⟨n₁,n₂,ha,hb,hv.2,hv'.2,?_⟩
          have hleft : ∃ b₁ : Bool,
              if b₁ then K [Vis n₁,Nb] else K [Vis n₁,Vis 2] ∧ K [Vis n₁,Vis 2,Nb] := by
            cases h₁ (state 3) rfl with
            | STraceEnd _ hn => exact ⟨true,hn.2⟩
            | STraceStep hs h' hv₂ =>
              obtain ⟨hs,hr⟩ := hs
              cases hs
              obtain rfl := (second _).mp hr
              cases h' (state 4) rfl with
              | STraceStep hs => obtain ⟨hs,_⟩ := hs; cases hs
              | STraceEnd _ hn => exact ⟨false,hv₂.2,hn.2⟩
          obtain ⟨b₁,hl⟩ := hleft
          cases h₂ (state 6) rfl with
          | STraceEnd _ hn => exact ⟨b₁,true,hl,hn.2⟩
          | STraceStep hs h' hv₃ =>
            obtain ⟨hs,hr⟩ := hs
            cases hs
            obtain rfl := (third _).mp hr
            cases h' (state 7) rfl with
            | STraceStep hs => obtain ⟨hs,_⟩ := hs; cases hs
            | STraceEnd _ hn => exact ⟨b₁,false,hl,hv₃.2,hn.2⟩
  · rintro ⟨h,hn | ⟨n₁,n₂,ha,hb,hv,hv',b₁,b₂,hl,hr⟩⟩
    · exact STraceEnd trivial ⟨h,hn⟩
    refine STraceStep (FilterStep (e' := none) TAC2S1 rfl) ?_ ⟨h,h⟩
    rintro _ (rfl | rfl)
    · refine STraceStep (FilterStep (e' := some n₁) TAC2S2 ((first _).mpr ⟨n₁,ha,rfl⟩)) ?_ ⟨h,hv⟩
      rintro _ rfl
      cases b₁
      · obtain ⟨h₂,hn₂⟩ := hl
        refine STraceStep (FilterStep (e' := some 2) TAC2S3 ((second _).mpr rfl)) ?_ ⟨hv,h₂⟩
        rintro _ rfl
        exact STraceEnd trivial ⟨h₂,hn₂⟩
      · exact STraceEnd trivial ⟨hv,hl⟩
    · refine STraceStep (FilterStep (e' := some n₂) TAC2S5 ((first _).mpr ⟨n₂,hb,rfl⟩)) ?_ ⟨h,hv'⟩
      rintro _ rfl
      cases b₂
      · obtain ⟨h₃,hn₃⟩ := hr
        refine STraceStep (FilterStep (e' := some 3) TAC2S6 ((third _).mpr rfl)) ?_ ⟨hv',h₃⟩
        rintro _ rfl
        exact STraceEnd trivial ⟨h₃,hn₃⟩
      · exact STraceEnd trivial ⟨hv',hr⟩

@[rocq_alias dimsum.core.filter_srefines.filter_example.mod_ang_comm2_filter_not_refines_mod_ang_comm1_filter]
theorem mod_ang_comm2_filter_not_refines_mod_ang_comm1_filter :
    ¬srefines (filter_mod mod_ang_comm2 test_filter) (filter_mod mod_ang_comm1 test_filter) := by
  intro hr
  let K := fun xs : List (Event Nat) => xs = [] ∨
    xs = [Vis 4] ∨ xs = [Vis 4,Vis 2] ∨ xs = [Vis 4,Vis 2,Nb] ∨
    xs = [Vis 5] ∨ xs = [Vis 5,Vis 3] ∨ xs = [Vis 5,Vis 3,Nb]
  have ht := (mod_ang_comm2_filter_traces K).mpr (by
    refine ⟨.inl rfl,.inr ⟨4,5,.inl rfl,.inr rfl,?_,?_,false,false,?_⟩⟩ <;> simp [K])
  obtain ⟨_,hn | ⟨n,hn,_,hb⟩⟩ := (mod_ang_comm1_filter_traces K).mp (hr.sref_subset K ht)
  · simp [K] at hn
  rcases hn with rfl | rfl <;> simp [K] at hb

end filter_example

universe e₁ e₂
variable {EV₁ : Type e₁} {EV₂ : Type e₂}

@[rocq_alias dimsum.core.filter_srefines.filter_trace_rel]
inductive filter_trace_rel (R : EV₁ → Option EV₂ → Prop) :
    List (Event EV₁) → List (Event EV₂) → Prop where
  | FTRNil : filter_trace_rel R [] []
  | FTREnd : filter_trace_rel R [Nb] [Nb]
  | FTRStep (k : EV₁) (k' : Option EV₂) (xs : List (Event EV₁)) (ys : List (Event EV₂)) :
      R k k' → filter_trace_rel R xs ys →
      filter_trace_rel R (Vis k :: xs) ((Vis <$> k').toList ++ ys)
  | FTRUb (ys : List (Event EV₂)) : filter_trace_rel R [Ub] ys

attribute [rocq_alias dimsum.core.filter_srefines.FTRNil] filter_trace_rel.FTRNil
attribute [rocq_alias dimsum.core.filter_srefines.FTREnd] filter_trace_rel.FTREnd
attribute [rocq_alias dimsum.core.filter_srefines.FTRStep] filter_trace_rel.FTRStep
attribute [rocq_alias dimsum.core.filter_srefines.FTRUb] filter_trace_rel.FTRUb
export filter_trace_rel (FTRNil FTREnd FTRStep FTRUb)

@[rocq_alias dimsum.core.filter_srefines.mod_filter_to_mod]
theorem mod_filter_to_mod (m : ModTrans EV₁) (R : EV₁ → Option EV₂ → Prop)
    (σ : (filter_trans m R).m_state) (K : List (Event EV₂) → Prop)
    (P : (filter_trans m R).m_state → Prop) :
    σ ~{filter_trans m R, K}~>ₛ P →
      σ ~{m, fun xs => ∃ ys, filter_trace_rel R xs ys ∧ K ys}~>ₛ P := by
  intro h
  induction h with
  | STraceEnd hp he => exact STraceEnd hp ⟨⟨[],FTRNil,he.1⟩,⟨[Nb],FTREnd,he.2⟩⟩
  | @STraceStep σ K Q P k hs _ he ih =>
    cases hs with
    | FilterStep hs hr =>
      rename_i e
      refine STraceStep hs ?_ ⟨⟨[],FTRNil,he.1⟩,?_⟩
      · intro y hy
        refine shas_trace_mono _ _ _ _ _ (ih y hy) ?_ (fun _ => id)
        rintro xs ⟨ys,hrel,hk⟩
        cases e with
        | none => obtain rfl := hr; exact ⟨ys,hrel,hk⟩
        | some e => exact ⟨_,FTRStep e k xs ys hr hrel,hk⟩
      · cases e with
        | none => exact ⟨[],FTRNil,he.1⟩
        | some e =>
          refine ⟨_,FTRStep e k [] [] hr FTRNil,?_⟩
          rw [List.append_nil]
          exact he.2

@[rocq_alias dimsum.core.filter_srefines.mod_to_mod_filter]
theorem mod_to_mod_filter (m : ModTrans EV₁) (R : EV₁ → Option EV₂ → Prop) (σ : m.m_state)
    (K : List (Event EV₁) → Prop) (L : List (Event EV₂) → Prop) (P : m.m_state → Prop)
    (hR : ∀ k k' k'', R k k' → R k k'' → k' = k'') :
    σ ~{m, K}~>ₛ P → (∀ xs, K xs → ∃ ys, filter_trace_rel R xs ys ∧ L ys) →
      σ ~{filter_trans m R, L}~>ₛ P := by
  intro ht
  induction ht generalizing L with
  | STraceEnd hp he =>
    intro h
    obtain ⟨_,h₀,k₀⟩ := h [] he.1
    obtain ⟨_,hn,kn⟩ := h [Nb] he.2
    cases h₀
    cases hn
    exact STraceEnd hp ⟨k₀,kn⟩
  | @STraceStep σ K Q P k hs _ he ih =>
    intro h
    obtain ⟨_,h₀,k₀⟩ := h [] he.1
    cases h₀
    cases k with
    | some k =>
      obtain ⟨_,h₁,k₁⟩ := h [Vis k] he.2
      cases h₁ with
      | FTRStep _ k' _ _ hr htail =>
        cases htail
        rw [List.append_nil] at k₁
        refine STraceStep (FilterStep hs hr) ?_ ⟨k₀,k₁⟩
        intro y hy
        apply ih y hy
        intro xs hx
        obtain ⟨_,h₂,k₂⟩ := h (Vis k :: xs) hx
        cases h₂ with
        | FTRStep _ k'' _ ys hr' hrest =>
          obtain rfl := hR k k' k'' hr hr'
          exact ⟨ys,hrest,k₂⟩
    | none =>
      refine STraceStep (FilterStep (e' := none) hs rfl) ?_ ⟨k₀,k₀⟩
      exact fun y hy => ih y hy L h

@[rocq_alias dimsum.core.filter_srefines.mod_filter_srefines]
theorem mod_filter_srefines (m₁ m₂ : Module EV₁) (R : EV₁ → Option EV₂ → Prop)
    (hR : ∀ k k' k'', R k k' → R k k'' → k' = k'') :
    srefines m₁ m₂ → srefines (filter_mod m₁ R) (filter_mod m₂ R) := by
  rintro ⟨hr⟩
  constructor
  intro K h
  have h₁ := mod_filter_to_mod m₁.m_trans R _ K _ h
  exact mod_to_mod_filter m₂.m_trans R _ _ K _ hR (hr _ h₁) (fun _ => id)

end DimSum
