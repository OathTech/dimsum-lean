module

public import DimSum.TRefines

@[expose] public section

namespace DimSumTest.TRefines

open DimSum

@[instance_reducible] def two : ModTrans Nat := ⟨fun (x : Bool) e Q =>
  e = (if x then some 7 else none) ∧ Q = (true = ·)⟩

theorem delay : two.m_step false none (true = ·) := ⟨rfl,rfl⟩
theorem emit : two.m_step true (some 7) (true = ·) := ⟨rfl,rfl⟩

theorem delayed_emit : false ~{two, tcons 7 tnil}~>ₜ (true = ·) := by
  apply TTraceStepNone
  · exact delay
  rintro _ rfl
  apply TTraceStepSome
  · exact emit
  rintro _ rfl
  exact TTraceEnd rfl .nil

example : ∃ n, false ~{two, tcons 7 tnil, n}~>ₜ (true = ·) :=
  (thas_trace_n two _ _ _).mp delayed_emit

example : false ~{two, tcons 7 tnil}~>ₜ (fun x => x ~{two, tnil}~>ₜ (true = ·)) :=
  thas_trace_app_inv (tcons 7 tnil) tnil two _ _ delayed_emit

example : false -{two, some 7}->ₛ (true = ·) := by
  apply (steps_spec_has_trace two _ _ _).mpr
  apply TTraceStepNone _ _ _ _ _ delay
  rintro _ rfl
  exact TTraceEnd ⟨_,emit,fun _ => id⟩ .nil

example : false -{two}-> (fun b k Q => b ∧ k = some 7 ∧ Q true) := by
  apply steps_impl_step_next
  rintro _ _ ⟨rfl,rfl⟩
  refine ⟨true,rfl,rfl,?_⟩
  apply steps_impl_step_end
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨rfl,rfl,rfl⟩

-- Universal and existential branching on the empty type have opposite bounds.
example (xs : Trace Nat) : tub ⊆ xs ∧ xs ⊆ tnb := ⟨tub_sub xs,tnb_sub xs⟩
example : ¬ (tnil ⊆ (tub : Trace Nat)) := by
  intro h
  cases h with | ex_r i _ => cases i

example : false ~{two, tnb}~>ₜ (fun _ => False) := by
  apply thas_trace_all
  intro i
  cases i

def stop : Module Nat := ⟨⟨fun (_ : Unit) _ _ => False⟩,()⟩
abbrev run : Module Nat := ⟨two,false⟩

theorem stop_below (xs : Trace Nat) (h : () ~{stop.m_trans, xs}~>ₜ -) : tnil ⊆ xs := by
  refine subtrace_under_tall _ _ _ (thas_trace_inv _ _ _ _ h) ?_
  rintro _ (⟨he,_⟩ | ⟨_,_,_,hs,_⟩)
  · exact he
  exact False.elim hs

example : trefines stop run := ⟨fun xs h => TTraceEnd trivial (stop_below xs h)⟩
example : ¬trefines run stop := by
  intro h
  have ht := h.tref_subset (tcons 7 tnil)
    (thas_trace_mono _ _ _ _ _ delayed_emit (subtrace.refl _) (fun _ _ => trivial))
  cases stop_below _ ht

example (xs : Trace Nat) (n : Ordinal) (h : () ~{stop.m_trans, xs, n}~>ₜ -) : tnil ⊆ xs := by
  refine subtrace_under_tall _ _ _ (tnhas_trace_inv _ _ _ _ _ h) ?_
  rintro _ (⟨he,_⟩ | ⟨_,_,_,_,hs,_⟩)
  · exact he
  exact False.elim hs

-- A choice over all small types with a state at the next universe.
example (m : ModTrans.{1,0} Nat) (x : m.m_state) :
    x ~{m, tall Type (fun _ => tnil)}~>ₜ - := by
  apply thas_trace_all
  exact fun _ => TTraceEnd trivial .nil

#print axioms DimSum.subtrace_preorder
#print axioms DimSum.thas_trace_app_inv
#print axioms DimSum.thas_trace_n
#print axioms DimSum.trefines_preorder
#print axioms DimSum.steps_spec_has_trace
#print axioms DimSum.steps_impl_step_trans
#print axioms DimSum.steps_impl_elim_n
#print axioms DimSum.steps_impl_submodule

end DimSumTest.TRefines
