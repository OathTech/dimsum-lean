module

public import DimSum.Filter
public import DimSumTest.TRefines

@[expose] public section

namespace DimSumTest.Filter

open DimSum DimSumTest.TRefines

def choose (k : Nat) (e : Option Bool) := k = 7 ∧ (e = none ∨ e = some true)

example : (filter_trans two choose).m_step true none (true = ·) :=
  FilterStep emit ⟨rfl,.inl rfl⟩
example : (filter_trans two choose).m_step true (some true) (true = ·) :=
  FilterStep emit ⟨rfl,.inr rfl⟩

example : filtered_trace.{0,0,0} choose (tcons 7 tnil) ⊆ tnil :=
  .all_l (⟨⟨none,rfl,.inl rfl⟩⟩ : ULift.{0} (Subtype (choose 7))) .nil
example : filtered_trace.{0,0,0} choose (tcons 7 tnil) ⊆ tcons true tnil :=
  .all_l (⟨⟨some true,rfl,.inr rfl⟩⟩ : ULift.{0} (Subtype (choose 7))) (.cons .nil)

-- A blocked emission gives the empty universal choice.
example : filtered_trace.{1,0,0} choose (tcons 8 tnil) ≈ tnb := by
  refine ⟨tnb_sub _,.all_r ?_⟩
  rintro ⟨⟨_,he,_⟩⟩
  cases he

example (mi ms : Module.{1,0} Nat) (h : trefines mi ms) :
    trefines (filter_mod mi choose) (filter_mod ms choose) :=
  filter_mod_trefines choose mi ms h

example (mi ms : Module.{0,0} Nat) (R : Nat → Option Type → Prop) (h : trefines mi ms) :
    trefines (filter_mod mi R) (filter_mod ms R) :=
  mod_filter_trefines' R mi ms h

#print axioms DimSum.filtered_trace_mono
#print axioms DimSum.tmod_filter_to_mod
#print axioms DimSum.filter_mod_trefines
#print axioms DimSum.mod_filter_trefines'

end DimSumTest.Filter
