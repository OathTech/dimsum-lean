import DimSum.Examples.RecToAsm2
import DimSumTest.Iris.Stock

noncomputable section
namespace DimSumTest.RecToAsm2
open DimSum DimSum.Examples DimSum.IrisAdapter Iris Iris.Std Iris.Std.PartialMap Iris.BI Iris.ORA
local stepindex Nat
attribute [local instance] default_rec_label_params

theorem f2i_dist_eq (n : Nat) (x y : GMap Ident Int) : x ≡{n}≡ y ↔ x = y :=
  ⟨fun h => OFE.Discrete.discrete h,fun h => h.dist⟩

-- Cancellation of the entire product is needed when closing either wrapper.
theorem wrapper_cancel (x : rec_to_asmUR) : CoreCancelable x :=
  prod_total_core_cancelable x (h₂ := prod_total_core_cancelable _ (h₂ := prod_total_core_cancelable _))

abbrev sigR2A := DimSumTest.Stock.combined rec_to_asmUR

example : DimsumPreG sigR2A := inferInstance
example : SatG sigR2A rec_to_asmUR := inferInstance

theorem reopen (P : UPred rec_to_asmUR) (hs : satisfiable P) :
    ⊢@{IProp sigR2A} |==> ∃ γ : SatName rec_to_asmUR, ⌈{sat γ}⌉ ∗ ⌈P @ᵂ sat γ⌉ := by
  letI := wrapper_cancel
  exact DimSumTest.Stock.reopen P hs

section Trade
variable {GF : BundledGFunctors.{2,2,2}} [SatG GF rec_to_asmUR]
  (γ₁ γ₂ : SatName rec_to_asmUR)
local bi (IProp GF)

theorem trade_lookup (f2i : GMap Ident Int) (f : Ident) (i : Int) :
    ⊢ r2a_f2i_trader (sat γ₁) (sat γ₂) -∗ ⌈r2a_f2i_full f2i @ᵂ sat γ₂⌉ -∗
      ⌈r2a_f2i_incl (<[f := i]>∅) ∅ @ᵂ sat γ₁⌉ -∗ ⌜f2i !! f = some i⌝ := by
  iintro ht hf hi
  ihave hi := r2a_f2i_trade_incl (sat (GF := GF) γ₁) (sat γ₂) _ _ $$ ht hi
  ihave %he := r2a_f2i_full_singleton f2i f i ∅ $$ hf hi
  ipureintro
  exact he

end Trade

#print axioms f2i_dist_eq
#print axioms wrapper_cancel
#print axioms reopen
#print axioms trade_lookup
#print axioms DimSum.Examples.r2a_shared_alloc_big
#print axioms DimSum.Examples.r2a_shared_lookup_big
#print axioms DimSum.Examples.r2a_f2i_incl_union
#print axioms DimSum.Examples.f2i_fns_ins_wf_not_in_ins
#print axioms DimSum.Examples.f2i_fns_ins_wf_not_in_fns

end DimSumTest.RecToAsm2
