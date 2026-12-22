module

public import DimSum.Iris.Sim
public import DimSumTest.Iris.Sat
public import Iris.Instances.Lib.GhostVar
public import Iris.Instances.Lib.FUpd

@[expose] public section

/-! The stock and adapted APIs coexist. Test the exact large inputs at the dependency boundary. -/

noncomputable section
namespace DimSumTest.Stock

open DimSum Iris
local stepindex Nat

example : GFunctor.{2,2,2} := by
  fail_if_success let _ := Iris.GhostVarF MStateVarType.{1}
  exact ⟨IrisAdapter.GhostVarF MStateVarType.{1}⟩

example (A : Type) : (⟨IrisAdapter.GhostVarF A⟩ : GFunctor.{0,0,0}) = ⟨Iris.GhostVarF A⟩ :=
  rfl

example (GF : BundledGFunctors.{2,2,2}) [DimsumPreG GF] :
    IrisAdapter.InvGpreS GF := by
  fail_if_success let _ := Iris.InvGpreS GF
  fail_if_success let _ := @Iris.fupd_finally_soundness GF
  exact DimsumPreG.dimsum_pre_invG

example (GF : BundledGFunctors.{0,0,0}) [Iris.InvGpreS GF] :
    Iris.InvGpreS GF := by
  let _ := @Iris.fupd_finally_soundness GF
  infer_instance

section mixed
open DimSum.IrisAdapter Iris.BI Iris.ORA
variable {M : Type} [UCMRA M]

example : GFunctor.{2,2,2} := by
  fail_if_success exact ⟨constantRF (Auth M)⟩
  exact ⟨constantRF (PUnit.{3} → Auth M)⟩

abbrev combined (M : Type) [UCMRA M] := toBundled («dimsumΣ».{1} ++ «satLiftΣ».{0,2} M)

example : DimsumPreG (combined M) := inferInstance
example : SatG (combined M) M := inferInstance

theorem reopen [ORA.Discrete M] [∀ x : M, CoreCancelable x] (P : UPred M)
    (hs : satisfiable P) :
    ⊢@{IProp (combined M)} |==> ∃ γ : SatName M, ⌈{sat γ}⌉ ∗ ⌈P @ᵂ sat γ⌉ :=
  DimSumTest.Sat.open_close_open P hs

#print axioms reopen

end mixed

end DimSumTest.Stock
