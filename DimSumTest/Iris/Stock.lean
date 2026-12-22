import DimSum.Iris.Sim
import Iris.Instances.Lib.GhostVar
import Iris.Instances.Lib.FUpd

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

end DimSumTest.Stock
