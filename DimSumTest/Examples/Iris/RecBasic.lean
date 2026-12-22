module

public import DimSum.Examples.Iris.RecBasic

@[expose] public section

noncomputable section
namespace DimSumTest.Hotpot.RecBasic
open DimSum DimSum.Examples Iris Iris.Std Iris.BI Iris.ORA Iris.Std.PartialMap

open DimSum.IrisAdapter
local stepindex Nat
attribute [local instance] default_rec_label_params

-- The heap is unital, but the function table is an agreement camera.
example : GFunctor.{2,2,2} := by
  fail_if_success let _ := inferInstanceAs (UCMRA fnsUR)
  fail_if_success let _ := inferInstanceAs (CMRA (ULift.{2} fnsUR))
  fail_if_success exact ⟨constantRF fnsUR⟩
  exact ⟨constantRF (Agree (ULift.{2} (GMap Ident FnDef)))⟩

abbrev combined := toBundled («dimsumΣ».{1} ++ «recΣ».{2})

example : DimsumPreG combined := inferInstance
example : RecPreGS combined := inferInstance

local bi (IProp combined)

example [RecGS combined] : rec_fn_mapsto (GF := combined) = rec_fn_mapsto_def := by
  fail_if_success with_unfolding_all rfl
  fail_if_success exact rec_fn_mapsto_unseal
  exact DimSum.Examples.rec_fn_mapsto_unseal

theorem table_reopen (fns : GMap Ident FnDef) (f : Ident) :
    ⊢ |==> ∃ gs : RecGS combined, @rec_inv _ combined gs ∅ ∗
      @rec_fn_mapsto _ combined gs f (fns !! f) ∗ @rec_fn_auth _ combined gs fns := by
  imod recgs_alloc fns with ⟨%gs,hi,#ht⟩
  letI : RecGS combined := gs
  imodintro
  iexists gs
  iframe hi ht
  iapply rec_fn_intro f _ fns rfl $$ ht

example [RecGS combined] (l : Loc) (v : RecVal) : (l ↦ v) ⊢@{IProp combined} l ↦ v := .rfl
example [RecGS combined] (f : Ident) (fn : Option FnDef) : (f ↪ fn) ⊢@{IProp combined} f ↪ fn := .rfl

#print axioms agreeUp_down
#print axioms agreeDown_up
#print axioms agreeUp_validN
#print axioms array_app
#print axioms array_insert
#print axioms array_lookup_is_Some
#print axioms array_dom_eq
#print axioms zero_block_array
#print axioms big_sepM_array_cons
#print axioms rec_fn_lookup
#print axioms recgs_alloc
#print axioms table_reopen

end DimSumTest.Hotpot.RecBasic
