module

public import DimSum.Product
public import DimSumTest.TRefines

@[expose] public section

namespace DimSumTest.Product

open DimSum DimSumTest.TRefines

example : (true,true) ~{product_trans two two, tcons (some 7,some 7) tnil}~>ₜ - := by
  refine TTraceStepSome _ _ _ _ _ _ (ProductStepBoth emit emit) ?_
  exact fun _ _ => TTraceEnd trivial .nil

example (m₁ m₂ : Module.{0,0} Nat) (m₁' m₂' : Module.{0,0} Nat)
    (h₁ : trefines m₁ m₁') (h₂ : trefines m₂ m₂') :
    trefines (product_mod m₁ m₂) (product_mod m₁' m₂') :=
  product_mod_trefines m₁ m₁' m₂ m₂' h₁ h₂

example (m₁ m₂ : Module.{1,0} Nat) (m₁' m₂' : Module.{1,0} Nat)
    (h₁ : trefines m₁ m₁') (h₂ : trefines m₂ m₂') :
    trefines (product_mod m₁ m₂) (product_mod m₁' m₂') :=
  product_mod_trefines' m₁ m₁' m₂ m₂' h₁ h₂

def hide : map_mod_fn Nat Bool Unit :=
  fun _ e k _ ok => e = 7 ∧ k = none ∧ ok = false

-- A successful match can erase the event and leave the map in its failure state.
example : (true,((),true)) -{map_trans two hide, none}->ₛ (fun x => x.2.2 = false) := by
  apply steps_spec_tstep_s; dsimp only
  refine ⟨some 7,none,(),false,⟨rfl,rfl,rfl⟩,rfl,?_⟩
  exact steps_spec_step_end two true _ _ _ emit fun _ _ => rfl

example : (true,((),false)) -{map_trans two hide, none}->ₛ (fun _ => False) := by
  apply steps_spec_tstep_s; dsimp only
  exact ⟨rfl,trivial⟩

example : (true,((),true)) -{map_trans two hide}-> (fun _ k _ => k = none) := by
  apply steps_impl_tstep_i; dsimp only
  apply steps_impl_step_end
  rintro _ _ ⟨rfl,rfl⟩ k _ _ ⟨_,he,_⟩ _ _ _
  exact ⟨true,rfl,fun _ => he⟩

example (m : ModTrans Nat) [VisNoAng m] : VisNoAng (map_trans m hide) := inferInstance

example (m : ModTrans Nat) (x : m.m_state) :
    (x,x) -{product_trans m m}-> (fun _ _ _ => True) := by
  apply steps_impl_tstep_i; dsimp only
  apply steps_impl_end
  exact fun _ _ _ => ⟨_,rfl,fun _ => trivial⟩

example (m : ModTrans Nat) (x : m.m_state) :
    x -{filter_trans m (fun _ (_ : Option Bool) => True), none}->ₛ (fun _ => True) := by
  apply steps_spec_tstep_s; dsimp only
  exact ⟨none,rfl,steps_spec_end _ _ _ trivial⟩

#print axioms DimSum.tmod_product_to_mods
#print axioms DimSum.tmods_to_mod_product
#print axioms DimSum.product_mod_trefines
#print axioms DimSum.product_mod_trefines'
#print axioms DimSum.map_mod_trefines
#print axioms DimSum.map_trans_step_i
#print axioms DimSum.map_trans_step_s

end DimSumTest.Product
