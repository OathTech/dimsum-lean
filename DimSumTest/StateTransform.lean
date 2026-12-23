module

public import DimSum.StateTransform
public import DimSumTest.TRefines

@[expose] public section

namespace DimSumTest.StateTransform

open DimSum DimSumTest.TRefines

local instance : StateTransformWf two Eq where
  stwf_fun _ _ _ h g := h.symm.trans g
  stwf_exist _ _ y _ _ _ _ _ := ⟨y,rfl⟩

def onlyFalse (_ : Unit) (x : two.m_state) := x = false

example : ¬StateTransformWf two onlyFalse := by
  intro h
  obtain ⟨_,he⟩ := h.stwf_exist () false true none _ delay rfl rfl
  cases he

-- Only the implementation relation must be well formed.
example : trefines (state_transform_mod run Eq false) (state_transform_mod run onlyFalse ()) :=
  state_transform_mod_trefines run run Eq onlyFalse false () (trefines.refl _) rfl rfl

def tag (x : Bool × Unit) : two.m_state := x.1

example : (true,()) -{state_transform_trans two (fun x y => y = tag x), some 7}->ₛ
    (fun x => x.1 = true) := by
  apply steps_spec_tstep_s; dsimp only
  refine ⟨some 7,rfl,?_⟩
  apply steps_spec_step_end _ _ _ _ _ emit
  rintro _ rfl x hx
  exact hx.symm

#print axioms DimSum.mod_state_transform_vis_no_all
#print axioms DimSum.mod_state_transform_nil
#print axioms DimSum.state_transform_mod_trefines
#print axioms DimSum.state_transform_tstep_s

end DimSumTest.StateTransform
