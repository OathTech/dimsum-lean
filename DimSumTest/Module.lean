module

public import DimSum.Module

@[expose] public section

namespace DimSumTest.Module

open DimSum

-- A silent step may have an arbitrary successor predicate.
def silent : ModTrans Nat := ⟨fun (_ : Bool) e _ => e = none⟩

example : VisNoAng silent := ⟨fun _ _ _ h => by cases h⟩
example : silent.m_step false none (fun _ => False) := rfl
example : silent.m_step false none (fun _ => True) := rfl

-- The same freedom on a visible transition contradicts the class.
def visible : ModTrans Nat := ⟨fun (_ : Bool) e _ => e = some 0⟩

example : ¬VisNoAng visible := by
  intro h
  obtain ⟨σ,hσ⟩ := h.vis_no_all false 0 (fun _ => False) rfl
  exact (hσ σ).mpr rfl

example (x : Nat) : (¡ x : Option (io_event Nat)) = some (Outgoing,x) := rfl
example (x : Nat) : (¿ x : Option (io_event Nat)) = some (Incoming,x) := rfl

-- The decision procedure is opaque, as it is after Qed.
example : decide (Prog = Env) = false := by
  fail_if_success with_unfolding_all rfl
  exact decide_eq_false (by intro h; cases h)

-- The state type itself may have elements that are types.
example : Module.{1,0} Nat := ⟨⟨fun (_ : Type) _ _ => False⟩, Nat⟩

end DimSumTest.Module
