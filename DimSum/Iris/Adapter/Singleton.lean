/-
Singleton lifting for constant resources, invariant masks and credits.
A function on a singleton carries the original resource at a larger universe.
-/
module

public import Iris.Algebra.Functions

/-! Extending a small resource to the signature universe preserves all frames. -/

@[expose] public section
namespace DimSum.IrisAdapter
open Iris Iris.ORA
local stepindex Nat
universe u v
variable {A : Type v}

/-- Every function used as a frame is the constant function at its only value. -/
theorem singleton_eta (f : PUnit.{u+1} → A) : (fun _ => f .unit) = f := by
  funext i
  cases i
  rfl

variable [UORA A]

theorem singleton_dist (n : Nat) (a b : A) :
    ((fun _ : PUnit.{u+1} => a) ≡{n}≡ (fun _ => b)) ↔ (a ≡{n}≡ b) :=
  ⟨fun h => h .unit, fun h _ => h⟩

theorem singleton_op (a b : A) :
    (fun _ : PUnit.{u+1} => a) • (fun _ => b) = fun _ => a • b := rfl

theorem singleton_unit : (unit : PUnit.{u+1} → A) = fun _ => unit := rfl

theorem singleton_core (a : A) :
    core (fun _ : PUnit.{u+1} => a) = fun _ => core a := rfl

theorem singleton_valid (a : A) :
    (✓ (fun _ : PUnit.{u+1} => a)) ↔ ✓ a := ⟨fun h => h .unit,fun h _ => h⟩

theorem singleton_validN (n : Nat) (a : A) :
    (✓{n} (fun _ : PUnit.{u+1} => a)) ↔ ✓{n} a := ⟨fun h => h .unit,fun h _ => h⟩

theorem singleton_order (a b : A) :
    ((fun _ : PUnit.{u+1} => a) ≼ₒ (fun _ => b)) ↔ a ≼ₒ b :=
  ⟨fun h => h .unit,fun h _ => h⟩

theorem singleton_included (a b : A) :
    ((fun _ : PUnit.{u+1} => a) ≼ (fun _ => b)) ↔ a ≼ b := by
  constructor
  · rintro ⟨z,h⟩
    exact ⟨z .unit,congrFun h .unit⟩
  · rintro ⟨z,rfl⟩
    exact ⟨fun _ => z,rfl⟩

theorem singleton_updateP (a : A) (P : A → Prop) :
    ((fun _ : PUnit.{u+1} => a) ~~>: fun f => P (f .unit)) ↔ a ~~>: P := by
  constructor
  · intro h
    apply UpdateP.total.mpr
    intro n z hv
    obtain ⟨f,hf,hv'⟩ := UpdateP.total.mp h n (fun _ => z) (fun _ => hv)
    exact ⟨f .unit,hf,hv' .unit⟩
  · intro h
    exact discreteFun_updateP (P := fun _ => P) (fun _ => h) (fun _ hf => hf .unit)

end DimSum.IrisAdapter
