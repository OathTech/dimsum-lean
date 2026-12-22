/-
DimSum support for the Iris-Lean pin at dd3afcc7.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Iris.Adapter
public import Iris.Algebra.Agree

/-! Moving a non-unital agreement camera into a larger signature. -/

@[expose] public section

namespace DimSum.IrisAdapter
open Iris Iris.OFE Iris.ORA
local stepindex Nat
universe u v

variable {A : Type u} [OFE A]

def agreeUp : Agree A -C> Agree (ULift.{v} A) := Agree.map (uliftUpHom (α := A))
def agreeDown : Agree (ULift.{v} A) -C> Agree A := Agree.map (uliftDownHom (α := A))

theorem agreeUp_toAgree (a : A) :
    agreeUp.{u,v} (toAgree a) = toAgree (ULift.up a) :=
  Agree.map_toAgree

theorem agreeDown_up (x : Agree A) : agreeDown (agreeUp.{u,v} x) = x := by
  unfold agreeDown agreeUp
  rw [← Agree.map_compose]
  exact Agree.map_id _

theorem agreeUp_down (x : Agree (ULift.{v} A)) : agreeUp (agreeDown x) = x := by
  unfold agreeDown agreeUp
  rw [← Agree.map_compose]
  exact Agree.map_id _

theorem agreeUp_validN (n : Nat) (x : Agree A) : ✓{n} (agreeUp.{u,v} x) ↔ ✓{n} x := by
  constructor
  · intro hx
    have h := agreeDown.validN hx
    rwa [agreeDown_up] at h
  exact fun hx => agreeUp.validN hx

end DimSum.IrisAdapter
