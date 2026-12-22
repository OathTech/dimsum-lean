/-
DimSum support for the Iris-Lean pin at dd3afcc7.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Iris.Adapter
public import DimSum.Iris.Adapter.Singleton
public import Iris.ProofMode

/-! Constant resources in a signature at a different universe level.

The stored carrier is isomorphic to the original unital algebra. Both
directions of the isomorphism apply to arbitrary frames. -/

@[expose] public section

namespace DimSum.IrisAdapter
open Iris Iris.BI Iris.OFE Iris.ORA
local stepindex Nat
universe u v

class ConstantG (GF : BundledGFunctors.{v,v,v}) (A : Type u) [UCMRA A] where
  Carrier : Type v
  [cmra : UCMRA Carrier]
  store : A → Carrier
  read : Carrier → A
  read_store (x) : read (store x) = x
  store_read (x) : store (read x) = x
  store_op (x y) : store (x • y) = store x • store y
  store_unit : store unit = unit
  store_core (x) : store (core x) = core (store x)
  store_validN (n x) : ✓{n} (store x) ↔ ✓{n} x
  store_dist (n x y) : (store x ≡{n}≡ store y) ↔ (x ≡{n}≡ y)
  elem : ElemG GF (constantRF Carrier)

attribute [reducible,instance] ConstantG.cmra
attribute [reducible] ConstantG.elem

namespace ConstantG
variable {A : Type u} [UCMRA A]

@[instance_reducible]
def direct {GF : BundledGFunctors.{u,u,u}} (h : ElemG GF (constantRF A)) : ConstantG GF A where
  Carrier := A
  store := id
  read := id
  read_store _ := rfl
  store_read _ := rfl
  store_op _ _ := rfl
  store_unit := rfl
  store_core _ := rfl
  store_validN _ _ := .rfl
  store_dist _ _ _ := .rfl
  elem := h

@[instance_reducible]
def lifted {GF : BundledGFunctors.{max u v,max u v,max u v}}
    (h : ElemG GF (constantRF (PUnit.{v+1} → A))) : ConstantG GF A where
  Carrier := PUnit.{v+1} → A
  store x _ := x
  read f := f .unit
  read_store _ := rfl
  store_read := singleton_eta
  store_op x y := (singleton_op x y).symm
  store_unit := singleton_unit.symm
  store_core x := (singleton_core x).symm
  store_validN := singleton_validN
  store_dist := singleton_dist
  elem := h

section
variable {GF : BundledGFunctors.{v,v,v}} [g : ConstantG GF A]

theorem store_valid (x : A) : ✓ (g.store x) ↔ ✓ x := by
  simp only [valid_iff_validN,g.store_validN]

theorem store_included (x y : A) : g.store x ≼ g.store y ↔ x ≼ y := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨g.read z,?_⟩
    have eq : g.store y = g.store (x • g.read z) := by rw [g.store_op,g.store_read,h]
    simpa only [g.read_store] using congrArg g.read eq
  · rintro ⟨z,rfl⟩
    exact ⟨g.store z,g.store_op _ _⟩

theorem store_includedN (n : Nat) (x y : A) : g.store x ≼{n} g.store y ↔ x ≼{n} y := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨g.read z,(g.store_dist n _ _).mp ?_⟩
    rw [g.store_op,g.store_read]
    exact h
  · rintro ⟨z,h⟩
    refine ⟨g.store z,?_⟩
    rw [← g.store_op]
    exact (g.store_dist n _ _).mpr h

theorem store_updateP (x : A) (P : A → Prop) :
    (g.store x ~~>: fun y => P (g.read y)) ↔ x ~~>: P := by
  rw [UpdateP.total,UpdateP.total]
  constructor
  · intro h n z hv
    obtain ⟨y,hy,hyv⟩ := h n (g.store z) (by rw [← g.store_op,g.store_validN]; exact hv)
    refine ⟨g.read y,hy,(g.store_validN n _).mp ?_⟩
    rw [g.store_op,g.store_read]
    exact hyv
  · intro h n z hv
    have hz : ✓{n} (x • g.read z) := by rw [← g.store_validN,g.store_op,g.store_read]; exact hv
    obtain ⟨y,hy,hyv⟩ := h n _ hz
    refine ⟨g.store y,by simpa only [g.read_store],?_⟩
    have hy' := (g.store_validN n _).mpr hyv
    rwa [g.store_op,g.store_read] at hy'

theorem store_update (x y : A) : (g.store x ~~> g.store y) ↔ x ~~> y := by
  rw [Update.total,Update.total]
  constructor
  · intro h n z hv
    rw [← g.store_validN, g.store_op]
    apply h
    rwa [← g.store_op,g.store_validN]
  · intro h n z hv
    have hz : ✓{n} (x • g.read z) := by rw [← g.store_validN,g.store_op,g.store_read]; exact hv
    have hy := (g.store_validN n _).mpr (h n _ hz)
    rwa [g.store_op,g.store_read] at hy

end
end ConstantG

section ownership
variable {GF : BundledGFunctors.{v,v,v}} {A : Type u} [UCMRA A] [g : ConstantG GF A]
local bi (IProp GF)

def constantOwn (γ : GName) (x : A) : IProp GF :=
  iOwn (F := constantRF g.Carrier) (E := g.elem) γ (g.store x)

variable {γ : GName} {a a1 a2 : A}
local notation "own" => constantOwn (GF := GF)
attribute [local instance] ConstantG.elem

instance constantOwn_persistent [CoreId a] : Persistent (own γ a) := by
  haveI : CoreId (g.store a) := ⟨by rw [pcore_eq_core,← g.store_core,core_eqv_self]⟩
  unfold constantOwn
  infer_instance

theorem constantOwn_op : own γ (a1 • a2) ⊣⊢ own γ a1 ∗ own γ a2 := by
  unfold constantOwn
  rw [g.store_op]
  exact iOwn_op

theorem constantOwn_mono (h : a2 ≼ a1) : own γ a1 ⊢ own γ a2 :=
  iOwn_mono ((g.store_included a2 a1).mpr h)

theorem constantOwn_cmraValid : own γ a ⊢ ✓ a :=
  iOwn_cmraValid.trans (internalCmraValid_entails.mpr fun n => (g.store_validN n a).mp)

theorem constantOwn_cmraValid_op : own γ a1 ∗ own γ a2 ⊢ ✓ (a1 • a2) :=
  constantOwn_op.mpr.trans constantOwn_cmraValid

theorem constantOwn_and_total :
    (own γ a1 ∧ own γ a2) ⊢ ∃ c, own γ c ∗ a1 ≼ c ∗ a2 ≼ c := by
  unfold constantOwn
  refine iOwn_and_total.trans (exists_elim fun c => ?_)
  refine exists_intro_trans (g.read c) ?_
  have h (x : A) : (g.store x ≼ c) ⊢@{IProp GF} x ≼ g.read c := by
    refine (internalCmraIncluded_iff ?_).mp
    intro n
    simpa only [g.store_read] using g.store_includedN n x (g.read c)
  rw [g.store_read]
  exact sep_mono_right (sep_mono (h _) (h _))

theorem constantOwn_alloc (a : A) (h : ✓ a) : ⊢ |==> ∃ γ, own γ a :=
  iOwn_alloc (F := constantRF g.Carrier) (g.store a) ((g.store_valid a).mpr h)

theorem constantOwn_unit : ⊢ |==> own γ (unit : A) := by
  unfold constantOwn
  rw [g.store_unit]
  exact iOwn_unit

theorem constantOwn_updateP {P : A → Prop} (h : a ~~>: P) :
    own γ a ⊢ |==> ∃ x, ⌜P x⌝ ∗ own γ x := by
  unfold constantOwn
  refine (iOwn_updateP ((g.store_updateP a P).mpr h)).trans (bupd_mono (exists_elim fun x => ?_))
  refine exists_intro_trans (g.read x) ?_
  rw [g.store_read]

theorem constantOwn_update {x : A} (h : a ~~> x) : own γ a ⊢ |==> own γ x :=
  iOwn_update ((g.store_update a x).mpr h)

theorem constantOwn_update_op {x : A} (h : a1 • a2 ~~> x) :
    own γ a1 ∗ own γ a2 ⊢ |==> own γ x :=
  constantOwn_op.mpr.trans (constantOwn_update h)

end ownership

end DimSum.IrisAdapter
