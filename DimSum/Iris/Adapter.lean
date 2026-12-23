/-
Adapters for the Iris-Lean pin at dd3afcc7. Constant functor adapted from
Algebra/OFE.lean and Algebra/CMRA.lean. Copyright (c) The Iris-Lean Contributors.
Authors: Mario Carneiro, Sebastian Graf, Sergei Stepanenko, Markus de Medeiros,
Сухарик (@suhr), Puming Liu, Janine Lohse.
See third_party/iris-lean/LICENSE and third_party/iris-lean/NOTICE.

Finite signatures and inclusions follow Iris, base_logic/lib/iprop.v
lines 43–116 at 4750006f. Copyright: Iris developers and contributors.
See third_party/iris/LICENSE.
-/
module

public import Iris.Instances.IProp

/-! Constant resource functors and finite ghost signatures. -/

@[expose] public section

namespace DimSum.IrisAdapter

open Iris Iris.ORA
local stepindex Nat
universe u

/-- The pin's `constOF` requires a carrier in `Type`. Keep the resource
carrier and both arguments at the same level as the ambient `IProp`. -/
abbrev constantRF (A : Type u) : COFE.OFunctorPre.{0,u,u,u} :=
  fun _ _ _ _ => A

instance {A : Type u} [ORA A] : RFunctorContractive (constantRF A) where
  cmra := inferInstance
  map _ _ := (Hom.id : A -C> A)
  map_ne.ne _ _ _ _ _ _ _ := .rfl
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl
  map_contractive.1 _ := .rfl

instance {A : Type u} [ORA A] [IncOrd A] : RFunctorAffine (constantRF A) where
  affine := inferInstance

theorem constantRF_small (A : Type) [ORA A] [IncOrd A] :
    (⟨constantRF A⟩ : GFunctor.{0,0,0}) = ⟨constOF A⟩ := rfl

abbrev GFunctors := List GFunctor.{u,u,u}

/-- Embed a finite signature in Iris-Lean's natural-number-indexed family.
Unused indices carry the trivial algebra. -/
def toBundled (fs : GFunctors.{u}) : BundledGFunctors.{u,u,u} :=
  fun i => fs[i]?.getD ⟨constantRF (PUnit.{u+1} → Unit)⟩

theorem toBundled_get (fs : GFunctors.{u}) (i : Fin fs.length) :
    toBundled fs i.val = fs.get i := by
  simp [toBundled]

class SubG (fs : GFunctors.{u}) (GF : BundledGFunctors.{u,u,u}) where
  in_subG : ∀ i : Fin fs.length, {j : GType // fs.get i = GF j}

instance SubG.refl (fs : GFunctors.{u}) : SubG fs (toBundled fs) where
  in_subG i := ⟨i.val, (toBundled_get fs i).symm⟩

instance SubG.append_left (fs xs ys : GFunctors.{u}) [h : SubG fs (toBundled xs)] :
    SubG fs (toBundled (xs ++ ys)) where
  in_subG i := by
    obtain ⟨j,hj⟩ := h.in_subG i
    by_cases hj' : j < xs.length
    · refine ⟨j,hj.trans ?_⟩
      simp [toBundled, List.getElem?_append, hj']
    · refine ⟨(xs ++ ys).length,hj.trans ?_⟩
      simp [toBundled, List.getElem?_eq_none (Nat.le_of_not_lt hj')]

instance SubG.append_right (fs xs ys : GFunctors.{u}) [h : SubG fs (toBundled ys)] :
    SubG fs (toBundled (xs ++ ys)) where
  in_subG i := by
    obtain ⟨j,hj⟩ := h.in_subG i
    refine ⟨xs.length + j,hj.trans ?_⟩
    simp [toBundled, List.getElem?_append, Nat.not_lt_of_ge (Nat.le_add_right xs.length j)]

variable {fs gs : GFunctors.{u}} {GF : BundledGFunctors.{u,u,u}}

@[instance_reducible]
def SubG.get (h : SubG fs GF) (i : Fin fs.length) :
    @ElemG GF (fs.get i).F (fs.get i).contractive :=
  @ElemG.mk GF _ (fs.get i).contractive (h.in_subG i).val (fs.get i).affine
    (h.in_subG i).property.symm

@[instance_reducible]
def SubG.left (h : SubG (fs ++ gs) GF) : SubG fs GF where
  in_subG i := by
    let k : Fin (fs ++ gs).length := ⟨i.val, by simp; omega⟩
    obtain ⟨j,hj⟩ := h.in_subG k
    refine ⟨j,?_⟩
    simpa [k,List.getElem_append_left i.isLt] using hj

@[instance_reducible]
def SubG.right (h : SubG (fs ++ gs) GF) : SubG gs GF where
  in_subG i := by
    let k : Fin (fs ++ gs).length := ⟨fs.length+i.val,by simp⟩
    obtain ⟨j,hj⟩ := h.in_subG k
    refine ⟨j,?_⟩
    simpa [k,List.getElem_append_right (Nat.le_add_right fs.length i.val)] using hj

end DimSum.IrisAdapter
