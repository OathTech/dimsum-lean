/-
Adapted from std++ at 4bfcd9aa (fin_maps.v).
Copyright: std++ developers and contributors. See third_party/stdpp/LICENSE.
-/
module

public import DimSum.Base

/-! Map laws for rebuilding a block after opening one of its cells. -/

@[expose] public section

namespace DimSum
open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap

@[rocq_alias stdpp.fin_maps.insert_id]
theorem insert_id {K M V} [LawfulPartialMap M K] (m : M V) (i : K) (x : V)
    (hi : m !! i = some x) : <[i := x]>m = m :=
  insert_delete.symm.trans (insert_delete_cancel hi)

variable {I J M N V} [LawfulFiniteMap M I] [LawfulFiniteMap N J]

@[rocq_alias stdpp.fin_maps.kmap_delete]
theorem kmap_delete (f : I → J) [Inj Eq Eq f] (m : M V) (i : I) :
    (FiniteMap.kmap f (delete m i) : N V) = delete (FiniteMap.kmap f m) (f i) := by
  apply equiv_iff_eq.mp
  intro j
  by_cases he : f i = j
  · subst j
    rw [lookup_kmap_at,get?_delete_eq rfl,get?_delete_eq rfl]
  rw [get?_delete_ne he]
  apply Option.ext
  intro x
  rw [lookup_kmap_Some_strong _ _ _ _ (fun a b _ _ => Inj.inj a b),
    lookup_kmap_Some_strong _ _ _ _ (fun a b _ _ => Inj.inj a b)]
  apply _root_.exists_congr
  intro k
  apply _root_.and_congr_right
  intro e
  rw [get?_delete_ne (show i ≠ k from by rintro rfl; exact he e.symm)]

@[rocq_alias stdpp.fin_maps.kmap_empty]
theorem kmap_empty (f : I → J) : (FiniteMap.kmap f (∅ : M V) : N V) = ∅ := by
  unfold FiniteMap.kmap
  rw [show FiniteMap.toList (∅ : M V) = [] from LawfulFiniteMap.toList_empty]
  rfl

end DimSum
