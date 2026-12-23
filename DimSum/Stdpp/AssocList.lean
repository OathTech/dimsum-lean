/-
Adapted from std++ at 4bfcd9aa (fin_maps.v, fin_map_dom.v).
Copyright: std++ developers and contributors. See third_party/stdpp/LICENSE.
-/
module

public import DimSum.Stdpp.Dom
public import DimSum.Stdpp.Union

/-! Lists of bindings and the domains of their left-biased unions. -/

@[expose] public section
namespace DimSum

open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap

variable {K V M S} [LawfulFiniteMap M K]

@[rocq_alias stdpp.fin_maps.list_to_map_app]
theorem list_to_map_app (xs ys : List (K × V)) :
    (ofList (xs ++ ys) : M V) = ofList xs ∪ₘ ofList ys := by
  induction xs with
  | nil => exact (map_empty_union _).symm
  | cons a xs ih =>
    rcases a with ⟨k,v⟩
    rw [List.cons_append,ofList_cons,ofList_cons,ih,insert_union_l]

variable [LawfulFiniteSet S K]

@[rocq_alias stdpp.fin_map_dom.dom_union_L]
theorem dom_union_L (m₁ m₂ : M V) :
    (FiniteMap.dom_set (m₁ ∪ₘ m₂) : S) = FiniteMap.dom_set m₁ ∪ FiniteMap.dom_set m₂ := by
  apply LawfulSet.ext
  intro i
  rw [mem_union,mem_dom_set,mem_dom_set,mem_dom_set,lookup_union]
  cases m₁ !! i <;> simp

@[rocq_alias stdpp.fin_map_dom.dom_list_to_map_L]
theorem dom_list_to_map_L (l : List (K × V)) :
    (FiniteMap.dom_set (ofList l : M V) : S) = LawfulSet.ofList (l.map Prod.fst) := by
  induction l with
  | nil =>
    apply LawfulSet.ext
    intro i
    rw [← LawfulSet.mem_ofList]
    simp [ofList,dom_empty_L,mem_empty]
  | cons a xs ih =>
    rcases a with ⟨k,v⟩
    rw [ofList_cons,dom_insert_L,ih]
    apply LawfulSet.ext
    intro i
    rw [mem_union,mem_singleton,← LawfulSet.mem_ofList,← LawfulSet.mem_ofList]
    simp

end DimSum
