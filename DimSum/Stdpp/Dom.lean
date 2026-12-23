/-
Adapted from std++ at 4bfcd9aa (fin_map_dom.v, fin_maps.v).
Copyright: std++ developers and contributors. See third_party/stdpp/LICENSE.
-/
module

public import DimSum.Stdpp

/-! Domain and difference laws for the concrete finite sets used by Rec and Asm. -/

@[expose] public section

namespace DimSum
open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap

section Domains
variable {A S} [LawfulFiniteSet S A]

@[rocq_alias stdpp.fin_map_dom.dom_empty_L]
theorem dom_empty_L {V M} [LawfulFiniteMap M A] :
    (FiniteMap.dom_set (∅ : M V) : S) = ∅ := by
  apply LawfulSet.ext
  intro i
  rw [mem_dom_set,get?_empty]
  simp [mem_empty]

@[rocq_alias stdpp.fin_map_dom.dom_insert_L]
theorem dom_insert_L {V M} [LawfulFiniteMap M A] (m : M V) (k : A) (v : V) :
    (FiniteMap.dom_set (<[k := v]> m) : S) = {k} ∪ FiniteMap.dom_set m := by
  apply LawfulSet.ext
  intro i
  rw [mem_union,mem_singleton,mem_dom_set,mem_dom_set]
  by_cases he : k = i
  · rw [get?_insert_eq he]; simp [he]
  · rw [get?_insert_ne he]; simp [Ne.symm he]


variable {V W M} [LawfulFiniteMap M A]

@[rocq_alias stdpp.fin_map_dom.dom_empty_inv_L]
theorem dom_empty_inv_L (m : M V) (he : (FiniteMap.dom_set m : S) = ∅) : m = ∅ := by
  apply equiv_iff_eq.mp
  intro k
  rw [get?_empty]
  have h : k ∉ (FiniteMap.dom_set m : S) := by simp [he,mem_empty]
  simp [mem_dom_set] at h
  exact h

@[rocq_alias stdpp.fin_map_dom.dom_delete_L]
theorem dom_delete_L (m : M V) (k : A) :
    (FiniteMap.dom_set (delete m k) : S) = FiniteMap.dom_set m \ {k} := by
  apply LawfulSet.ext
  intro i
  rw [mem_diff,mem_singleton,mem_dom_set,mem_dom_set]
  by_cases he : k = i
  · rw [get?_delete_eq he]; simp [he]
  · rw [get?_delete_ne he]; simp [Ne.symm he]

@[rocq_alias stdpp.fin_map_dom.dom_fmap_L]
theorem dom_fmap_L (f : V → W) (m : M V) :
    (FiniteMap.dom_set (PartialMap.map f m) : S) = FiniteMap.dom_set m := by
  apply LawfulSet.ext
  intro i
  rw [mem_dom_set,mem_dom_set,get?_map,Option.isSome_map]

@[rocq_alias stdpp.fin_map_dom.dom_alter_L]
theorem dom_alter_L (f : V → V) (m : M V) (i : A) :
    (FiniteMap.dom_set (alter f i m) : S) = FiniteMap.dom_set m := by
  apply LawfulSet.ext
  intro j
  rw [mem_dom_set,mem_dom_set]
  by_cases e : i = j
  · subst j; rw [lookup_alter_eq,Option.isSome_map]
  rw [lookup_alter_ne _ _ e]

@[rocq_alias stdpp.fin_map_dom.dom_insert_lookup_L]
theorem dom_insert_lookup_L (m : M V) (i : A) (x : V) (h : (m !! i).isSome) :
    (FiniteMap.dom_set (<[i := x]>m) : S) = FiniteMap.dom_set m := by
  apply LawfulSet.ext
  intro j
  rw [mem_dom_set,mem_dom_set]
  by_cases e : i = j
  · subst j; rw [get?_insert_eq rfl]; exact iff_of_true rfl h
  rw [get?_insert_ne e]

end Domains

variable {K V M} [LawfulPartialMap M K]

@[rocq_alias stdpp.fin_maps.insert_subseteq_l]
theorem insert_subseteq_l (m₁ m₂ : M V) (k : K) (x : V)
    (hk : m₂ !! k = some x) (hs : m₁ ⊆ m₂) : <[k := x]>m₁ ⊆ m₂ := by
  intro i y hi
  by_cases e : k = i
  · subst i
    rw [get?_insert_eq rfl] at hi
    exact hk.trans hi
  · exact hs i y ((get?_insert_ne e).symm.trans hi)

@[rocq_alias stdpp.fin_maps.map_difference_empty]
theorem map_difference_empty (m : M V) : m \ ∅ = m := by
  apply equiv_iff_eq.mp
  intro i
  rw [get?_difference,get?_empty]
  rfl

@[rocq_alias stdpp.fin_maps.delete_difference]
theorem delete_difference (m₁ m₂ : M V) (i : K) (x : V) :
    delete (m₁ \ m₂) i = m₁ \ (<[i := x]>m₂) := by
  apply equiv_iff_eq.mp
  intro j
  by_cases he : i = j
  · rw [get?_delete_eq he,get?_difference,get?_insert_eq he]
    rfl
  · rw [get?_delete_ne he,get?_difference,get?_difference,get?_insert_ne he]

end DimSum
