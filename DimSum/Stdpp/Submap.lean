/-
Adapted from std++ at 4bfcd9aa (fin_maps.v).
Copyright: std++ developers and contributors. See third_party/stdpp/LICENSE.
-/
module

public import DimSum.Stdpp.Dom
public import DimSum.Stdpp.Union

/-! Pointwise map predicates and inclusion laws for function tables. -/

@[expose] public section

namespace DimSum
open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap

variable {K : Type _} {V : Type _} {M : Type _ → Type _} [LawfulPartialMap M K]

@[rocq_alias stdpp.fin_maps.map_Forall]
def map_Forall (P : K → V → Prop) (m : M V) : Prop := ∀ i x, m !! i = some x → P i x

@[rocq_alias stdpp.fin_maps.lookup_weaken]
theorem lookup_weaken (m₁ m₂ : M V) (i : K) (x : V) (hi : m₁ !! i = some x)
    (hs : m₁ ⊆ m₂) : m₂ !! i = some x := hs i x hi

@[rocq_alias stdpp.fin_maps.map_empty_subseteq]
theorem map_empty_subseteq (m : M V) : (∅ : M V) ⊆ m := by
  intro i x hi
  simp [get?_empty] at hi

@[rocq_alias stdpp.fin_maps.map_singleton_subseteq_l]
theorem map_singleton_subseteq_l (i : K) (x : V) (m : M V) :
    <[i := x]>(∅ : M V) ⊆ m ↔ m !! i = some x :=
  ⟨fun h => h i x (get?_insert_eq rfl),fun hi => insert_subseteq_l _ _ _ _ hi (map_empty_subseteq m)⟩

@[rocq_alias stdpp.fin_maps.map_union_subseteq_l]
theorem map_union_subseteq_l (m₁ m₂ : M V) : m₁ ⊆ m₁ ∪ₘ m₂ :=
  fun i x hi => (lookup_union_Some_raw _ _ i x).mpr (.inl hi)

@[rocq_alias stdpp.fin_maps.map_union_subseteq_r]
theorem map_union_subseteq_r (m₁ m₂ : M V) (hd : m₁ ##ₘ m₂) : m₂ ⊆ m₁ ∪ₘ m₂ := by
  rw [map_union_comm _ _ hd]
  exact map_union_subseteq_l _ _

@[rocq_alias stdpp.fin_maps.map_union_subseteq_r']
theorem map_union_subseteq_r' (m₁ m₂ m₃ : M V) (hd : m₂ ##ₘ m₃) (hs : m₁ ⊆ m₃) :
    m₁ ⊆ m₂ ∪ₘ m₃ :=
  PartialMap.subset_trans hs (map_union_subseteq_r _ _ hd)

@[rocq_alias stdpp.fin_maps.map_union_least]
theorem map_union_least (m₁ m₂ m₃ : M V) (h₁ : m₁ ⊆ m₃) (h₂ : m₂ ⊆ m₃) : m₁ ∪ₘ m₂ ⊆ m₃ :=
  fun i x hi => ((lookup_union_Some_raw _ _ _ _).mp hi).elim (h₁ i x) (fun h => h₂ i x h.2)

end DimSum
