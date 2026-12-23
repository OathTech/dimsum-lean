/-
Adapted from std++ at 4bfcd9aa (fin_maps.v).
Copyright: std++ developers and contributors. See third_party/stdpp/LICENSE.
-/
module

public import DimSum.Stdpp

/-! Left-biased union on concrete maps, including types with their own union instance. -/

@[expose] public section

namespace DimSum

open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap

scoped infixl:65 " ∪ₘ " => Iris.Std.PartialMap.union

variable {K : Type _} {A : Type _} {M : Type _ → Type _} [LawfulPartialMap M K]

@[rocq_alias stdpp.fin_maps.map_empty_union]
theorem map_empty_union (m : M A) : (∅ : M A) ∪ₘ m = m := union_empty_left

@[rocq_alias stdpp.fin_maps.map_union_empty]
theorem map_union_empty (m : M A) : m ∪ₘ (∅ : M A) = m := union_empty_right

@[rocq_alias stdpp.fin_maps.lookup_union]
theorem lookup_union (m₁ m₂ : M A) (i : K) :
    (m₁ ∪ₘ m₂) !! i = (m₁ !! i).orElse (fun _ => m₂ !! i) := get?_union

@[rocq_alias stdpp.fin_maps.map_union_assoc]
theorem map_union_assoc (m₁ m₂ m₃ : M A) : m₁ ∪ₘ (m₂ ∪ₘ m₃) = m₁ ∪ₘ m₂ ∪ₘ m₃ := by
  apply equiv_iff_eq.mp
  intro i
  simp only [lookup_union]
  cases m₁ !! i <;> rfl

@[rocq_alias stdpp.fin_maps.lookup_union_r]
theorem lookup_union_r (m₁ m₂ : M A) (i : K) (h : m₁ !! i = none) :
    (m₁ ∪ₘ m₂) !! i = m₂ !! i := by rw [lookup_union,h]; rfl

@[rocq_alias stdpp.fin_maps.lookup_union_l]
theorem lookup_union_l (m₁ m₂ : M A) (i : K) (h : m₂ !! i = none) :
    (m₁ ∪ₘ m₂) !! i = m₁ !! i := by rw [lookup_union,h]; cases m₁ !! i <;> rfl

@[rocq_alias stdpp.fin_maps.lookup_union_Some_raw]
theorem lookup_union_Some_raw (m₁ m₂ : M A) (i : K) (x : A) :
    (m₁ ∪ₘ m₂) !! i = some x ↔ m₁ !! i = some x ∨ m₁ !! i = none ∧ m₂ !! i = some x := by
  rw [lookup_union]
  cases m₁ !! i <;> simp [Option.orElse]

@[rocq_alias stdpp.fin_maps.lookup_union_None]
theorem lookup_union_None (m₁ m₂ : M A) (i : K) :
    (m₁ ∪ₘ m₂) !! i = none ↔ m₁ !! i = none ∧ m₂ !! i = none := get?_union_none

@[rocq_alias stdpp.fin_maps.lookup_union_Some]
theorem lookup_union_Some (m₁ m₂ : M A) (i : K) (x : A) (h : m₁ ##ₘ m₂) :
    (m₁ ∪ₘ m₂) !! i = some x ↔ m₁ !! i = some x ∨ m₂ !! i = some x := by
  rw [lookup_union_Some_raw]
  specialize h i
  cases hl : m₁ !! i <;> cases hr : m₂ !! i <;> simp_all

@[rocq_alias stdpp.fin_maps.lookup_union_is_Some]
theorem lookup_union_is_Some (m₁ m₂ : M A) (i : K) :
    ((m₁ ∪ₘ m₂) !! i).isSome ↔ (m₁ !! i).isSome ∨ (m₂ !! i).isSome := by
  rw [lookup_union]
  cases m₁ !! i <;> simp [Option.orElse]

@[rocq_alias stdpp.fin_maps.map_union_comm]
theorem map_union_comm (m₁ m₂ : M A) (h : m₁ ##ₘ m₂) : m₁ ∪ₘ m₂ = m₂ ∪ₘ m₁ := by
  apply equiv_iff_eq.mp
  intro i
  specialize h i
  rw [lookup_union,lookup_union]
  cases hl : m₁ !! i <;> cases hr : m₂ !! i <;> first | rfl | simp [hl,hr] at h

@[rocq_alias stdpp.fin_maps.insert_union_l]
theorem insert_union_l (m₁ m₂ : M A) (i : K) (x : A) :
    <[i := x]>(m₁ ∪ₘ m₂) = <[i := x]>m₁ ∪ₘ m₂ := union_insert_left

@[rocq_alias stdpp.fin_maps.insert_union_r]
theorem insert_union_r (m₁ m₂ : M A) (i : K) (x : A) (h : m₁ !! i = none) :
    <[i := x]>(m₁ ∪ₘ m₂) = m₁ ∪ₘ <[i := x]>m₂ := by
  apply equiv_iff_eq.mp
  intro j
  by_cases he : i = j
  · subst j
    rw [lookup_union_r _ _ i h,get?_insert_eq rfl,get?_insert_eq rfl]
  rw [get?_insert_ne he,lookup_union,lookup_union,get?_insert_ne he]

end DimSum
