/-
Adapted from std++ at 4bfcd9aa (list_monad.v, list_relations.v, fin_maps.v).
Copyright: std++ developers and contributors. See third_party/stdpp/LICENSE.
-/
module

public import DimSum.Stdpp.Union

/-! Deletion in lists and left-biased unions, used by local variable elimination. -/

@[expose] public section

namespace DimSum
open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap

@[rocq_alias stdpp.list_monad.list_fmap_delete]
theorem list_fmap_delete {A B : Type _} (f : A → B) (l : List A) (i : Nat) :
    (l.eraseIdx i).map f = (l.map f).eraseIdx i := by
  simp only [List.eraseIdx_eq_take_drop_succ, List.map_append, List.map_take, List.map_drop]

@[rocq_alias stdpp.list_relations.delete_Permutation]
theorem delete_Permutation {A : Type _} (l : List A) (i : Nat) (x : A) (hl : l[i]? = some x) :
    l.Perm (x :: l.eraseIdx i) := by
  induction l generalizing i with
  | nil => simp at hl
  | cons y l ih =>
    cases i with
    | zero => cases hl; exact .refl _
    | succ i => exact (List.Perm.cons y (ih i hl)).trans (.swap _ _ _)

@[rocq_alias stdpp.list_relations.submseteq_delete]
theorem submseteq_delete {A : Type _} (l : List A) (i : Nat) : l.eraseIdx i ⊆+ l :=
  Submseteq.iff_subperm.mpr ⟨_, .refl _, l.eraseIdx_sublist i⟩

@[rocq_alias stdpp.fin_maps.delete_union]
theorem delete_union {K A} {M : Type _ → Type _} [LawfulPartialMap M K] (m₁ m₂ : M A) (i : K) :
    delete (m₁ ∪ₘ m₂) i = delete m₁ i ∪ₘ delete m₂ i := by
  apply equiv_iff_eq.mp
  intro j
  rw [lookup_union]
  by_cases h : i = j
  · rw [get?_delete_eq h,get?_delete_eq h,get?_delete_eq h]; rfl
  · rw [get?_delete_ne h,get?_delete_ne h,get?_delete_ne h,lookup_union]

end DimSum
