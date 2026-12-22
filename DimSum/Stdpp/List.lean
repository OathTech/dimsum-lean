/-
Adapted from std++ at 4bfcd9aa (list_numbers.v, list_relations.v).
Copyright: std++ developers and contributors. See LICENSE.stdpp.
-/
module

public import DimSum.Stdpp

/-! Additional list operations for the example languages. -/

@[expose] public section

namespace DimSum

@[rocq_alias stdpp.list_numbers.max_list_with]
def max_list_with {A : Type _} (f : A → Nat) : List A → Nat
  | [] => 0
  | x :: xs => max (f x) (max_list_with f xs)

@[rocq_alias stdpp.list_numbers.max_list]
abbrev max_list : List Nat → Nat := max_list_with id

@[rocq_alias stdpp.list_relations.submseteq_length_Permutation]
theorem submseteq_length_Permutation {A : Type _} (l₁ l₂ : List A)
    (h : l₁ ⊆+ l₂) (hl : l₂.length ≤ l₁.length) : l₁.Perm l₂ :=
  (Submseteq.iff_subperm.mp h).perm_of_length_le hl

@[rocq_alias stdpp.list_relations.NoDup_submseteq]
theorem NoDup_submseteq {A : Type _} (l k : List A)
    (hd : l.Nodup) (hs : ∀ x, x ∈ l → x ∈ k) : l ⊆+ k :=
  Submseteq.iff_subperm.mpr (List.subperm_of_subset hd (fun {x} => hs x))

end DimSum
