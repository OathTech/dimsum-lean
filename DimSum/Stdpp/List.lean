/-
Adapted from std++ at 4bfcd9aa (list_numbers.v).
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

end DimSum
