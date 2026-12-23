/-
Adapted from std++ at 4bfcd9aa (list_numbers.v).
Copyright: std++ developers and contributors. See third_party/stdpp/LICENSE.
-/
module

public import DimSum.Stdpp.Finite

/-! Integer address ranges in list order. -/

@[expose] public section
namespace DimSum

@[rocq_alias stdpp.list_numbers.seqZ_nil]
theorem seqZ_nil (m n : Int) (hn : n ≤ 0) : seqZ m n = [] := by
  simp [seqZ,show n.toNat = 0 by omega]

@[rocq_alias stdpp.list_numbers.seqZ_cons]
theorem seqZ_cons (m n : Int) (hn : 0 < n) :
    seqZ m n = m :: seqZ (m + 1) (n - 1) := by
  apply List.ext_getElem?
  intro i
  apply Option.ext
  intro x
  cases i <;> simp only [lookup_seqZ,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.some.injEq] <;> omega

@[rocq_alias stdpp.list_numbers.length_seqZ]
theorem length_seqZ (m n : Int) : (seqZ m n).length = n.toNat := by simp [seqZ]

@[rocq_alias stdpp.list_numbers.seqZ_app]
theorem seqZ_app (m n₁ n₂ : Int) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) :
    seqZ m (n₁ + n₂) = seqZ m n₁ ++ seqZ (m + n₁) n₂ := by
  apply List.ext_getElem?
  intro i
  apply Option.ext
  intro x
  rw [List.getElem?_append,length_seqZ]
  split <;> rw [lookup_seqZ,lookup_seqZ] <;> omega

end DimSum
