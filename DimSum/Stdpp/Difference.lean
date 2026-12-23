/-
Adapted from std++ at 4bfcd9aa (fin_maps.v).
Copyright: std++ developers and contributors. See third_party/stdpp/LICENSE.
-/
module

public import DimSum.Stdpp.Imap

/-! Lookup facts for keys retained by projection and difference. -/

@[expose] public section

namespace DimSum
open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap

variable {K M A} [LawfulFiniteMap M K]

@[rocq_alias stdpp.fin_maps.lookup_lookup_total]
theorem lookup_lookup_total [Inhabited A] (m : M A) (i : K) (h : (m !! i).isSome) :
    m !! i = some (m !!! i) := by
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
  rw [lookup_total_correct m i x hx]
  exact hx

@[rocq_alias stdpp.fin_maps.map_lookup_filter_Some]
theorem map_lookup_filter_Some (P : K → A → Bool) (m : M A) (i : K) (x : A) :
    PartialMap.filter P m !! i = some x ↔ m !! i = some x ∧ P i x := by
  rw [get?_filter,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨y,hy,h⟩
    split at h <;> cases h
    exact ⟨hy,by assumption⟩
  rintro ⟨hx,h⟩
  exact ⟨x,hx,ite_eq_left h⟩

@[rocq_alias stdpp.fin_maps.lookup_difference_Some]
theorem lookup_difference_Some (m n : M A) (i : K) (x : A) :
    PartialMap.difference m n !! i = some x ↔ m !! i = some x ∧ n !! i = none := by
  erw [get?_difference (m₁ := m) (m₂ := n)]
  cases n !! i <;> simp

@[rocq_alias stdpp.fin_maps.lookup_difference_None]
theorem lookup_difference_None (m n : M A) (i : K) :
    PartialMap.difference m n !! i = none ↔ m !! i = none ∨ (n !! i).isSome := by
  erw [get?_difference (m₁ := m) (m₂ := n)]
  cases n !! i <;> simp

end DimSum
