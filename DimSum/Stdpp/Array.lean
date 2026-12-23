/-
Adapted from std++ at 4bfcd9aa (fin_maps.v, fin_map_dom.v).
Copyright: std++ developers and contributors. See third_party/stdpp/LICENSE.
-/
module

public import DimSum.Stdpp.KMap
public import DimSum.Stdpp.Union

/-! Array index updates and changing the key space of an address map. -/

@[expose] public section

namespace DimSum
open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap

@[rocq_alias stdpp.fin_maps.map_seqZ_insert]
theorem map_seqZ_insert {M : Type _ → Type _} [LawfulFiniteMap M Int] {A : Type _}
    (start : Int) (xs : List A) (i : Nat) (x : A) (hi : i < xs.length) :
    FiniteMap.map_seqZ (M := M) start (xs.set i x) = <[start + i := x]>(FiniteMap.map_seqZ start xs) := by
  apply equiv_iff_eq.mp
  intro j
  by_cases h : start + i = j
  · subst j
    rw [get?_insert_eq rfl,lookup_map_seqZ_Some]
    exact ⟨by omega,by rw [show (start + i - start).toNat = i by omega,List.getElem?_set_self hi]⟩
  rw [get?_insert_ne h,lookup_map_seqZ,lookup_map_seqZ]
  split
  · rw [List.getElem?_set_ne (by omega)]
  rfl

variable {I J M N V} [LawfulFiniteMap M I] [LawfulFiniteMap N J]

@[rocq_alias stdpp.fin_maps.lookup_kmap_Some]
theorem lookup_kmap_Some (f : I → J) [Inj Eq Eq f] (m : M V) (j : J) (x : V) :
    (FiniteMap.kmap f m : N V) !! j = some x ↔ ∃ i, j = f i ∧ m !! i = some x :=
  lookup_kmap_Some_strong _ _ _ _ (fun a b _ _ => Inj.inj a b)

@[rocq_alias stdpp.fin_maps.lookup_kmap_is_Some]
theorem lookup_kmap_is_Some (f : I → J) [Inj Eq Eq f] (m : M V) (j : J) :
    ((FiniteMap.kmap f m : N V) !! j).isSome ↔ ∃ i, j = f i ∧ (m !! i).isSome := by
  simp only [Option.isSome_iff_exists,lookup_kmap_Some]
  exact ⟨fun ⟨x,i,h,e⟩ => ⟨i,h,x,e⟩,fun ⟨i,h,x,e⟩ => ⟨x,i,h,e⟩⟩

@[rocq_alias stdpp.fin_maps.lookup_kmap_None]
theorem lookup_kmap_None (f : I → J) [Inj Eq Eq f] (m : M V) (j : J) :
    (FiniteMap.kmap f m : N V) !! j = none ↔ ∀ i, j = f i → m !! i = none := by
  simp only [← Option.not_isSome_iff_eq_none,lookup_kmap_is_Some,not_exists,not_and]

@[rocq_alias stdpp.fin_map_dom.dom_kmap_L]
theorem dom_kmap_L {S T} [LawfulFiniteSet S I] [LawfulFiniteSet T J]
    (f : I → J) [Inj Eq Eq f] (m : M V) :
    (FiniteMap.dom_set (FiniteMap.kmap f m : N V) : T) =
      FiniteSet.map f (FiniteMap.dom_set m : S) := by
  apply LawfulSet.ext
  intro j
  simp only [mem_dom_set,lookup_kmap_is_Some,FiniteSet.mem_map]
  exact exists_congr (fun _ => and_congr_left (fun _ => eq_comm))

@[rocq_alias stdpp.fin_maps.kmap_union]
theorem kmap_union (f : I → J) [Inj Eq Eq f] (m₁ m₂ : M V) :
    (FiniteMap.kmap f (m₁ ∪ₘ m₂) : N V) = FiniteMap.kmap f m₁ ∪ₘ FiniteMap.kmap f m₂ := by
  apply equiv_iff_eq.mp
  intro j
  by_cases h : ∃ i, j = f i
  · obtain ⟨i,rfl⟩ := h
    rw [lookup_union,lookup_kmap_at,lookup_kmap_at,lookup_kmap_at,lookup_union]
  have hn (m : M V) : (FiniteMap.kmap f m : N V) !! j = none :=
    (lookup_kmap_None _ _ _).mpr (fun i e => (h ⟨i,e⟩).elim)
  rw [lookup_union,hn,hn,hn]
  rfl

end DimSum
