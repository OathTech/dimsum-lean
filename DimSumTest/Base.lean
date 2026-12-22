import DimSum.Base

/-! Additional checks on the std++ and finite-map boundary. -/

namespace DimSumTest.Base

open DimSum Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap

abbrev NatMap := Std.ExtTreeMap Nat

-- Map construction is first-wins, including when the duplicate disagrees.
example (x y : Nat) : (ofList [(1,x),(1,y)] : NatMap Nat) !! 1 = some x := by
  apply (list_to_map_lookup_Some _ _ _).mpr
  exact ⟨0, rfl, by simp⟩

example (x y : Nat) (hne : x ≠ y) : (ofList [(1,x),(1,y)] : NatMap Nat) !! 1 ≠ some y := by
  intro h
  obtain ⟨j,hj,hfirst⟩ := (list_to_map_lookup_Some _ _ _).mp h
  cases j with
  | zero => exact hne (Prod.mk.inj (Option.some.inj hj)).2
  | succ j => exact hfirst 0 1 rfl (Nat.zero_lt_succ j) rfl

-- Updates cannot add keys to the domain of the second argument.
example (m : NatMap Nat) (k v : Nat) (hk : m !! k = none) :
    map_union_weak (<[k := v]> ∅) m !! k = none := by
  rw [map_union_weak_insert, map_union_weak_empty, lookup_alter_eq, hk]
  rfl

-- A non-injective relabelling on the entire key type is legal on a singleton.
example (k v : Nat) :
    (FiniteMap.kmap (fun _ => 0) (<[k := v]> (∅ : NatMap Nat)) : NatMap Nat) !! 0 = some v := by
  apply (lookup_kmap_Some_strong _ _ _ _ ?_).mpr
  · exact ⟨k,rfl,get?_insert_eq rfl⟩
  · intro a b ha hb _
    simp [get?_insert, get?_empty] at ha hb
    exact ha.symm.trans hb

#print axioms DimSum.fresh_map_bij
#print axioms DimSum.lookup_kmap_Some_strong
#print axioms DimSum.map_subseteq_exists_L
#print axioms DimSum.list_to_map_lookup_Some
#print axioms DimSum.map_to_list_union

end DimSumTest.Base
