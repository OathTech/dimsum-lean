/-
Adapted from std++ at 4bfcd9aa (fin_maps.v).
Copyright: std++ developers and contributors. See LICENSE.stdpp.
-/
module

public import DimSum.Stdpp

/-! Map entries by key, optionally dropping values. -/

@[expose] public section

namespace DimSum
open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap

variable {K M A B} [LawfulFiniteMap M K]

@[rocq_alias stdpp.fin_maps.lookup_total_correct]
theorem lookup_total_correct [Inhabited A] (m : M A) (i : K) (x : A)
    (h : m !! i = some x) : m !!! i = x := by
  rw [PartialMap.getD,h]
  rfl

@[rocq_alias stdpp.fin_maps.map_imap]
def map_imap (f : K → A → Option B) (m : M A) : M B :=
  (FiniteMap.toList m).foldr
    (fun (k,x) r => match f k x with | none => r | some y => <[k := y]>r) ∅

@[rocq_alias stdpp.fin_maps.map_lookup_imap]
theorem map_lookup_imap (f : K → A → Option B) (m : M A) (i : K) :
    map_imap f m !! i = (m !! i).bind (f i) := by
  classical
  unfold map_imap
  have hd : NoDupKeys (FiniteMap.toList m) := toList_noDupKeys
  conv => rhs; rw [← ofList_toList (m := m)]
  change _ = ((ofList (FiniteMap.toList m) : M A) !! i).bind _
  generalize FiniteMap.toList m = l at hd ⊢
  induction l with
  | nil =>
    change (∅ : M B) !! i = ((∅ : M A) !! i).bind _
    rw [get?_empty,get?_empty]
    rfl
  | cons kv l ih =>
    obtain ⟨k,x⟩ := kv
    have ht := noDupKeys_cons hd
    specialize ih ht
    simp only [List.foldr_cons,ofList_cons]
    by_cases hk : k = i
    · subst k
      rw [get?_insert_eq rfl,Option.bind_some]
      cases he : f i x with
      | some y => exact get?_insert_eq rfl
      | none =>
        have hi : ¬ ∃ v, (i,v) ∈ l := by
          rintro ⟨v,hv⟩
          exact (List.nodup_cons.mp hd).1 (List.mem_map.mpr ⟨(i,v),hv,rfl⟩)
        rw [ih,get?_ofList_none hi ht]
        rfl
    rw [get?_insert_ne hk]
    cases f k x with
    | some y => exact (get?_insert_ne hk).trans ih
    | none => exact ih

theorem map_imap_eq_bindAlter (f : K → A → Option B) (m : M A) :
    map_imap f m = bindAlter f m := by
  apply equiv_iff_eq.mp
  intro i
  rw [map_lookup_imap,get?_bindAlter]

end DimSum
