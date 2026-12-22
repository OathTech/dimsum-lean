module

public import DimSum.Base
import Iris.ProofMode

@[expose] public section

/-! Additional checks on the std++ and finite-map boundary. -/

namespace DimSumTest.Base

open DimSum Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap

section
variable {A : Type _} [SqSupsetEq A] (x y : A)

example : (⊒) x y = (x ⊒ y) := rfl
example : (x ⊒.) y = (.⊒ y) x := rfl
example : (⊒@{A}) = (fun a b => a ⊒@{A} b) := rfl

end

abbrev NatMap := Std.ExtTreeMap Nat

example (i : Nat) : Inj Eq Eq (Prod.mk i : Bool → Nat × Bool) := inferInstance
example (b : Bool) : Inj Eq Eq (fun i : Nat => (i,b)) := inferInstance
example {A B C : Type _} {R₁ : A → A → Prop} {R₂ : B → B → Prop} {S : C → C → Prop}
    {f : A → B → C} [Inj2 R₁ R₂ S f] (b : B) : Inj R₁ S (fun a => f a b) := inferInstance
example (A : Type 1) (B : Type) : Inj2 Eq Eq Eq (@Prod.mk A B) := inferInstance

example (l : List (Nat × Nat)) (k y : Nat) :
    (ofList l : NatMap Nat) !! k = some y ↔
      ∃ j, list_find (fun e => e.1 = k) l = some (j,(k,y)) :=
  @list_to_map_list_find Nat NatMap Nat.decEq inferInstance Nat l k y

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

example (m : NatMap Nat) (x i j : Nat) (h : i ≠ j) :
    (<[i := 1]> (<[j := x]> m)) !!! j = x := by
  rw [lookup_total_insert_ne _ _ _ _ h,lookup_total_insert_eq]

example (m : NatMap Nat) (i x : Nat) (h : m !! i = some x) : m !!! i = x :=
  lookup_total_correct _ _ _ h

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

-- The finite set's storage order and the order of the std++ fold differ.
example : Stdpp.elements (LawfulSet.ofList [true,false] : GSet Bool) = [false,true] := rfl

example : Stdpp.elements (LawfulSet.ofList [0,1,2,3,4,5,6,7] : GSet Int) =
    [7,5,3,6,4,2,1,0] := rfl

section

-- Iris-Lean's Countable is small. The fold needs only the encoding.
local instance : Stdpp.FoldCode (ULift.{1,0} Nat) :=
  ⟨fun i => Pos.ofNat i.down,fun _ _ h => ULift.ext (Pos.Pos_ofNat_inj h)⟩

example {S : Type _} [LawfulFiniteSet S (ULift.{1,0} Nat)] (s : S) (x : ULift.{1,0} Nat) :
    x ∈ Stdpp.elements s ↔ x ∈ s := Stdpp.mem_elements

end

#print axioms DimSum.Stdpp.elements_eq_of_get
#print axioms DimSum.Stdpp.map_to_list_eq_of_get
#print axioms DimSum.Stdpp.Trie.entries_perm
#print axioms DimSum.Stdpp.fresh_list_succ_elements
#print axioms DimSum.fresh_map_bij
#print axioms DimSum.lookup_kmap_Some_strong
#print axioms DimSum.map_subseteq_exists_L
#print axioms DimSum.list_to_map_lookup_Some
#print axioms DimSum.map_to_list_union

-- The delimiter argument in the SSA proof is valid even for non-UTF-8 prefixes.
example (xs ys : Ident) (m n : Nat)
    (h : xs ++ 36 :: pretty_N m = ys ++ 36 :: pretty_N n) : xs = ys := by
  have sep (k : Nat) : (36 : UInt8) ∉ pretty_N k :=
    fun hm => (by decide : (36 : UInt8) ∉ digits) (pretty_N_digits k hm)
  exact (app_inj_middle _ _ _ _ 36 (sep m) (sep n) h).1

-- Difference removes every occurrence, including repeated entries.
example : list_difference [1,2,1,3] [1] = [2,3] := by decide

example (m : NatMap Nat) (x : Nat) :
    map_scramble [1,2] m (<[1 := x]> m) ∧ map_preserved [3] m (<[1 := x]> m) := by
  simp (disch := decide) only [map_scramble_insert_r_in, map_scramble_eq',
    map_preserved_insert_r_not_in, map_preserved_eq', and_true]

example (m : NatMap Nat) (x : Nat) :
    map_preserved [1,1] (<[1 := x]> m) m ↔ m !!! 1 = x := by
  simp (disch := decide) only [map_preserved_insert_l_in, map_preserved_eq', and_true]

example (m : NatMap Nat) (x : Nat) (h : map_list_included [1,2] m) :
    map_list_included [1,2] (<[4 := x]> (<[1 := 0]> m)) :=
  map_list_included_insert _ _ _ _ (map_list_included_insert _ _ _ _ h)

example (m : NatMap Nat) (h : map_list_included [3,4] m)
    (k : Nat) (hk : k ∈ [3,4]) : (m !! k).isSome :=
  map_list_included_is_Some _ _ _ h hk

-- Preservation uses total lookup. Neither map is required to contain the key.
example (k : Nat) : map_preserved [k] (∅ : NatMap Nat) (<[k := 0]> ∅) := by
  rw [@map_preserved_insert_r_in Nat NatMap Nat Nat.decEq inferInstance inferInstance
    _ _ _ _ _ (by simp)]
  exact ⟨by rw [getD, get?_empty]; rfl,map_preserved_eq _ _⟩

#print axioms DimSum.Submseteq.iff_subperm
#print axioms DimSum.submseteq_app_difference
#print axioms DimSum.map_equalize_ind
#print axioms DimSum.pretty_N_last
#print axioms DimSum.prop_least_fixpoint_pair_ind_wf
#print axioms DimSum.map_scramble_preserved

section Logic
open Iris Iris.BI
local stepindex Nat
variable {PROP : Type _} [BI PROP]
local bi PROP

-- The witness list may repeat a key. The paired-map rule must tolerate overlap.
example [BIAffine PROP] (Φ : Nat → Nat → PROP) (k x y z w : Nat) :
    ⊢ ([∗list] _i ↦ a;b ∈ [x,y];[z,w], Φ a b) -∗
      ([∗map] _i ↦ a;b ∈ (ofList [(k,x),(k,y)] : NatMap Nat);
         (ofList [(k,z),(k,w)] : NatMap Nat), Φ a b) :=
  big_sepM2_list_to_map_2 [(k,x),(k,y)] [(k,z),(k,w)] Φ inferInstance rfl

-- A lookup can be removed with a local affinity condition and arbitrary BI.
example (Φ : Nat → Nat → Nat → PROP) (m n : NatMap Nat) (k : Nat)
    (h : ∀ x y, Affine (Φ k x y)) :
    ([∗map] i ↦ x;y ∈ m;n, Φ i x y) ⊢
      ([∗map] i ↦ x;y ∈ PartialMap.delete m k;PartialMap.delete n k, Φ i x y) :=
  big_sepM2_delete_2 _ _ _ _ fun xy => h xy.1 xy.2

#print axioms DimSum.bi_mono1_dup
#print axioms DimSum.big_sepL_impl_bupd_frame
#print axioms DimSum.big_sepM_impl_rel
#print axioms DimSum.big_sepM_impl_bupd_frame
#print axioms DimSum.big_sepM2_union
#print axioms DimSum.big_sepM2_delete_2
#print axioms DimSum.big_sepS_exist
#print axioms DimSum.big_sepS_map_img_1
#print axioms DimSum.big_sepS_dom

end Logic

end DimSumTest.Base
