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

example (x : Nat) : ∃ y z, x = y ∧ (True → y = z) ∧ True := by
  split!

example (x : Nat) (h : x ≠ 0) : x = 0 ∨ ∃ y, x = y := by
  split!

example (x : Nat) : ∃ y, (some (y,x)) = some (x,x) := by
  split!

example (f : Nat → Nat) (x y : Nat) (h : x = y) : f x = f y := by
  fail_if_success solve | split!
  exact congrArg f h

example (f : Nat → Nat) [SplitAssumeInj Eq Eq f] (x y : Nat) (h : x = y) : f x = f y := by
  split!

example (o : Option Nat) (x y : Nat) (h : o = some x) (he : x = y) : o = some y := by
  split!

section
open Iris Iris.BI
variable {PROP : Type _} [BI PROP] [BIAffine PROP] (P Q : PROP)
local bi PROP

example : P ∗ emp ∗ Q ⊢ Q ∗ P := by
  iIntros!
  iframe

example : (∃ x : Nat, ⌜x = 1⌝ ∗ P) ∗ Q ⊢ Q ∗ P := by
  iintro h
  iDestruct?
  iframe

example : P ∗ □ Q ⊢ Q ∗ P ∗ Q := by
  iIntros!
  iframe
  isplitl <;> iassumption

example : True ∗ P ⊢ P := by
  iIntros!
  iassumption

example : False ∗ P ⊢ Q := by
  iIntros!

example (x : Nat) : P ⊢ ∃ y : Nat, ⌜x = y ∧ True⌝ ∗ P := by
  iintro h
  iSplit!

example (f : Nat → PROP) : ⊢ ∀ x, (∃ y, ⌜x = y⌝ ∗ f y) -∗ f x := by
  iIntros!
  iassumption

example : P ∗ Q ⊢ Q ∗ P := by
  iintro h
  fail_if_success iSplit_step
  icases h with ⟨hp,hq⟩
  iframe

example (f : Nat → PROP) : ⊢ ∀ x, (∃ y, ⌜some x = some y⌝ ∗ f y) -∗ f x := by
  iIntros!
  iassumption

example (f : Nat → PROP) (o : Option Nat) (n : Nat) (h : o = some n) :
    (∃ x, ⌜o = some x⌝ ∗ f x) ⊢ f n := by
  iIntros!
  iassumption

example (φ : Prop) (h : φ) : P ⊢ ⌜φ⌝ ∗ P := by
  iintro hP
  iSplit!

example (x : Nat) : P ⊢ ∃ y : Nat, ⌜x = y⌝ ∗ ⌜y = x⌝ ∗ P := by
  iintro hP
  iSplit!

-- An older hypothesis named h is inaccessible to a named icases.
example (R : PROP) : P ∗ Q ⊢ R -∗ R := by
  iintro h h
  fail_if_success iDestructSome
  iexact h

example (f : Nat → PROP) (n : Nat) : (∃ x, ⌜x = n⌝ ∗ f x) ⊢ f n := by
  iintro h
  iDestruct?
  fail_if_success iassumption
  iDestruct!
  iassumption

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

example (m : NatMap Nat) (x : Nat) : (<[3 := 1]> (<[2 := x]> m)) !!! 2 = x := by
  simplify_map_eq'

example (m : NatMap Nat) (x i j : Nat) (h : i ≠ j) : (<[i := 1]> (<[j := x]> m)) !!! j = x := by
  simpl_map_total (disch := assumption)

example (m : NatMap Nat) (x i j : Nat) (h : j ≠ i) : (<[i := 1]> (<[j := x]> m)) !!! j = x := by
  simplify_map_eq' (disch := exact Ne.symm h)

example (m : NatMap Nat) (x i : Nat) (h : m !! i = some x) : m !!! i = x := by
  simplify_map_eq'

example (m : NatMap Nat) (x i : Nat) (h : m !! i = some x) (h' : m !!! i = 42) : x = 42 := by
  simplify_map_eq'
  assumption

example (m : NatMap Nat) (i : Nat) (h : 42 = m !!! i) : m !!! i = 42 := by
  simplify_map_eq'

example (m : NatMap Nat) (x i j : Nat) (h : i ≠ j) : (<[i := 1]> (<[j := x]> m)) !! j = some x := by
  simplify_map_eq'

example (m : NatMap Nat) (i j : Nat) (h : j ≠ i) (h' : (<[i := 1]> m) !!! j = 1) : m !!! j = 1 := by
  simplify_map_eq' (disch := exact Ne.symm h)

-- Simplifying the lookup in h' should keep the equation available.
example (m : NatMap Nat) (i j : Nat) (h : j ≠ i) (h' : (<[i := 1]> m) !!! j = 1) :
    ∃ v, m !!! j = v := by
  simplify_map_eq' (disch := exact Ne.symm h)
  exact ⟨m !!! j,h'.symm⟩

-- Opposite rewrites should stop after one orientation.
example (m : NatMap Nat) (i j : Nat) (h : m !!! i = m !!! j) (_ : m !!! j = m !!! i) : m !!! i = m !!! j := by
  simplify_map_eq'

example (m : NatMap Nat) (i j : Nat) : (<[i := 1]> m) !!! j = if i = j then 1 else m !!! j := by
  fail_if_success solve | simplify_map_eq'
  exact lookup_total_insert _ _ _ _

example (m : NatMap Nat) (i j : Nat) (h : i = j) (x : Nat) :
    (<[i := x]> m) !! j = some x := by
  simplify_map_eq'/=

example {α : Type} (m : GMap Nat α) (x : α) (h : m !! 1 = some x) :
    (<[2 := x]> m) !! 1 = some x := by
  simplify_map_eq'
  exact h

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
  simplify_map_list

example (m : NatMap Nat) (x : Nat) :
    map_preserved [1,1] (<[1 := x]> m) m ↔ m !!! 1 = x := by
  simplify_map_list

example (m : NatMap Nat) (x : Nat) (h : map_list_included [1,2] m) :
    map_list_included [1,2] (<[4 := x]> (<[1 := 0]> m)) := by
  simplify_map_list
  exact h

example (m : NatMap Nat) (h : map_list_included [3,4] m)
    (h' : map_list_included [1,2] m) : (m !! 2).isSome ∧ (m !! 4).isSome := by
  constructor <;> simplify_map_list

example (m : NatMap Nat) (h : map_list_included [3,4] m)
    (k : Nat) (hk : k ∈ [3,4]) : (m !! k).isSome := by
  fail_if_success solve | simplify_map_list
  exact map_list_included_is_Some _ _ _ h hk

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

-- Check that a rejected callback actually works when chosen explicitly.
local macro "manual_split " tac:tactic : tactic =>
  `(tactic| ((fail_if_success split_step ($tac:tactic)); $tac:tactic))
local macro "manual_isplit " tac:tactic : tactic =>
  `(tactic| ((fail_if_success iSplit_step ($tac:tactic)); $tac:tactic))

section
variable (P Q : Prop)

example (h : P → Q) (p : P) : Q ∧ (True → Q) := by
  split_tac (apply h)

example (h : P → Q) (p : P) : Q ∧ True := by
  constructor
  split_step (apply h)
  exact p
  exact True.intro

example (h : P → Q) (p : P) : Q ∧ Q := by
  constructor
  split_tac (all_goals exact h p)
  exact h p

example (h : P → Q) (p : P) : Q := by
  fail_if_success split_step (skip)
  fail_if_success split_step (apply id)
  split_tac skip
  exact h p

example (n : Nat) (f : Nat → Prop) (h : f n) : ∃ m, f m ∧ m = n := by
  split_tac fail

example (f : Nat → Prop) (h : f 4) : ∃ m, f m ∧ True := by
  split_tac (exact h)

example (R : Prop) (h : P → Q) (p : P) : Q ∨ R := by
  manual_split (left; apply h)
  exact p

end

section
open Iris Iris.BI
variable {PROP : Type _} [BI PROP] [BIAffine PROP] (P Q : PROP)
local bi PROP

example (n : Nat) (h : P ⊢ Q) : P ⊢ ∃ m : Nat, ⌜n = m⌝ ∗ Q := by
  iintro hp
  iSplit_tac (iapply h $$ hp)

example : P ∗ Q ⊢ Q ∗ P := by
  iintro h
  manual_isplit (icases h with ⟨hp,hq⟩; iframe)

example (h : P ⊢ Q) : (P ⊢ Q) ∧ (P ⊢ Q) := by
  constructor
  iintro hp
  iSplit_tac (all_goals iapply h $$ hp)
  exact h

example (h : P ⊢ Q) : P ⊢ Q := by
  iintro hp
  fail_if_success iSplit_step (skip)
  iSplit_tac skip
  iapply h $$ hp

end

inductive Emits : Nat → Nat → Prop where
  | next (n : Nat) : Emits n (n+1)

example (i j k : Nat) (h : Emits i j) (h' : Emits j k) : k = i+2 := by
  inv_all Emits
  rfl

example (i j k : Nat) (h : Emits i j) (h' : Emits j k) : Emits (i+1) k := by
  inv_all (Emits i)
  exact h'

example (i j : Nat) (h : Emits i j) : j = i+1 := by
  inv/= h

example (P Q : Prop) (h : Q) : P ∨ Q := by
  fail_if_success econs 0
  fail_if_success econs 3
  econs 2
  exact h

example (P Q : Prop) (h : P) : P ∨ Q := by
  econs
  exact h

example (i j : Nat) (h : Emits i j) : j = i+1 ∧ Emits i j := by
  constructor
  inv_all_tac @Emits
  rfl
  exact h

example (P Q R : Prop) (h : ∃ _ : Nat, (P ∧ Q) ∨ (P ∧ R)) : P := by
  destruct! <;> assumption

example (P : Nat → Prop) (i : Nat) (h : ∃ x, some i = some x ∧ P x) : P i := by
  destruct!
  assumption

example (p q : Nat × Nat) (h : match p with | (i,j) => i = j) : p.1 = p.2 ∧ q = q := by
  destruct!/=
  guard_hyp q : Nat × Nat
  constructor <;> rfl

example (P Q : Prop) (h : P ∧ Q) : P ∧ Q := by
  constructor
  destruct_go (all_goals assumption)
  exact h.2

example (P : Prop) (h : P) : P := by
  destruct_go skip
  exact h

example (P Q : Nat → Prop) (p q : Nat × Nat)
    (h : match p with | (i,j) => P i ∧ Q j) : P p.1 ∧ q = q := by
  destruct!
  fail_if_success guard_hyp p : Nat × Nat
  guard_hyp q : Nat × Nat
  exact ⟨by assumption,rfl⟩

example (P Q : Prop) (h : ∃ _ : Nat, (P ∨ P) ∧ Q) : Q ∧ P := by
  constructor
  destruct! <;> assumption
  guard_hyp h : ∃ _ : Nat, (P ∨ P) ∧ Q
  destruct! <;> assumption

example (P Q : Prop) (h : P ∨ Q) (p : P → False) : Q := by
  destruct_go (exfalso; apply p; assumption)
  assumption

example (P Q R : Prop) (h : ¬P) (hr : R) : (P ∧ Q) ∨ R := by
  split!

example (P Q R : Prop) (h : ¬P) (hr : R) : R ∨ (P ∧ Q) := by
  split!

example (P R : Prop) (h : P → False) (hr : R) : (∃ _ : Nat, P) ∨ R := by
  split!

example (x y : Int) (f : Bool → Prop) (ht : f true) (hf : f false) :
    f (decide (x < y)) := by
  case_bool_decide (_ < _) as h
  case pos =>
    guard_hyp h : x < y
    exact ht
  case neg =>
    guard_hyp h : ¬ x < y
    exact hf

example (x y z : Int) (f : Bool → Prop) (h : f (decide (y < z)))
    (ht : f true) (hf : f false) : f (decide (x < z)) ∧ f (decide (y < z)) := by
  constructor
  case_bool_decide (x < _) as hx
  · guard_hyp h : f (decide (y < z))
    exact ht
  · guard_hyp h : f (decide (y < z))
    exact hf
  exact h

example (x y : Nat) (f : Bool → Prop) (ht : f true) (hf : f false) :
    f (decide (x = y)) := by
  fail_if_success case_bool_decide (_ < _)
  case_bool_decide <;> assumption

example (x y z : Nat) (f : Bool → Prop) (h : f (decide (y < z)))
    (ht : f true) (hf : f false) : f (decide (x < z)) ∧ f (decide (y < z)) := by
  constructor
  case_bool_decide (_ < _) as hy
  · guard_hyp hy : y < z
    guard_hyp h : f true
    case_bool_decide <;> assumption
  · guard_hyp hy : ¬y < z
    guard_hyp h : f false
    case_bool_decide <;> assumption
  exact h

example (x : Int) (f : Bool → Prop) (ht : f true) (hf : f false) :
    f (decide (0 < x)) := by
  case_bool_decide (0 < _) <;> assumption

example (p : Prop) [Decidable p] (f : Bool → Prop) (h : ∀ x : Nat, f (decide (x = 0)))
    (ht : f true) (hf : f false) : f (decide p) ∧ f (decide (3 = 0)) := by
  constructor
  case_bool_decide _ as hp
  · guard_hyp hp : p
    exact ht
  · guard_hyp hp : ¬p
    exact hf
  exact h 3

example (x : Nat) (p : Prop) [Decidable p] (f : Bool → Prop) (h : f (decide p))
    (ht : f true) (hf : f false) : f (decide (x = 0)) ∧ f (decide p) := by
  constructor
  case_bool_decide (_ = 0) as hx
  · guard_hyp hx : x = 0
    exact ht
  · guard_hyp hx : x ≠ 0
    exact hf
  exact h

example (n : Nat) (f : Bool → Prop) (ht : f true) (hf : f false) : f (decide (n < 2)) := by
  fail_if_success case_bool_decide (n = _)
  fail_if_success case_bool_decide (n < 1)
  fail_if_success case_bool_decide (n+1)
  fail_if_success case_bool_decide (n < nonexistent)
  case_bool_decide (n < _) <;> assumption

example (m : NatMap Nat) (P : NatMap Nat → Prop)
    (h : P (<[0 := 4]> (<[1 := 2]> (<[2 := 8]> m)))) :
    P (<[2 := 8]> (<[1 := 2]> (<[0 := 4]> m))) := by
  sort_map_insert
  exact h

example (m : NatMap Nat) (P : NatMap Nat → Prop)
    (h : P (<[0 := 4]> (<[1 := 2]> (<[1 := 3]> m)))) :
    P (<[1 := 2]> (<[0 := 4]> (<[1 := 3]> m))) := by
  sort_map_insert
  exact h

example (m : NatMap Nat) (i : Nat) (P : NatMap Nat → Prop)
    (h : P (<[i := 2]> (<[1 := 8]> m))) : P (<[i := 2]> (<[1 := 8]> m)) := by
  sort_map_insert
  exact h

example (m : GMap Ident Int) (P : GMap Ident Int → Prop)
    (h : P (<[Ident.ofString "R0" := 2]> (<[Ident.ofString "PC" := 1]> m))) :
    P (<[Ident.ofString "PC" := 1]> (<[Ident.ofString "R0" := 2]> m)) := by
  sort_map_insert
  exact h

example (R : (Nat → GMap Nat Nat) → Prop)
    (m : GMap Nat Nat) (h : R (fun x => <[2:=x]>(<[0:=4]>m))) :
    R (fun x => <[2:=x]>(<[0:=4]>m)) := by
  sort_map_insert
  exact h

local notation "domₙ " m => (Iris.Std.FiniteMap.dom_set m : GSet Nat)

example (m : GMap Nat Bool) (i : Nat) (v : Bool) (h : m !! i = some v) :
    decide (i ∈ domₙ m) = true := by
  simpl_map_decide

example (m : GMap Nat Bool) (i : Nat) (h : m !! i = none) :
    (if i ∈ domₙ m then 0 else 1) = 1 := by
  simpl_map_decide

example (m : GMap Nat Bool) (s : GSet Nat) (i : Nat) (v : Bool)
    (hd : s ## domₙ m) (h : m !! i = some v) :
    decide (i ∈ s) = false := by
  simpl_map_decide

example (s t u : GSet Nat) (i : Nat) (h : i ∈ s) (hd : s ## t) (hd' : u ## t) :
    (if i ∈ t then 0 else if i ∈ s then 1 else 2) = 1 ∧ u ## t := by
  constructor
  simpl_map_decide
  exact hd'

example (s t : GSet Nat) (i : Nat) (_h : i ∉ s) (_hd : s ## t) :
    (if i ∈ t then 0 else 1) = 1 ∨ i ∈ t := by
  simpl_map_decide
  guard_target =ₛ ((if i ∈ t then 0 else 1) = 1 ∨ i ∈ t)
  by_cases ht : i ∈ t
  · exact .inr ht
  · exact .inl (ite_eq_right ht)

example (s t : GSet Nat) (i : Nat) (h : i ∈ s) (hh : i ∈ s → i ∈ t) :
    decide (i ∈ t) = true := by
  fail_if_success solve | simpl_map_decide
  exact decide_eq_true (hh h)

example {K S} [LawfulSet S K] (s t u : S) (h : s ## u) (ht : t ⊆ u) : t ## s := by
  fast_set_solver

example {K S} [LawfulSet S K] (s t u : S) : (s ∪ t) \ u = (s \ u) ∪ (t \ u) := by
  fast_set_solver

example {K S} [LawfulSet S K] (s t : S) (i : K) (hi : i ∈ s) (h : s ## t) :
    i ∉ t := by
  fast_set_solver

example {K : Type} (l : List K) (i j : K) (h : i ≠ j) :
    i ∈ l ++ [j] ↔ i ∈ l := by
  fast_set_solver

example (m : GMap Nat Nat) (k v : Nat) (hk : m !! k = some v) :
    k ∈ (Iris.Std.FiniteMap.dom_set m : GSet Nat) := by
  fast_set_solver

example (s t : GSet Nat) (i : Nat) (h : i ∉ s) (hd : s ## t) : i ∉ s ∧ s ## t := by
  suffices i ∉ t ∨ i ∈ t from ⟨h,hd⟩
  fail_if_success solve | left; fast_set_solver
  exact Classical.em _ |>.symm
example (s t : GSet Nat) (i : Nat) (_h : i ∉ s) (_hd : s ## t) :
    decide (i ∈ t) = false ∨ i ∈ t := by
  simpl_map_decide
  guard_target =ₛ (decide (i ∈ t) = false ∨ i ∈ t)
  case_bool_decide
  · exact .inr (by assumption)
  · exact .inl (by trivial)

section
variable (P : Nat → Prop) (i j : Nat)
example (h : ∀ x, x = i → P x) : P i := by
  specialize_hyps
  exact h

example (h : ∀ x, i = x → P x) : P i := by
  specialize_hyps
  exact h

example (h : ∀ x, x = i ∧ True → P x) : P i := by
  specialize_hyps
  exact h

example (R : Nat → Prop) (h : ∀ x, R x → P x) (hr : R i) (hu : ∀ y, R y → y = i) :
    P i ∧ (∀ y, R y → y = i) := by
  specialize_hyps
  exact ⟨h i hr,hu⟩

example (h : ∀ x, i = x → ∀ y, y = x → P y) : P i := by
  specialize_hyps
  exact h

example (he : i = j) (h : ∀ x, i = x → P x) : P j := by
  specialize_hyps
  exact h j he

example (h : ∀ x, x = i ∨ x = j → P x) : P i ∧ P j := by
  specialize_hyps
  exact ⟨h i (.inl rfl),h j (.inr rfl)⟩
end

example (P Q : Nat → Prop) (h : ∀ i, P i → Q i) (p : P 4) : Q 4 := by
  exploit h
  · exact p
  intro h'
  exact h'

example (P Q R : Nat → Prop) (h : ∀ i, P i → Q i → R i) (p : P 0) (q : Q 0) : R 0 := by
  fail_if_success exploit (h _ _)
  exploit h
  · exact p
  · exact q
  exact id

example (P Q : Prop) (h : P → Q) (p : P) : Q ∧ P := by
  constructor
  exploit @h
  · exact p
  · exact id
  exact p

example (f : Nat → Nat) (i : Nat) : f i = f i := by
  exploit (f i)
  intro n
  guard_target =ₛ n = n
  rfl

example (P : Nat → Prop) (h : ∀ i, P i) : P 42 := by
  exploit h
  intro hp
  exact hp

example (P : Nat → Prop) (i : Nat) (h : ∀ x, x = i → P x) : P i ∧ P i := by
  constructor
  specialize_hyps
  exact h
  exact h i rfl

example (P Q : Nat → Prop) (h : ∀ i, P i → Q i) (i : Nat) (p : P i) : Q i := by
  exploit (h i)
  · exact p
  exact id

example (R : Nat → Prop) (h : ∀ i, R i) : ∃ i, R i := by
  exploit h
  · intro hi
    exact ⟨_,hi⟩
  exact 0

end DimSumTest.Base
