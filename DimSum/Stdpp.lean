/-
Adapted from std++ at 4bfcd9aa (base.v, fin_sets.v, fin_maps.v, list*.v, numbers.v and pretty.v).
Copyright: std++ developers and contributors. See third_party/stdpp/LICENSE.
-/
module

public import Batteries.Data.List.Perm
public import Iris.Std.RocqPorting
public import Iris.Std.PartialMap
public import Iris.Std.HeapInstances
public import Iris.Std.GenSetsInstances

/-! Operations needed by DimSum in addition to the Iris-Lean finite map and set interfaces. -/

@[expose] public section

namespace DimSum

open Iris.Std Iris.Std.LawfulPartialMap

@[rocq_alias stdpp.base.SqSubsetEq]
class SqSubsetEq (A : Type _) where
  sqsubseteq : A → A → Prop

attribute [rocq_alias stdpp.base.sqsubseteq] SqSubsetEq.sqsubseteq
export SqSubsetEq (sqsubseteq)
scoped infix:50 " ⊑ " => sqsubseteq
scoped notation "(⊑)" => sqsubseteq
scoped notation "(" x " ⊑.)" => sqsubseteq x
scoped notation "(.⊑ " y ")" => fun x => sqsubseteq x y

@[rocq_alias stdpp.base.Inj]
class Inj {A B : Type _} (R : A → A → Prop) (S : B → B → Prop) (f : A → B) : Prop where
  inj (x y : A) : S (f x) (f y) → R x y

@[rocq_alias stdpp.base.Inj2]
class Inj2 {A B C : Type _} (R₁ : semiOutParam (A → A → Prop)) (R₂ : semiOutParam (B → B → Prop))
    (S : C → C → Prop) (f : A → B → C) : Prop where
  inj2 (x₁ x₂ y₁ y₂) : S (f x₁ x₂) (f y₁ y₂) → R₁ x₁ y₁ ∧ R₂ x₂ y₂

section Injectivity
variable {A B C : Type _} {R₁ : A → A → Prop} {R₂ : B → B → Prop}
  {S : C → C → Prop} {f : A → B → C} [h : Inj2 R₁ R₂ S f]

@[rocq_alias stdpp.base.inj2_inj_1]
instance inj2_inj_1 (y : B) : Inj R₁ S (fun x => f x y) :=
  ⟨fun x x' he => (h.inj2 x y x' y he).1⟩

@[rocq_alias stdpp.base.inj2_inj_2]
instance inj2_inj_2 (x : A) : Inj R₂ S (f x) :=
  ⟨fun y y' he => (h.inj2 x y x y' he).2⟩

@[rocq_alias stdpp.base.pair_inj]
instance pair_inj : Inj2 Eq Eq Eq (@Prod.mk A B) := ⟨fun _ _ _ _ => Prod.mk.inj⟩

end Injectivity

/-- Selection is part of the interface. Rec later uses a selector that returns only blocks. -/
@[rocq_alias stdpp.base.Infinite]
class Infinite (A : Type _) where
  fresh : List A → A
  is_fresh (xs : List A) : fresh xs ∉ xs
  perm {xs ys : List A} : xs.Perm ys → fresh xs = fresh ys

section Fresh
variable {A S : Type _} [LawfulFiniteSet S A] [Infinite A]

@[rocq_alias stdpp.fin_sets.set_fresh]
def set_fresh (X : S) : A := Infinite.fresh (FiniteSet.toList X)

@[rocq_alias stdpp.fin_sets.fresh_list]
def fresh_list : Nat → S → List A
  | 0, _ => []
  | n + 1, X => let a := set_fresh X; a :: fresh_list n ({a} ∪ X)

@[rocq_alias stdpp.fin_sets.length_fresh_list]
theorem length_fresh_list (n : Nat) (X : S) : (fresh_list n X).length = n := by
  induction n generalizing X <;> simp [fresh_list, *]

@[rocq_alias stdpp.fin_sets.fresh_list_is_fresh]
theorem fresh_list_is_fresh {n : Nat} {X : S} {a : A} (ha : a ∈ fresh_list n X) : a ∉ X := by
  induction n generalizing X with
  | zero => cases ha
  | succ n ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · exact fun h => Infinite.is_fresh _ (mem_toList.mpr h)
    · exact fun h => ih ht (mem_union.mpr (.inr h))

@[rocq_alias stdpp.fin_sets.NoDup_fresh_list]
theorem NoDup_fresh_list (n : Nat) (X : S) : (fresh_list n X).Nodup := by
  induction n generalizing X with
  | zero => exact .nil
  | succ n ih =>
    refine List.nodup_cons.mpr ⟨fun h => fresh_list_is_fresh h ?_, ih _⟩
    exact mem_union.mpr (.inl (mem_singleton.mpr rfl))

end Fresh

section Maps

/-- Keep the value type last so Iris's partial-map instances can infer
the map constructor even when a comparison function is explicit. -/
abbrev GMap (K : Type _) [Ord K] (A : Type _) := Std.ExtTreeMap K A compare
abbrev GSet (K : Type _) [Ord K] := Std.ExtTreeSet K compare

variable {K : Type _} {M : Type _ → Type _} {A : Type _}

scoped infixl:75 " !! " => Iris.Std.PartialMap.get?
scoped notation:75 m:75 " !!! " i:76 => Iris.Std.PartialMap.getD m i default
scoped notation:75 "<[" i " := " x "]>" m:76 => Iris.Std.PartialMap.insert m i x

@[rocq_alias stdpp.fin_maps.lookup_total_correct]
theorem lookup_total_correct [PartialMap M K] [Inhabited A] (m : M A) (i : K) (x : A)
    (h : m !! i = some x) : m !!! i = x := by
  rw [PartialMap.getD,h]
  rfl

section TotalLookup
variable [LawfulPartialMap M K] [Inhabited A]

@[rocq_alias stdpp.fin_maps.lookup_total_insert]
theorem lookup_total_insert [DecidableEq K] (m : M A) (i j : K) (x : A) :
    (<[i := x]> m) !!! j = if i = j then x else m !!! j := by
  unfold PartialMap.getD
  rw [get?_insert]
  split <;> rfl

@[rocq_alias stdpp.fin_maps.lookup_total_insert_eq]
theorem lookup_total_insert_eq (m : M A) (i : K) (x : A) :
    (<[i := x]> m) !!! i = x :=
  lookup_total_correct _ _ _ (get?_insert_eq rfl)

@[rocq_alias stdpp.fin_maps.lookup_total_insert_ne]
theorem lookup_total_insert_ne (m : M A) (i j : K) (x : A) (hne : i ≠ j) :
    (<[i := x]> m) !!! j = m !!! j := by
  unfold PartialMap.getD
  rw [get?_insert_ne hne]

end TotalLookup

@[rocq_alias stdpp.fin_maps.map_agree]
def map_agree [PartialMap M K] (m₁ m₂ : M A) : Prop :=
  ∀ i, match m₁ !! i, m₂ !! i with
    | some x, some y => x = y
    | _, _ => True

@[rocq_alias stdpp.fin_maps.map_agree_spec]
theorem map_agree_spec [PartialMap M K] {m₁ m₂ : M A} :
    map_agree m₁ m₂ ↔ ∀ i x y, m₁ !! i = some x → m₂ !! i = some y → x = y := by
  constructor
  · intro h i x y hx hy
    simpa only [hx, hy] using h i
  · intro h i
    cases hx : m₁ !! i <;> cases hy : m₂ !! i
    · trivial
    · trivial
    · trivial
    · exact h _ _ _ hx hy

def alter [PartialMap M K] (f : A → A) (i : K) (m : M A) : M A :=
  match m !! i with
  | some x => <[i := f x]> m
  | none => m

theorem lookup_alter_eq [LawfulPartialMap M K] (f : A → A) (i : K) (m : M A) :
    alter f i m !! i = (m !! i).map f := by
  unfold alter
  cases h : m !! i with
  | none => exact h
  | some x => exact get?_insert_eq rfl

theorem lookup_alter_ne [LawfulPartialMap M K] (f : A → A) {i j : K} (m : M A) (h : i ≠ j) :
    alter f i m !! j = m !! j := by
  unfold alter
  cases m !! i with
  | none => rfl
  | some x => exact get?_insert_ne h

@[rocq_alias stdpp.fin_maps.map_img]
def map_img {S : Type _} [FiniteMap M K] [LawfulSet S A] (m : M A) : S :=
  LawfulSet.ofList ((FiniteMap.toList m).map Prod.snd)

@[rocq_alias stdpp.fin_maps.elem_of_map_img]
theorem elem_of_map_img {S : Type _} [LawfulFiniteMap M K] [LawfulSet S A] {m : M A} {x : A} :
    x ∈ (map_img m : S) ↔ ∃ i, m !! i = some x := by
  rw [map_img, ← LawfulSet.mem_ofList, List.mem_map]
  constructor
  · rintro ⟨⟨i,x⟩, h, rfl⟩
    exact ⟨i, toList_get.mp h⟩
  · rintro ⟨i, h⟩
    exact ⟨(i,x), toList_get.mpr h, rfl⟩

end Maps

section Curry

variable {I J A : Type _} {M N P : Type _ → Type _}
  [LawfulFiniteMap M I] [LawfulFiniteMap N J] [LawfulFiniteMap P (I × J)]

/-- Use std++'s right fold order (fin_maps.v, map_fold_foldr). -/
def curryEntries (l : List ((I × J) × A)) : M (N A) :=
  l.foldr (fun ((i, j), x) acc => <[i := <[j := x]> ((acc !! i).getD ∅)]> acc) ∅

@[rocq_alias stdpp.fin_maps.map_curry]
def map_curry (m : P A) : M (N A) := curryEntries (FiniteMap.toList m)

@[rocq_alias stdpp.fin_maps.lookup_map_curry]
theorem lookup_map_curry (m : P A) (i : I) (j : J) :
    ((map_curry m : M (N A)) !! i).bind (fun r => r !! j) = m !! (i, j) := by
  classical
  unfold map_curry
  conv => rhs; rw [← LawfulFiniteMap.ofList_toList (m := m)]
  change _ = (PartialMap.ofList (FiniteMap.toList m) : P A) !! (i, j)
  generalize FiniteMap.toList m = l
  induction l with
  | nil =>
    change ((∅ : M (N A)) !! i).bind _ = (∅ : P A) !! (i, j)
    rw [get?_empty, get?_empty]; rfl
  | cons e l ih =>
    obtain ⟨⟨i', j'⟩, x⟩ := e
    let a : M (N A) := curryEntries l
    change ((<[i' := <[j' := x]> ((a !! i').getD ∅)]> a) !! i).bind _ = _
    rw [ofList_cons]
    by_cases hi : i' = i
    · subst i'
      rw [get?_insert_eq rfl]
      simp only [Option.bind]
      by_cases hj : j' = j
      · subst j'; rw [get?_insert_eq rfl, get?_insert_eq rfl]
      · rw [get?_insert_ne hj, get?_insert_ne (by simp [hj]), ← ih]
        change ((a !! i).getD ∅) !! j = (a !! i).bind _
        cases a !! i with
        | none => exact get?_empty j
        | some => rfl
    · rw [get?_insert_ne hi, get?_insert_ne (by simp [hi])]
      exact ih

@[rocq_alias stdpp.fin_maps.lookup_map_curry_None]
theorem lookup_map_curry_None (m : P A) (i : I) :
    (map_curry m : M (N A)) !! i = none ↔ ∀ j, m !! (i, j) = none := by
  have nempty : ∀ l : List ((I × J) × A), (curryEntries l : M (N A)) !! i ≠ some ∅ := by
    intro l
    induction l with
    | nil => rw [show (curryEntries [] : M (N A)) = ∅ from rfl, get?_empty]; simp
    | cons e l ih =>
      obtain ⟨⟨i', j'⟩, x⟩ := e
      let a : M (N A) := curryEntries l
      change (<[i' := <[j' := x]> ((a !! i').getD ∅)]> a) !! i ≠ some ∅
      by_cases h : i' = i
      · rw [get?_insert_eq h]
        exact fun he => insert_ne_empty (Option.some.inj he)
      · rwa [get?_insert_ne h]
  constructor
  · intro h j
    rw [← lookup_map_curry (M := M) (N := N), h]; rfl
  · intro h
    cases he : (map_curry m : M (N A)) !! i with
    | none => rfl
    | some r =>
      have hr : r = ∅ := eq_empty_iff.mpr fun j => by
        specialize h j
        rw [← lookup_map_curry (M := M) (N := N), he] at h
        exact h
      exact (nempty (FiniteMap.toList m) (hr ▸ he)).elim

@[rocq_alias stdpp.fin_maps.map_curry_non_empty]
theorem map_curry_non_empty (m : P A) (i : I) (x : N A) :
    (map_curry m : M (N A)) !! i = some x → x ≠ ∅ := by
  rintro h rfl
  have he := (lookup_map_curry_None (M := M) (N := N) m i).mpr fun j => by
    rw [← lookup_map_curry (M := M) (N := N), h]
    exact get?_empty j
  simp [h] at he

end Curry

/-- In the first-key induction of std++ the enumerated tail is the enumeration
of the map with its first key removed. Iris allows another ordering after
deletion. Carrying the actual tail alongside the map suffices for fold proofs. -/
theorem map_list_ind_of_perm {K M A} [LawfulFiniteMap M K] (P : M A → List (K × A) → Prop)
    (hnil : P ∅ []) (hcons : ∀ k x m l, m !! k = none → P m l →
      P (<[k := x]> m) ((k,x) :: l)) (m : M A) {xs}
    (hp : List.Perm xs (FiniteMap.toList m)) : P m xs := by
  classical
  have aux (l : List (K × A)) (hl : NoDupKeys l) : P (PartialMap.ofList l) l := by
    induction l with
    | nil => exact hnil
    | cons e l ih =>
      obtain ⟨k, x⟩ := e
      have ht := noDupKeys_cons hl
      apply hcons k x _ l _ (ih ht)
      apply get?_ofList_none _ ht
      rintro ⟨v, hv⟩
      exact (List.nodup_cons.mp hl).1 (List.mem_map.mpr ⟨(k,v), hv, rfl⟩)
  have hd : NoDupKeys xs := (hp.symm.map Prod.fst).nodup toList_noDupKeys
  have he : PartialMap.ofList xs = m := by
    apply equiv_iff_eq.mp
    intro k
    apply Option.ext
    intro x
    exact (LawfulFiniteMap.mem_ofList hd).symm.trans (hp.mem_iff.trans toList_get)
  rw [← he]
  exact aux xs hd

theorem map_list_ind {K M A} [LawfulFiniteMap M K] (P : M A → List (K × A) → Prop)
    (hnil : P ∅ []) (hcons : ∀ k x m l, m !! k = none → P m l →
      P (<[k := x]> m) ((k,x) :: l)) (m : M A) : P m (FiniteMap.toList m) :=
  map_list_ind_of_perm P hnil hcons m .rfl

section Find
variable {A : Type _} (P : A → Prop) [DecidablePred P]

@[rocq_alias stdpp.list_misc.list_find]
def list_find : List A → Option (Nat × A)
  | [] => none
  | x :: l => if P x then some (0, x) else (list_find l).map fun (i,y) => (i+1, y)

@[rocq_alias stdpp.list_misc.list_find_Some]
theorem list_find_Some (l : List A) (i : Nat) (x : A) :
    list_find P l = some (i,x) ↔
      l[i]? = some x ∧ P x ∧ ∀ j y, l[j]? = some y → j < i → ¬P y := by
  induction l generalizing i with
  | nil => simp [list_find]
  | cons y l ih =>
    rw [list_find]
    split
    next hy =>
      constructor
      · rintro h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨rfl, hy, by simp⟩
      · rintro ⟨hi, _, hlt⟩
        cases i with
        | zero => exact congrArg (fun z => some (0,z)) (Option.some.inj hi)
        | succ => exact (hlt 0 y rfl (Nat.zero_lt_succ _) hy).elim
    next hy =>
      constructor
      · intro h
        obtain ⟨⟨j,z⟩, hj, he⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        obtain ⟨hx,hp,hlt⟩ := (ih j).mp hj
        refine ⟨hx,hp,?_⟩
        rintro (_|k) w hw hk
        · exact (Option.some.inj hw : y = w) ▸ hy
        · exact hlt k w hw (Nat.lt_of_succ_lt_succ hk)
      · rintro ⟨hi,hp,hlt⟩
        cases i with
        | zero => exact (hy ((Option.some.inj hi : y = x) ▸ hp)).elim
        | succ i =>
          rw [(ih i).mpr ⟨hi,hp,fun k w hw hk => hlt (k+1) w hw (Nat.succ_lt_succ hk)⟩]
          rfl

end Find

section Lists
variable {A : Type _}

@[rocq_alias stdpp.list_basics.list_difference]
def list_difference [DecidableEq A] : List A → List A → List A
  | [], _ => []
  | x :: l, k => if x ∈ k then list_difference l k else x :: list_difference l k

@[rocq_alias stdpp.list_basics.list_elem_of_difference]
theorem list_elem_of_difference [DecidableEq A] {x : A} {l k : List A} :
    x ∈ list_difference l k ↔ x ∈ l ∧ x ∉ k := by
  induction l with
  | nil => simp [list_difference]
  | cons a l ih =>
    rw [list_difference]
    split <;> simp only [ih, List.mem_cons] <;> grind

/-- Generating rules of stdpp/list_relations.v, including adjacent exchange. -/
@[rocq_alias stdpp.list_relations.submseteq]
inductive Submseteq : List A → List A → Prop where
  | nil : Submseteq [] []
  | skip (x : A) {l₁ l₂} : Submseteq l₁ l₂ → Submseteq (x :: l₁) (x :: l₂)
  | swap (x y : A) (l) : Submseteq (y :: x :: l) (x :: y :: l)
  | cons (x : A) {l₁ l₂} : Submseteq l₁ l₂ → Submseteq l₁ (x :: l₂)
  | trans {l₁ l₂ l₃} : Submseteq l₁ l₂ → Submseteq l₂ l₃ → Submseteq l₁ l₃

scoped infix:50 " ⊆+ " => Submseteq

theorem Submseteq.iff_subperm {xs ys : List A} : xs ⊆+ ys ↔ List.Subperm xs ys := by
  constructor
  · intro h
    induction h with
    | nil => exact .refl _
    | skip x _ ih => exact (List.subperm_cons x).mpr ih
    | swap x y l => exact (List.Perm.swap x y l).subperm
    | cons x _ ih => exact ih.cons_right x
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
  · rintro ⟨l, hp, hs⟩
    apply Submseteq.trans (l₂ := l)
    · have h := hp.symm
      clear hp hs
      induction h with
      | nil => exact .nil
      | cons x _ ih => exact .skip x ih
      | swap x y l => exact .swap x y l
      | trans _ _ h₁ h₂ => exact .trans h₁ h₂
    · clear hp
      induction hs with
      | slnil => exact .nil
      | cons x _ ih => exact .cons x ih
      | cons_cons x _ ih => exact .skip x ih

theorem Submseteq.subset {xs ys : List A} (h : xs ⊆+ ys) : xs ⊆ ys :=
  (iff_subperm.mp h).subset

@[rocq_alias stdpp.list_numbers.seqZ]
def seqZ (m len : Int) : List Int := (List.range len.toNat).map fun i : Nat => Int.ofNat i + m

@[rocq_alias stdpp.list_numbers.fmap_add_seqZ]
theorem fmap_add_seqZ (k m n : Int) : (k + ·) <$> seqZ m n = seqZ (k + m) n := by
  change List.map (k + ·) (seqZ m n) = _
  simp only [seqZ, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply]
  omega

@[rocq_alias stdpp.list_numbers.sum_list_with]
def sum_list_with (f : A → Nat) : List A → Nat
  | [] => 0
  | x :: l => f x + sum_list_with f l

abbrev sum_list : List Nat → Nat := sum_list_with id

end Lists

/-! Rocq strings can contain arbitrary bytes, including ill-formed UTF-8. -/

abbrev Ident := List UInt8

def Ident.ofString (s : String) : Ident := s.toUTF8.data.toList

@[rocq_alias stdpp.pretty.pretty_N_char]
def pretty_N_char : Nat → UInt8
  | 0 => 48 | 1 => 49 | 2 => 50 | 3 => 51 | 4 => 52
  | 5 => 53 | 6 => 54 | 7 => 55 | 8 => 56 | _ => 57

def pretty_N_go (n : Nat) (s : Ident) : Ident :=
  if h : 0 < n then pretty_N_go (n / 10) (pretty_N_char (n % 10) :: s) else s
termination_by n
decreasing_by exact Nat.div_lt_self h (by decide)

attribute [rocq_alias stdpp.pretty.pretty_N_go] pretty_N_go

@[rocq_alias stdpp.pretty.pretty_N_go_step]
theorem pretty_N_go_step {n : Nat} (s : Ident) (h : 0 < n) :
    pretty_N_go n s = pretty_N_go (n / 10) (pretty_N_char (n % 10) :: s) := by
  rw [pretty_N_go, dite_eq_left h]

@[rocq_alias stdpp.pretty.pretty_N]
def pretty_N (n : Nat) : Ident := if n = 0 then [48] else pretty_N_go n []

@[rocq_alias stdpp.numbers.bool_to_Z]
def bool_to_Z (b : Bool) : Int := if b then 1 else 0

section SeqZ

open Iris.Std.PartialMap Iris.Std.FiniteMap Iris.Std.LawfulFiniteMap

variable {M : Type _ → Type _} [LawfulFiniteMap M Int] {A : Type _}

theorem map_seqZ_nil (start : Int) : map_seqZ (M := M) start ([] : List A) = ∅ := by
  rw [map_seqZ,List.mapIdx_nil]
  rfl

@[rocq_alias stdpp.fin_maps.map_seqZ_cons]
theorem map_seqZ_cons (start : Int) (xs : List A) (x : A) :
    map_seqZ (M := M) start (x :: xs) = <[start := x]> map_seqZ (start + 1) xs := by
  unfold map_seqZ
  rw [List.mapIdx_cons,ofList_cons]
  have he : (fun i : Nat => fun v : A => (start + ((i + 1 : Nat) : Int),v)) =
      (fun i : Nat => fun v : A => (start + 1 + (i : Int),v)) := by
    funext i v
    congr 1
    omega
  rw [he]
  simp

@[rocq_alias stdpp.fin_maps.lookup_map_seqZ]
theorem lookup_map_seqZ (start : Int) (xs : List A) (i : Int) :
    map_seqZ (M := M) start xs !! i = if start ≤ i then xs[(i - start).toNat]? else none := by
  induction xs generalizing start with
  | nil => rw [map_seqZ_nil,get?_empty,List.getElem?_nil,ite_self]
  | cons x xs ih =>
    rw [map_seqZ_cons]
    by_cases h : start = i
    · subst i
      simp [get?_insert_eq rfl]
    rw [get?_insert_ne h,ih]
    by_cases hi : start ≤ i
    · rw [ite_eq_left (by omega : start + 1 ≤ i),ite_eq_left hi,
        show (i - start).toNat = (i - (start + 1)).toNat + 1 by omega,List.getElem?_cons_succ]
    rw [ite_eq_right (by omega : ¬ start + 1 ≤ i),ite_eq_right hi]

@[rocq_alias stdpp.fin_maps.lookup_map_seqZ_Some]
theorem lookup_map_seqZ_Some (start : Int) (xs : List A) (i : Int) (x : A) :
    map_seqZ (M := M) start xs !! i = some x ↔ start ≤ i ∧ xs[(i - start).toNat]? = some x := by
  rw [lookup_map_seqZ]
  split <;> simp [*]

@[rocq_alias stdpp.fin_maps.lookup_map_seqZ_None]
theorem lookup_map_seqZ_None (start : Int) (xs : List A) (i : Int) :
    map_seqZ (M := M) start xs !! i = none ↔ i < start ∨ start + xs.length ≤ i := by
  rw [lookup_map_seqZ]
  split
  · rw [List.getElem?_eq_none_iff]
    omega
  · exact iff_of_true rfl (.inl (by omega))

@[rocq_alias stdpp.fin_maps.lookup_map_seqZ_is_Some]
theorem lookup_map_seqZ_is_Some (start : Int) (xs : List A) (i : Int) :
    (map_seqZ (M := M) start xs !! i).isSome ↔ start ≤ i ∧ i < start + xs.length := by
  rw [Option.isSome_iff_ne_none,Ne,lookup_map_seqZ_None]
  omega

@[rocq_alias stdpp.fin_maps.map_seqZ_disjoint]
theorem map_seqZ_disjoint (start₁ start₂ : Int) (xs₁ xs₂ : List A) :
    map_seqZ (M := M) start₁ xs₁ ##ₘ map_seqZ start₂ xs₂ ↔
      start₁ + xs₁.length ≤ start₂ ∨ start₂ + xs₂.length ≤ start₁ ∨
      xs₁.length = 0 ∨ xs₂.length = 0 := by
  constructor
  · intro h
    have h₁ := h start₁
    have h₂ := h start₂
    rw [lookup_map_seqZ_is_Some,lookup_map_seqZ_is_Some] at h₁ h₂
    omega
  · intro h i
    rw [lookup_map_seqZ_is_Some,lookup_map_seqZ_is_Some]
    omega

@[rocq_alias stdpp.fin_maps.map_seqZ_app]
theorem map_seqZ_app (start : Int) (xs₁ xs₂ : List A) :
    map_seqZ (M := M) start (xs₁ ++ xs₂) =
      map_seqZ start xs₁ ∪ map_seqZ (start + xs₁.length) xs₂ := by
  induction xs₁ generalizing start with
  | nil => simp [map_seqZ_nil,union_empty_left]
  | cons x xs ih =>
    rw [List.cons_append,map_seqZ_cons,map_seqZ_cons,ih,union_insert_left]
    rw [show start + (List.length (x :: xs) : Int) = start + 1 + xs.length by
      simp only [List.length_cons]
      omega]

end SeqZ

end DimSum
