/-
Adapted from std++ at 4bfcd9aa (gmap.v 261–277, fin_maps.v 106–107 and mapset.v 35).
Copyright: std++ developers and contributors. See third_party/stdpp/LICENSE.
-/
module

public import DimSum.Stdpp.Countable

/-! The enumeration order of std++ maps and sets at positive keys.
The order of Iris-Lean's storage tree can be different. -/

@[expose] public section

namespace DimSum.Stdpp

/-- The part of countability used to visit keys. The Iris-Lean class
is small. A larger key type can supply the same injection directly. -/
class FoldCode (K : Type _) where
  code : K → Pos
  code_inj : Function.Injective code

instance {K : Type} [Pos.Countable K] : FoldCode K :=
  ⟨Pos.Countable.encode,Pos.encode_inj⟩

/-- A node represents the entry at 1 and subtrees at even and odd keys.
Store the original key with the entry, so decoding is unnecessary. -/
inductive Trie (A : Type _) where
  | empty
  | node (left : Trie A) (value : Option A) (right : Trie A)

namespace Trie

variable {A B : Type _}

def left : Trie A → Trie A
  | .empty => .empty
  | .node l _ _ => l

def right : Trie A → Trie A
  | .empty => .empty
  | .node _ _ r => r

def root : Trie A → Option A
  | .empty => none
  | .node _ v _ => v

def get (t : Trie A) : Pos → Option A
  | .xH => t.root
  | .xO p => t.left.get p
  | .xI p => t.right.get p

def insert (t : Trie A) (x : A) : Pos → Trie A
  | .xH => .node t.left (some x) t.right
  | .xO p => .node (t.left.insert x p) t.root t.right
  | .xI p => .node t.left t.root (t.right.insert x p)

theorem get_empty (p : Pos) : (empty : Trie A).get p = none := by
  induction p <;> simp [get,left,right,root, *]

theorem get_insert (t : Trie A) (x : A) (p q : Pos) :
    (t.insert x p).get q = if p = q then some x else t.get q := by
  induction p generalizing t q <;> cases q <;> simp [insert,get,root,left,right, *]

/-- The accumulator flows from the entry to the left and then the right
subtree. Prepending each visited entry thus lists the right subtree first. -/
def fold (f : A → B → B) (b : B) : Trie A → B
  | .empty => b
  | .node l v r => r.fold f (l.fold f (v.elim b (fun x => f x b)))

def entries : Trie A → List A
  | .empty => []
  | .node l v r => r.entries ++ l.entries ++ v.toList

theorem fold_eq (f : A → B → B) (b : B) (t : Trie A) :
    t.fold f b = t.entries.foldr f b := by
  induction t generalizing b with
  | empty => rfl
  | node l v r hl hr => cases v <;> simp [fold,entries,hl,hr]

theorem entries_parts (t : Trie A) :
    t.entries = t.right.entries ++ t.left.entries ++ t.root.toList := by
  cases t <;> rfl

theorem entries_insert (t : Trie A) (x : A) (p : Pos) (h : t.get p = none) :
    (t.insert x p).entries.Perm (x :: t.entries) := by
  induction p generalizing t with
  | xH =>
    change t.root = none at h
    rw [insert,entries,entries_parts t,h]
    exact List.perm_middle
  | xO p ih =>
    rw [insert,entries,entries_parts t]
    have hp := ih t.left h
    exact ((hp.append_left t.right.entries).append_right _).trans
      (List.perm_middle.append_right _)
  | xI p ih =>
    rw [insert,entries,entries_parts t]
    have hp := ih t.right h
    exact (hp.append_right _).append_right _

def build (key : A → Pos) (xs : List A) : Trie A :=
  xs.foldr (fun x t => t.insert x (key x)) .empty

theorem get_build_none (key : A → Pos) (xs : List A) (p : Pos) :
    (build key xs).get p = none ↔ p ∉ xs.map key := by
  induction xs with
  | nil => simp [build,get_empty]
  | cons a xs ih =>
    change ((build key xs).insert a (key a)).get p = none ↔ _
    by_cases he : key a = p <;> simp [get_insert,he,Ne.symm,ih]

theorem entries_perm (key : A → Pos) (xs : List A) (hn : (xs.map key).Nodup) :
    (build key xs).entries.Perm xs := by
  induction xs with
  | nil => exact .rfl
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    exact (entries_insert (build key xs) a _ ((get_build_none _ _ _).mpr ha)).trans
      ((ih ht).cons a)

theorem get_build_some (key : A → Pos) (xs : List A) (hn : (xs.map key).Nodup)
    (p : Pos) (x : A) : (build key xs).get p = some x ↔ x ∈ xs ∧ key x = p := by
  induction xs with
  | nil => simp [build,get_empty]
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    change ((build key xs).insert a (key a)).get p = some x ↔ _
    rw [get_insert,List.mem_cons,or_and_right]
    split
    · rename_i hp
      constructor
      · rintro he
        cases Option.some.inj he
        exact .inl ⟨rfl,hp⟩
      rintro (⟨rfl,_⟩ | ⟨hx,he⟩)
      · rfl
      exact (ha (List.mem_map.mpr ⟨x,hx,he.trans hp.symm⟩)).elim
    · rename_i hp
      rw [ih ht,or_iff_right]
      rintro ⟨rfl,he⟩
      exact hp he

theorem entries_empty (t : Trie A) (h : ∀ p, t.get p = none) : t.entries = [] := by
  induction t with
  | empty => rfl
  | node l v r il ir =>
    rw [entries, il (fun p => h (.xO p)), ir (fun p => h (.xI p)),show v = none from h .xH]
    rfl

/-- Empty nodes can be compressed as in gmap without changing the fold. -/
theorem entries_ext (t u : Trie A) (h : ∀ p, t.get p = u.get p) : t.entries = u.entries := by
  induction t generalizing u with
  | empty => exact (u.entries_empty fun p => (h p).symm.trans (get_empty p)).symm
  | node l v r il ir =>
    rw [entries,entries_parts u,il u.left (fun p => h (.xO p)), ir u.right (fun p => h (.xI p)),
      show v = u.root from h .xH]

theorem entries_eq_of_get (key : A → Pos) (xs : List A) (hn : (xs.map key).Nodup)
    (t : Trie A) (h : ∀ p x, t.get p = some x ↔ x ∈ xs ∧ key x = p) :
    (build key xs).entries = t.entries := by
  apply entries_ext
  intro p
  apply Option.ext
  intro x
  exact (get_build_some key xs hn p x).trans (h p x).symm

end Trie

open Iris.Std FoldCode

section Sets
variable {K S} [LawfulFiniteSet S K] [FoldCode K]

@[rocq_alias stdpp.gmap.gset_elements]
def elements (s : S) : List K :=
  (Trie.build code (FiniteSet.toList s)).entries

private theorem set_codes (s : S) : ((FiniteSet.toList s).map code).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp LawfulFiniteSet.toList_nodup).imp
    fun hn h => hn (code_inj h)

theorem elements_perm (s : S) : (elements s).Perm (FiniteSet.toList s) :=
  Trie.entries_perm _ _ (set_codes s)

theorem elements_eq_of_get (s : S) (t : Trie K)
    (h : ∀ p k, t.get p = some k ↔ k ∈ s ∧ code k = p) : elements s = t.entries := by
  apply Trie.entries_eq_of_get _ _ (set_codes s)
  intro p k
  exact (h p k).trans (and_congr LawfulFiniteSet.mem_toList.symm Iff.rfl)

theorem elements_nodup (s : S) : (elements s).Nodup :=
  (elements_perm s).symm.nodup LawfulFiniteSet.toList_nodup

theorem mem_elements {s : S} {a : K} : a ∈ elements s ↔ a ∈ s :=
  (elements_perm s).mem_iff.trans LawfulFiniteSet.mem_toList
/-- The selector is invariant under permutations. This also applies
to the exclusion set in every successive call of `fresh_list`. -/
theorem set_fresh_elements [Infinite K] (s : S) :
    set_fresh s = Infinite.fresh (elements s) :=
  (Infinite.perm (elements_perm s)).symm

theorem fresh_list_succ_elements [Infinite K] (n : Nat) (s : S) :
    fresh_list (n+1) s =
      let a := Infinite.fresh (elements s)
      a :: fresh_list n ({a} ∪ s) := by
  rw [fresh_list,set_fresh_elements]

end Sets

section Maps
variable {K M A} [LawfulFiniteMap M K] [FoldCode K]

@[rocq_alias stdpp.fin_maps.map_to_list]
def map_to_list (m : M A) : List (K × A) :=
  (Trie.build (code ∘ Prod.fst) (FiniteMap.toList m)).entries

private theorem map_codes (m : M A) :
    ((FiniteMap.toList m).map (code ∘ Prod.fst)).Nodup := by
  rw [← List.map_map]
  have hn : (FiniteMap.toList m |>.map Prod.fst).Nodup := LawfulFiniteMap.toList_noDupKeys
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp hn).imp fun h e => h (code_inj e)

theorem map_to_list_perm (m : M A) : (map_to_list m).Perm (FiniteMap.toList m) :=
  Trie.entries_perm _ _ (map_codes m)

theorem map_to_list_eq_of_get (m : M A) (t : Trie (K × A))
    (h : ∀ p k x, t.get p = some (k,x) ↔ m !! k = some x ∧ code k = p) :
    map_to_list m = t.entries := by
  apply Trie.entries_eq_of_get _ _ (map_codes m)
  rintro p ⟨k,x⟩
  exact (h p k x).trans (and_congr LawfulFiniteMap.toList_get.symm Iff.rfl)

@[rocq_alias stdpp.fin_maps.map_to_list_insert]
theorem map_to_list_insert {m : M A} {k : K} {x : A} (h : m !! k = none) :
    (map_to_list (<[k := x]>m)).Perm ((k,x) :: map_to_list m) :=
  (map_to_list_perm _).trans <| (LawfulFiniteMap.toList_insert h).trans <|
    (map_to_list_perm m).symm.cons _

theorem map_to_list_mem {m : M A} {k : K} {x : A} :
    (k,x) ∈ map_to_list m ↔ m !! k = some x :=
  (map_to_list_perm m).mem_iff.trans LawfulFiniteMap.toList_get
end Maps

end DimSum.Stdpp
