/-
Adapted from std++ at 4bfcd9aa (fin_maps.v, fin_sets.v and list_numbers.v).
Copyright: std++ developers and contributors. See third_party/stdpp/LICENSE.
-/
module

public import DimSum.Stdpp.FoldOrder

/-! Partial images, maps indexed by sets, and integer ranges. -/

@[expose] public section

namespace DimSum

open Iris.Std Iris.Std.LawfulFiniteMap Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteSet

section Images

variable {A : Type _} {B : Type _} {S : Type _} {T : Type _} {M : Type _ → Type _}
  [LawfulFiniteSet S A] [LawfulSet T B] [LawfulFiniteMap M A]

@[rocq_alias stdpp.fin_sets.set_omap]
def set_omap (f : A → Option B) (X : S) : T :=
  LawfulSet.ofList ((FiniteSet.toList X).filterMap f)

@[rocq_alias stdpp.fin_sets.elem_of_set_omap]
theorem elem_of_set_omap (f : A → Option B) (X : S) (y : B) :
    y ∈ (set_omap f X : T) ↔ ∃ x, x ∈ X ∧ f x = some y := by
  simp only [set_omap,← LawfulSet.mem_ofList,List.mem_filterMap,FiniteSet.mem_toList]

@[rocq_alias stdpp.fin_maps.lookup_set_to_map_Some]
theorem lookup_set_to_map_Some (f : A → B) (Y : S) (i : A) (x : B) :
    (FiniteMap.ofSetWith f Y : M B) !! i = some x ↔ i ∈ Y ∧ f i = x := by
  classical
  rw [FiniteMap.ofSetWith,← mem_ofList noDupKeys_map_pair]
  simp only [List.mem_map,FiniteSet.mem_toList,Prod.mk.injEq]
  constructor
  · rintro ⟨j,hj,rfl,rfl⟩
    exact ⟨hj,rfl⟩
  rintro ⟨hi,rfl⟩
  exact ⟨i,hi,rfl,rfl⟩

end Images

@[rocq_alias stdpp.list_numbers.lookup_seqZ]
theorem lookup_seqZ (m n : Int) (i : Nat) (m' : Int) :
    (seqZ m n)[i]? = some m' ↔ m' = m + i ∧ (i : Int) < n := by
  rw [seqZ,List.getElem?_map]
  by_cases h : i < n.toNat
  · rw [List.getElem?_eq_getElem (by simpa using h),List.getElem_range,Option.map_some,Option.some.injEq]
    rw [Int.add_comm,eq_comm]
    exact ⟨fun he => ⟨he,by omega⟩,And.left⟩
  rw [List.getElem?_eq_none (by simp; omega),Option.map_none]
  exact iff_of_false (by simp) (by omega)

@[rocq_alias stdpp.list_numbers.NoDup_seqZ]
theorem NoDup_seqZ (m n : Int) : (seqZ m n).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj he
  have h := ((lookup_seqZ _ _ _ _).mp (List.getElem?_eq_getElem hi)).1
  have h' := ((lookup_seqZ _ _ _ _).mp (List.getElem?_eq_getElem hj)).1
  omega

@[rocq_alias stdpp.list_numbers.elem_of_seqZ]
theorem elem_of_seqZ (m n k : Int) : k ∈ seqZ m n ↔ m ≤ k ∧ k < m + n := by
  simp only [List.mem_iff_getElem?,lookup_seqZ]
  constructor
  · rintro ⟨i,he,hi⟩
    omega
  intro h
  exact ⟨(k-m).toNat,by omega,by omega⟩

section Uncurry

variable {I J A : Type _} {M N P : Type _ → Type _}
  [LawfulFiniteMap M I] [LawfulFiniteMap N J] [LawfulFiniteMap P (I × J)]

def uncurryRow (i : I) (l : List (J × A)) (acc : P A) : P A :=
  l.foldr (fun (j,x) m => <[(i,j) := x]>m) acc

def uncurryEntries (l : List (I × N A)) : P A :=
  l.foldr (fun (i,b) acc => uncurryRow i (FiniteMap.toList b) acc) ∅

@[rocq_alias stdpp.fin_maps.map_uncurry]
def map_uncurry (m : M (N A)) : P A := uncurryEntries (FiniteMap.toList m)

@[rocq_alias stdpp.fin_maps.lookup_map_uncurry]
theorem lookup_map_uncurry (m : M (N A)) (i : I) (j : J) :
    (map_uncurry m : P A) !! (i,j) = (m !! i).bind (fun b => b !! j) := by
  classical
  refine map_list_ind (M := M) (A := N A) (fun m l =>
    (uncurryEntries l : P A) !! (i,j) = (m !! i).bind (fun b => b !! j)) ?_ ?_ m
  · change (∅ : P A) !! (i,j) = ((∅ : M (N A)) !! i).bind _
    rw [get?_empty,get?_empty]
    rfl
  intro i' row m l hi ih
  refine map_list_ind (M := N) (A := A) (fun row r =>
    (uncurryRow i' r (uncurryEntries l) : P A) !! (i,j) =
      (<[i' := row]>m !! i).bind (fun b => b !! j)) ?_ ?_ row
  · change (uncurryEntries l : P A) !! (i,j) = _
    rw [ih]
    by_cases he : i' = i
    · subst i'
      rw [hi,get?_insert_eq rfl,Option.bind_some,get?_empty]
      rfl
    rw [get?_insert_ne he]
  intro j' x b r _ ih'
  change <[(i',j') := x]>(uncurryRow i' r (uncurryEntries l) : P A) !! (i,j) = _
  by_cases he : i' = i
  · subst i'
    rw [get?_insert_eq rfl,Option.bind_some] at ih' ⊢
    by_cases hj : j' = j
    · subst j'
      rw [get?_insert_eq rfl,get?_insert_eq rfl]
    rw [get?_insert_ne (by simp [hj]),ih',get?_insert_ne hj]
  rw [get?_insert_ne (by simp [he]),ih',get?_insert_ne he,get?_insert_ne he]

end Uncurry

@[rocq_alias stdpp.fin_maps.lookup_alter_is_Some]
theorem lookup_alter_is_Some {K : Type _} {M : Type _ → Type _} [LawfulPartialMap M K] {A : Type _}
    (f : A → A) (m : M A) (i j : K) :
    (alter f i m !! j).isSome ↔ (m !! j).isSome := by
  by_cases he : i = j
  · subst j
    rw [lookup_alter_eq,Option.isSome_map]
  rw [lookup_alter_ne _ _ he]

section MapFold

variable {K A B : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K]
  [Stdpp.FoldCode K]

@[rocq_alias stdpp.fin_maps.map_fold]
def map_fold (f : K → A → B → B) (b : B) (m : M A) : B :=
  (Stdpp.map_to_list m).foldr (fun x => f x.1 x.2) b

theorem map_fold_eq_of_get (f : K → A → B → B) (b : B) (m : M A)
    (t : Stdpp.Trie (K × A)) (h : ∀ p k x,
      t.get p = some (k,x) ↔ m !! k = some x ∧ Stdpp.FoldCode.code k = p) :
    map_fold f b m = t.fold (fun x => f x.1 x.2) b := by
  rw [map_fold,Stdpp.map_to_list_eq_of_get m t h,Stdpp.Trie.fold_eq]

@[rocq_alias stdpp.fin_maps.map_fold_empty]
theorem map_fold_empty (f : K → A → B → B) (b : B) : map_fold f b (∅ : M A) = b := by
  rw [map_fold,Stdpp.map_to_list,show FiniteMap.toList (∅ : M A) = [] from toList_empty]
  rfl

@[rocq_alias stdpp.fin_maps.map_fold_weak_ind]
theorem map_fold_weak_ind (P : B → M A → Prop) (f : K → A → B → B) (b : B)
    (he : P b ∅) (hi : ∀ i x m r, m !! i = none → P r m → P (f i x r) (<[i := x]>m))
    (m : M A) : P (map_fold f b m) m := by
  exact map_list_ind_of_perm (M := M) (A := A) (fun m xs => P (xs.foldr (fun (x : K × A) => f x.1 x.2) b) m) he
    (fun i x m _ hn ih => hi i x m _ hn ih) m (Stdpp.map_to_list_perm m)

@[rocq_alias stdpp.fin_maps.map_fold_insert_L]
theorem map_fold_insert_L (f : K → A → B → B) (b : B) (i : K) (x : A) (m : M A)
    (hc : ∀ j₁ j₂ z₁ z₂ y, j₁ ≠ j₂ → <[i := x]>m !! j₁ = some z₁ → <[i := x]>m !! j₂ = some z₂ →
      f j₁ z₁ (f j₂ z₂ y) = f j₂ z₂ (f j₁ z₁ y))
    (hn : m !! i = none) : map_fold f b (<[i := x]>m) = f i x (map_fold f b m) := by
  unfold map_fold
  rw [(Stdpp.map_to_list_insert (x := x) hn).foldr_eq' (f := fun a => f a.1 a.2) _ b]
  · rfl
  rintro ⟨j₂,z₂⟩ h₂ ⟨j₁,z₁⟩ h₁ y
  have e₁ := Stdpp.map_to_list_mem.mp h₁
  have e₂ := Stdpp.map_to_list_mem.mp h₂
  by_cases he : j₁ = j₂
  · subst j₂
    cases Option.some.inj (e₁.symm.trans e₂)
    rfl
  exact hc _ _ _ _ _ he e₁ e₂

end MapFold

end DimSum
