/-
DimSum, dimsum/core (upstream dimsum/base.v at be5a4cc).
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Stdpp

/-! Shared constructions and lemmas. Source ranges follow the pinned Rocq file. -/

@[expose] public section

namespace DimSum

open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap

/-! ## Markers used by the splitting tactic (111–121) -/

@[rocq_alias dimsum.core.base.SplitAssumeInj]
class SplitAssumeInj {A B : Type _} (R : A → A → Prop) (S : B → B → Prop) (f : A → B) : Prop where
  split_assume_inj : True

@[rocq_alias dimsum.core.base.split_assume_inj_inj]
instance split_assume_inj_inj (A B : Type _) (R : A → A → Prop) (S : B → B → Prop)
    (f : A → B) [Inj R S f] : SplitAssumeInj R S f := ⟨trivial⟩

@[rocq_alias dimsum.core.base.SplitAssumeInj2]
class SplitAssumeInj2 {A B C : Type _} (R₁ : A → A → Prop) (R₂ : B → B → Prop)
    (S : C → C → Prop) (f : A → B → C) : Prop where
  split_assume_inj2 : True

@[rocq_alias dimsum.core.base.split_assume_inj2_inj2]
instance split_assume_inj2_inj2 (A B C : Type _) (R₁ : A → A → Prop) (R₂ : B → B → Prop)
    (S : C → C → Prop) (f : A → B → C) [Inj2 R₁ R₂ S f] :
    SplitAssumeInj2 R₁ R₂ S f := ⟨trivial⟩

@[rocq_alias dimsum.core.base.SplitAssumeInj3]
class SplitAssumeInj3 {A B C D : Type _} (R₁ : A → A → Prop) (R₂ : B → B → Prop)
    (R₃ : C → C → Prop) (S : D → D → Prop) (f : A → B → C → D) : Prop where
  split_assume_inj3 : True

/-- Rocq generalizes the undeclared `Inj3` itself. It is a parameter of the theorem. -/
@[rocq_alias dimsum.core.base.split_assume_inj3_inj3]
theorem split_assume_inj3_inj3 (A B C D : Type _) (R₁ : A → A → Prop) (R₂ : B → B → Prop)
    (R₃ : C → C → Prop) (S : D → D → Prop) (f : A → B → C → D)
    {Inj3 : (A → A → Prop) → (B → B → Prop) → (C → C → Prop) → (D → D → Prop) →
      (A → B → C → D) → Sort _} {_h : Inj3 R₁ R₂ R₃ S f} :
    SplitAssumeInj3 R₁ R₂ R₃ S f := ⟨trivial⟩

/-! ## SqSupsetEq (260–277) -/

@[rocq_alias dimsum.core.base.SqSupsetEq]
class SqSupsetEq (A : Type _) where
  sqsupseteq : A → A → Prop

attribute [rocq_alias dimsum.core.base.split_assume_inj] SplitAssumeInj.split_assume_inj
attribute [rocq_alias dimsum.core.base.split_assume_inj2] SplitAssumeInj2.split_assume_inj2
attribute [rocq_alias dimsum.core.base.split_assume_inj3] SplitAssumeInj3.split_assume_inj3
attribute [rocq_alias dimsum.core.base.sqsupseteq] SqSupsetEq.sqsupseteq

export SqSupsetEq (sqsupseteq)
scoped infix:50 " ⊒ " => sqsupseteq

/-! ## Weak union (280–309) -/

@[rocq_alias dimsum.core.base.map_union_weak]
def map_union_weak {K M A} [PartialMap M K] (m₁ m₂ : M A) :=
  bindAlter (fun i v => some ((m₁ !! i).getD v)) m₂

section WeakUnion
variable {K M A} [LawfulFiniteMap M K]

@[rocq_alias dimsum.core.base.map_union_weak_insert]
theorem map_union_weak_insert (m₁ m₂ : M A) (i : K) (x : A) :
    map_union_weak (<[i := x]> m₁) m₂ = alter (fun _ => x) i (map_union_weak m₁ m₂) := by
  apply equiv_iff_eq.mp
  intro j
  unfold map_union_weak
  rw [get?_bindAlter]
  by_cases h : i = j
  · subst j
    rw [get?_insert_eq rfl, lookup_alter_eq, get?_bindAlter]
    cases m₂ !! i <;> rfl
  · rw [get?_insert_ne h, lookup_alter_ne _ _ h, get?_bindAlter]

@[rocq_alias dimsum.core.base.map_union_weak_empty]
theorem map_union_weak_empty (m : M A) : map_union_weak ∅ m = m := by
  apply equiv_iff_eq.mp
  intro i
  rw [map_union_weak, get?_bindAlter, get?_empty]
  cases m !! i <;> rfl

@[rocq_alias dimsum.core.base.map_union_weak_dom_eq]
theorem map_union_weak_dom_eq (m₁ m₂ : M A) :
    dom (map_union_weak m₁ m₂) = dom m₂ := by
  funext i
  unfold dom map_union_weak
  rw [get?_bindAlter]
  cases m₂ !! i <;> rfl

end WeakUnion

/-! ## Fresh maps (312–352) -/

section FreshMap
variable {A B SA SB M} [LawfulFiniteSet SA A] [LawfulFiniteSet SB B]
  [Infinite B] [LawfulFiniteMap M A]

@[rocq_alias dimsum.core.base.fresh_map]
def fresh_map (S : SA) (X : SB) : M B :=
  ofList ((FiniteSet.toList S).zip (fresh_list (FiniteSet.toList S).length X))

private theorem fresh_keys (S : SA) (X : SB) :
    NoDupKeys ((FiniteSet.toList S).zip (fresh_list (FiniteSet.toList S).length X)) := by
  unfold NoDupKeys
  rw [List.map_fst_zip (by simp only [length_fresh_list, Nat.le_refl])]
  exact LawfulFiniteSet.toList_nodup

@[rocq_alias dimsum.core.base.fresh_map_lookup_Some]
theorem fresh_map_lookup_Some (S : SA) (X : SB) (i : A) (x : B) :
    (fresh_map S X : M B) !! i = some x → i ∈ S ∧ x ∉ X := by
  classical
  rw [fresh_map, ← mem_ofList (fresh_keys S X)]
  intro h
  have ⟨hi, hx⟩ := List.of_mem_zip h
  exact ⟨mem_toList.mp hi, fresh_list_is_fresh hx⟩

@[rocq_alias dimsum.core.base.fresh_map_lookup_None]
theorem fresh_map_lookup_None (S : SA) (X : SB) (i : A) :
    (fresh_map S X : M B) !! i = none ↔ i ∉ S := by
  classical
  let l := (FiniteSet.toList S).zip (fresh_list (FiniteSet.toList S).length X)
  have hkeys : l.map Prod.fst = FiniteSet.toList S :=
    List.map_fst_zip (by simp only [length_fresh_list, Nat.le_refl])
  constructor
  · intro h hi
    have hi' : i ∈ l.map Prod.fst := hkeys.symm ▸ mem_toList.mpr hi
    obtain ⟨⟨k, v⟩, hv, rfl⟩ := List.mem_map.mp hi'
    have he : (fresh_map S X : M B) !! k = some v := get?_ofList_some hv (fresh_keys S X)
    cases h.symm.trans he
  · intro h
    apply get?_ofList_none _ (fresh_keys S X)
    rintro ⟨x, hx⟩
    exact h (mem_toList.mp (List.of_mem_zip hx).1)

@[rocq_alias dimsum.core.base.fresh_map_lookup_is_Some]
theorem fresh_map_lookup_is_Some (S : SA) (X : SB) (i : A) :
    ((fresh_map S X : M B) !! i).isSome ↔ i ∈ S := by
  rw [← Option.ne_none_iff_isSome, Ne, fresh_map_lookup_None, Classical.not_not]

@[rocq_alias dimsum.core.base.fresh_map_bij]
theorem fresh_map_bij (S : SA) (X : SB) (i₁ i₂ : A) (j : B) :
    (fresh_map S X : M B) !! i₁ = some j →
    (fresh_map S X : M B) !! i₂ = some j → i₁ = i₂ := by
  classical
  unfold fresh_map
  rw [← mem_ofList (fresh_keys S X), ← mem_ofList (fresh_keys S X)]
  intro h₁ h₂
  let l := (FiniteSet.toList S).zip (fresh_list (FiniteSet.toList S).length X)
  have hn : NoDupKeys (l.map Prod.swap) := by
    change ((l.map Prod.swap).map Prod.fst).Nodup
    rw [List.map_map]
    change (l.map Prod.snd).Nodup
    rw [show l.map Prod.snd = fresh_list (FiniteSet.toList S).length X from
      List.map_snd_zip (by simp only [length_fresh_list, Nat.le_refl])]
    exact NoDup_fresh_list _ _
  exact noDupKeys_inj hn (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)

end FreshMap

@[rocq_alias dimsum.core.base.codom]
def codom {K M A S} [LawfulFiniteMap M K] [LawfulFiniteSet S A] (m : M A) : S :=
  LawfulSet.ofList ((FiniteMap.toList m).map Prod.snd)

/-! ## Filtering, images and currying (358–412) -/

@[rocq_alias dimsum.core.base.map_lookup_filter_true]
theorem map_lookup_filter_true {K M A} [LawfulFiniteMap M K] (P : K × A → Prop)
    [DecidablePred P] (m : M A) (i : K) :
    (∀ x, m !! i = some x → P (i, x)) →
      PartialMap.filter (fun k v => decide (P (k, v))) m !! i = m !! i := by
  intro h
  rw [get?_filter]
  cases hx : m !! i with
  | none => rfl
  | some x => simp [h x hx]

@[rocq_alias dimsum.core.base.map_img_insert_L]
theorem map_img_insert_L {K M A S} [LawfulFiniteMap M K] [LawfulSet S A]
    (m : M A) (i : K) (x : A) :
    (map_img (<[i := x]> m) : S) = {x} ∪ map_img (PartialMap.delete m i) := by
  classical
  apply LawfulSet.ext
  intro y
  simp only [elem_of_map_img, mem_union, mem_singleton, get?_insert_some_iff, get?_delete_some_iff]
  constructor
  · rintro ⟨j, ⟨_, rfl⟩ | h⟩
    · exact .inl rfl
    · exact .inr ⟨j, h⟩
  · rintro (rfl | ⟨j, h⟩)
    · exact ⟨i, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨j, .inr h⟩

section Curry
variable {I J A : Type _} {M N P : Type _ → Type _}
  [LawfulFiniteMap M I] [LawfulFiniteMap N J] [LawfulFiniteMap P (I × J)]

@[rocq_alias dimsum.core.base.lookup_gmap_curry_Some]
theorem lookup_gmap_curry_Some (m : P A) (i : I) (x : N A) :
    (map_curry m : M (N A)) !! i = some x ↔ x ≠ ∅ ∧ ∀ j, x !! j = m !! (i,j) := by
  constructor
  · intro h
    refine ⟨map_curry_non_empty m i x h, fun j => ?_⟩
    rw [← lookup_map_curry (M := M) (N := N), h]; rfl
  · rintro ⟨hne, hj⟩
    cases h : (map_curry m : M (N A)) !! i with
    | some r =>
      congr 1
      apply equiv_iff_eq.mp
      intro j
      rw [hj, ← lookup_map_curry (M := M) (N := N), h]; rfl
    | none =>
      have hm := (lookup_map_curry_None m i).mp h
      exact (hne (eq_empty_iff.mpr fun j => (hj j).trans (hm j))).elim

@[rocq_alias dimsum.core.base.lookup_total_gmap_curry]
theorem lookup_total_gmap_curry (m : P A) (i : I) (j : J) :
    (((map_curry m : M (N A)) !! i).getD ∅) !! j = m !! (i,j) := by
  rw [← lookup_map_curry (M := M) (N := N)]
  cases (map_curry m : M (N A)) !! i with
  | none => exact get?_empty j
  | some => rfl

end Curry

@[rocq_alias dimsum.core.base.insert_union_r_Some]
theorem insert_union_r_Some {K M A} [LawfulFiniteMap M K] (m₁ m₂ : M A) (i : K) (x : A) :
    (m₁ !! i).isSome → m₁ ∪ m₂ = m₁ ∪ (<[i := x]> m₂) := by
  intro h
  apply equiv_iff_eq.mp
  intro j
  rw [get?_union, get?_union]
  by_cases he : i = j
  · subst j
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    rw [hv]; rfl
  · rw [get?_insert_ne he]

/-- The injection is only required on keys in the map. -/
@[rocq_alias dimsum.core.base.lookup_kmap_Some_strong]
theorem lookup_kmap_Some_strong {I J M N} [LawfulFiniteMap M I] [LawfulFiniteMap N J]
    (f : I → J) {A} (m : M A) (j : J) (x : A) :
    (∀ a b, (m !! a).isSome → (m !! b).isSome → f a = f b → a = b) →
    ((FiniteMap.kmap f m : N A) !! j = some x ↔ ∃ i, j = f i ∧ m !! i = some x) := by
  classical
  unfold FiniteMap.kmap
  refine map_list_ind (M := M) (A := A) (fun m l =>
    (∀ a b, (m !! a).isSome → (m !! b).isSome → f a = f b → a = b) →
    ((ofList (l.map fun p => (f p.1, p.2)) : N A) !! j = some x ↔
      ∃ i, j = f i ∧ m !! i = some x)) ?_ ?_ m
  · simp [ofList, get?_empty]
  intro k v m l hk ih hinj
  have incl (a : I) (ha : (m !! a).isSome) : ((<[k := v]> m) !! a).isSome := by
    rw [get?_insert]
    split <;> simp [ha]
  have ht := ih (fun a b ha hb => hinj a b (incl a ha) (incl b hb))
  rw [List.map_cons, ofList_cons, get?_insert_some_iff, ht]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨_, i, rfl, hi⟩)
    · exact ⟨k, rfl, get?_insert_eq rfl⟩
    · have hne : k ≠ i := by rintro rfl; simp [hk] at hi
      exact ⟨i, rfl, (get?_insert_ne hne).trans hi⟩
  · rintro ⟨i, rfl, hi⟩
    rcases get?_insert_some_iff.mp hi with ⟨rfl, rfl⟩ | ⟨hne, hm⟩
    · exact .inl ⟨rfl, rfl⟩
    · refine .inr ⟨fun he => hne (hinj k i ?_ (Option.isSome_of_eq_some hi) he), i, rfl, hm⟩
      exact Option.isSome_of_eq_some (get?_insert_eq rfl)

section Alter
variable {K M A} [LawfulFiniteMap M K]

@[rocq_alias dimsum.core.base.insert_alter]
theorem insert_alter (m : M A) (i : K) (x : A) (f : A → A) :
    (<[i := x]> (alter f i m)) = <[i := x]> m := by
  unfold alter
  cases m !! i with
  | none => rfl
  | some => exact insert_insert_same

@[rocq_alias dimsum.core.base.alter_eq_insert]
theorem alter_eq_insert (m : M A) (i : K) (f : A → A) (x : A) :
    m !! i = some x → alter f i m = <[i := f x]> m := by
  intro h
  rw [alter, h]

@[rocq_alias dimsum.core.base.alter_eq_insert_const]
theorem alter_eq_insert_const (m : M A) (i : K) (x : A) :
    (m !! i).isSome → alter (fun _ => x) i m = <[i := x]> m := by
  intro h
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
  exact alter_eq_insert m i _ y hy

end Alter

/-! ## Map difference (463–604) -/

section Difference
variable {K M A} [LawfulFiniteMap M K]

@[rocq_alias dimsum.core.base.map_disjoint_difference_l']
theorem map_disjoint_difference_l' (m₁ m₂ : M A) : (m₂ \ m₁) ##ₘ m₁ := by
  intro i
  rw [get?_difference]
  cases m₁ !! i <;> simp

@[rocq_alias dimsum.core.base.map_disjoint_difference_r']
theorem map_disjoint_difference_r' (m₁ m₂ : M A) : m₁ ##ₘ (m₂ \ m₁) :=
  disjoint_comm (map_disjoint_difference_l' m₁ m₂)

@[rocq_alias dimsum.core.base.map_difference_union_r]
theorem map_difference_union_r (m₁ m₂ : M A) : m₁ ∪ m₂ = m₁ ∪ (m₂ \ m₁) := by
  apply equiv_iff_eq.mp
  intro i
  rw [get?_union, get?_union, get?_difference]
  cases m₁ !! i <;> rfl

@[rocq_alias dimsum.core.base.map_difference_difference]
theorem map_difference_difference (m₁ m₂ m₃ : M A) : (m₁ \ m₂) \ m₃ = m₁ \ (m₂ ∪ m₃) := by
  apply equiv_iff_eq.mp
  intro i
  rw [get?_difference, get?_difference, get?_difference, get?_union]
  cases m₂ !! i <;> cases m₃ !! i <;> rfl

@[rocq_alias dimsum.core.base.map_difference_id]
theorem map_difference_id (m₁ m₂ : M A) : m₂ ⊆ m₁ → m₁ \ (m₁ \ m₂) = m₂ := by
  intro h
  apply equiv_iff_eq.mp
  intro i
  rw [get?_difference, get?_difference]
  cases hi : m₂ !! i with
  | none => cases m₁ !! i <;> rfl
  | some x => rw [h i x hi]; rfl

@[rocq_alias dimsum.core.base.map_difference_union_distr]
theorem map_difference_union_distr (m₁ m₂ m : M A) :
    (m₁ ∪ m₂) \ m = (m₁ \ m) ∪ (m₂ \ m) := by
  apply equiv_iff_eq.mp
  intro i
  rw [get?_difference, get?_union, get?_union, get?_difference, get?_difference]
  cases m !! i <;> rfl

@[rocq_alias dimsum.core.base.map_difference_disj_id]
theorem map_difference_disj_id (m₁ m₂ : M A) : m₁ ##ₘ m₂ → m₁ \ m₂ = m₁ := by
  intro h
  apply equiv_iff_eq.mp
  intro i
  rw [get?_difference]
  split
  · rename_i hi
    exact (Option.not_isSome_iff_eq_none.mp fun hm => h i ⟨hm, hi⟩).symm
  · rfl

@[rocq_alias dimsum.core.base.map_difference_fmap]
theorem map_difference_fmap {B} (m₁ m₂ : M A) (f : A → B) :
    PartialMap.map f (m₁ \ m₂) = PartialMap.map f m₁ \ PartialMap.map f m₂ :=
  map_difference_map.symm

@[rocq_alias dimsum.core.base.map_difference_difference_add]
theorem map_difference_difference_add (m₁ m₂ : M A) :
    m₁ \ m₂ = m₁ \ (m₂ \ (m₂ \ m₁)) := by
  apply equiv_iff_eq.mp
  intro i
  simp only [get?_difference]
  cases m₁ !! i <;> cases m₂ !! i <;> rfl

@[rocq_alias dimsum.core.base.map_difference_difference_subseteq]
theorem map_difference_difference_subseteq (m₁ m₂ : M A) :
    map_agree m₁ m₂ → m₁ \ (m₁ \ m₂) ⊆ m₂ := by
  intro h i x hx
  rw [get?_difference, get?_difference] at hx
  cases he : m₂ !! i with
  | none => cases hi : m₁ !! i <;> simp [he, hi] at hx
  | some y =>
    have hx' : m₁ !! i = some x := by simpa [he] using hx
    rw [map_agree_spec.mp h i x y hx' he]

@[rocq_alias dimsum.core.base.map_subseteq_difference_r]
theorem map_subseteq_difference_r (m₁ m₂ m : M A) :
    m ⊆ m₁ → m ##ₘ m₂ → m ⊆ m₁ \ m₂ := by
  intro h hd i x hx
  rw [get?_difference, ite_eq_right (fun hi => hd i ⟨Option.isSome_of_eq_some hx, hi⟩)]
  exact h _ _ hx

variable {D : Type _} [LawfulFiniteSet D K]

@[rocq_alias dimsum.core.base.map_difference_empty_dom]
theorem map_difference_empty_dom (m₁ m₂ : M A) :
    (FiniteMap.dom_set m₁ : D) ⊆ (FiniteMap.dom_set m₂ : D) → m₁ \ m₂ = ∅ := by
  intro h
  apply eq_empty_iff.mpr
  intro i
  rw [get?_difference]
  cases hi : m₁ !! i with
  | none => simp
  | some x =>
    exact ite_eq_left (mem_dom_set.mp (h i (mem_dom_set.mpr (Option.isSome_of_eq_some hi))))

@[rocq_alias dimsum.core.base.map_difference_eq_dom]
theorem map_difference_eq_dom (m m₁ m₂ : M A) :
    (∀ i, i ∈ (FiniteMap.dom_set m₁ : D) ↔ i ∈ (FiniteMap.dom_set m₂ : D)) →
    m \ m₁ = m \ m₂ := by
  intro h
  apply equiv_iff_eq.mp
  intro i
  specialize h i
  rw [mem_dom_set, mem_dom_set] at h
  simp only [get?_difference, h]

@[rocq_alias dimsum.core.base.map_difference_eq_dom_L]
theorem map_difference_eq_dom_L (m m₁ m₂ : M A) :
    (FiniteMap.dom_set m₁ : D) = FiniteMap.dom_set m₂ → m \ m₁ = m \ m₂ := by
  intro h
  exact map_difference_eq_dom (D := D) m m₁ m₂ fun i => by rw [h]

@[rocq_alias dimsum.core.base.map_subseteq_exists_L]
theorem map_subseteq_exists_L (m : M A) (s : D) [∀ i : K, Decidable (i ∈ s)] :
    s ⊆ FiniteMap.dom_set m → ∃ m', m = m' ∪ (m \ m') ∧ FiniteMap.dom_set m' = s := by
  intro h
  refine ⟨PartialMap.filter (fun k _ => decide (k ∈ s)) m, ?_, ?_⟩
  · symm
    apply union_difference_cancel
    intro i x hx
    rw [get?_filter] at hx
    cases hi : m !! i <;> simp [hi] at hx
    exact congrArg some hx.2
  · apply LawfulSet.ext
    intro i
    rw [mem_dom_set, get?_filter]
    have hi := fun hmem => mem_dom_set.mp (h i hmem)
    cases he : m !! i with
    | none => simp [show i ∉ s from fun hs => by simpa [he] using hi hs]
    | some v => simp

end Difference

/-! ## Agreement (606–630) -/

section Agree
variable {K M A} [LawfulFiniteMap M K]

@[rocq_alias dimsum.core.base.map_union_comm_agree]
theorem map_union_comm_agree (m₁ m₂ : M A) :
    map_agree m₁ m₂ → m₁ ∪ m₂ = m₂ ∪ m₁ := by
  intro h
  apply equiv_iff_eq.mp
  intro i
  rw [get?_union, get?_union]
  specialize h i
  cases h₁ : m₁ !! i <;> cases h₂ : m₂ !! i <;> try rfl
  simp only [h₁, h₂] at h
  rw [h]

@[rocq_alias dimsum.core.base.map_union_subseteq_agree_r]
theorem map_union_subseteq_agree_r (m₁ m₂ : M A) :
    map_agree m₁ m₂ → m₂ ⊆ m₁ ∪ m₂ := by
  intro h
  rw [map_union_comm_agree m₁ m₂ h]
  intro i x hx
  rw [get?_union, hx]; rfl

@[rocq_alias dimsum.core.base.lookup_union_Some_agree]
theorem lookup_union_Some_agree (m₁ m₂ : M A) (i : K) (x : A) :
    map_agree m₁ m₂ → ((m₁ ∪ m₂) !! i = some x ↔ m₁ !! i = some x ∨ m₂ !! i = some x) := by
  intro h
  rw [get?_union]
  cases h₁ : m₁ !! i with
  | none => simp
  | some v =>
    have hv (hx : m₂ !! i = some x) := map_agree_spec.mp h i v x h₁ hx
    exact ⟨Or.inl, fun h => h.elim id fun hx => congrArg some (hv hx)⟩

end Agree

/-! ## Conversion between association lists and finite maps (632–714) -/

section ListToMap
variable {K M A} [LawfulFiniteMap M K]

@[rocq_alias dimsum.core.base.list_to_map_list_find]
theorem list_to_map_list_find [DecidableEq K] (l : List (K × A)) (i : K) (y : A) :
    (ofList l : M A) !! i = some y ↔
      ∃ j, list_find (fun e => e.1 = i) l = some (j, (i, y)) := by
  induction l generalizing i with
  | nil => simp [ofList, get?_empty, list_find]
  | cons e l ih =>
    obtain ⟨k,a⟩ := e
    rw [ofList_cons, get?_insert, list_find]
    by_cases hk : k = i
    · subst k
      simp
    · simp only [hk, ite_false, ih, Option.map_eq_some_iff]
      constructor
      · rintro ⟨j,h⟩
        exact ⟨j+1, (j, (i,y)), h, rfl⟩
      · rintro ⟨j, ⟨k,p⟩, h, he⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact ⟨k,h⟩

@[rocq_alias dimsum.core.base.list_to_map_lookup_Some]
theorem list_to_map_lookup_Some (l : List (K × A)) (i : K) (y : A) :
    (ofList l : M A) !! i = some y ↔
      ∃ j : Nat, l[j]? = some (i,y) ∧ ∀ (j' : Nat) y', (l.map Prod.fst)[j']? = some y' → j' < j → y' ≠ i := by
  classical
  rw [list_to_map_list_find]
  apply exists_congr
  intro j
  rw [list_find_Some]
  refine and_congr_right fun _ => ⟨fun ⟨_,h⟩ j' y' hy hj => ?_, fun h => ⟨rfl, ?_⟩⟩
  · rw [List.getElem?_map] at hy
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hy
    exact h j' p hp hj
  · intro j' p hp hj
    apply h j' p.1 _ hj
    rw [List.getElem?_map, hp]; rfl

@[rocq_alias dimsum.core.base.list_to_map_lookup_Some_ag]
theorem list_to_map_lookup_Some_ag (l : List (K × A)) (i : K) (y : A) :
    (∀ k a a', (k, a) ∈ l → (k, a') ∈ l → a = a') →
    ((ofList l : M A) !! i = some y ↔ ∃ j : Nat, l[j]? = some (i,y)) := by
  classical
  rw [← List.mem_iff_getElem?]
  induction l generalizing i with
  | nil => simp [ofList, get?_empty]
  | cons e l ih =>
    obtain ⟨k,a⟩ := e
    intro hag
    rw [ofList_cons, get?_insert, List.mem_cons]
    have ht := ih i (fun k a a' ha ha' => hag k a a' (.tail _ ha) (.tail _ ha'))
    by_cases hk : k = i
    · subst k
      rw [ite_eq_left rfl]
      refine ⟨fun h => Or.inl (by rw [Option.some.inj h]), ?_⟩
      rintro (h | h)
      · exact congrArg some (Prod.mk.inj h).2.symm
      · exact congrArg some (hag _ _ _ (.head _) (.tail _ h))
    · rw [ite_eq_right hk, ht, or_iff_right (fun h => hk (Prod.mk.inj h).1.symm)]

@[rocq_alias dimsum.core.base.NoDup_fst_imp_list_ag]
theorem NoDup_fst_imp_list_ag (l : List (K × A)) :
    (l.map Prod.fst).Nodup → ∀ k a a', (k, a) ∈ l → (k, a') ∈ l → a = a' := by
  intro hn k a a' ha ha'
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha'
  have hlt : i < (l.map Prod.fst).length := by
    rw [List.length_map]
    exact (List.getElem?_eq_some_iff.mp hi).choose
  have hij : i = j := (List.Nodup.getElem?_inj hlt hn).mp (by
    rw [List.getElem?_map, List.getElem?_map, hi, hj]; rfl)
  subst j
  exact (Prod.mk.inj (Option.some.inj (hi.symm.trans hj))).2

@[rocq_alias dimsum.core.base.list_to_map_lookup_Some_NoDup]
theorem list_to_map_lookup_Some_NoDup (l : List (K × A)) (i : K) (y : A) :
    (l.map Prod.fst).Nodup → ((ofList l : M A) !! i = some y ↔ ∃ j : Nat, l[j]? = some (i,y)) :=
  fun h => list_to_map_lookup_Some_ag l i y (NoDup_fst_imp_list_ag l h)

@[rocq_alias dimsum.core.base.list_to_map_lookup_is_Some]
theorem list_to_map_lookup_is_Some (l : List (K × A)) (i : K) :
    (∃ x, (ofList l : M A) !! i = some x) ↔ ∃ x, (i,x) ∈ l := by
  classical
  refine ⟨fun ⟨x,h⟩ => ⟨x, mem_of_mem_ofList h⟩, ?_⟩
  rintro ⟨x,h⟩
  induction l with
  | nil => cases h
  | cons e l ih =>
    obtain ⟨k,a⟩ := e
    rw [ofList_cons, get?_insert]
    split
    · exact ⟨a, rfl⟩
    next hk =>
      exact ih ((List.mem_cons.mp h).resolve_left fun he => hk (Prod.mk.inj he).1.symm)

@[rocq_alias dimsum.core.base.map_to_list_union]
theorem map_to_list_union (m₁ m₂ : M A) :
    m₁ ##ₘ m₂ →
    (FiniteMap.toList (m₁ ∪ m₂)).Perm (FiniteMap.toList m₁ ++ FiniteMap.toList m₂) := by
  apply map_list_ind (fun m l => m ##ₘ m₂ →
      (FiniteMap.toList (m ∪ m₂)).Perm (l ++ FiniteMap.toList m₂)) _ _ m₁
  · intro _
    rw [union_empty_left, List.nil_append]
  · intro k x m l hk ih hd
    obtain ⟨hk',hd'⟩ := (disjoint_insert_left_iff hk).mp hd
    rw [← union_insert_left]
    exact (toList_insert (get?_union_none.mpr ⟨hk,hk'⟩)).trans ((ih hd').cons _)

end ListToMap

end DimSum
