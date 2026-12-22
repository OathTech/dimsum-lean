/-
DimSum, dimsum/ordinal.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Base
public import DimSum.Universes
import DimSum.Axioms

/-! Ordinals with branching indexed by arbitrary state types. -/

@[expose] public section

namespace DimSum

universe s

/-- At s = b + 1 the index is in TypeState and the tree in TypeOrdinal.
Operations without smaller witnesses are polymorphic in s itself. -/
@[rocq_alias dimsum.core.ordinal.ordinal]
inductive Ordinal : Type (s+1) where
  | oO
  | oS (n : Ordinal)
  | oChoice (T : Type s) (f : T → Ordinal)

attribute [rocq_alias dimsum.core.ordinal.oO] Ordinal.oO
attribute [rocq_alias dimsum.core.ordinal.oS] Ordinal.oS
attribute [rocq_alias dimsum.core.ordinal.oChoice] Ordinal.oChoice
export Ordinal (oO oS oChoice)

@[rocq_alias dimsum.core.ordinal.o_le]
inductive o_le : Ordinal.{s} → Ordinal.{s} → Prop where
  | O {n} : o_le oO n
  | S_S {n₁ n₂} : o_le n₁ n₂ → o_le (oS n₁) (oS n₂)
  | choice_l {T : Type s} {f : T → Ordinal} {n} :
      (∀ x, o_le (f x) n) → o_le (oChoice T f) n
  | choice_r {T : Type s} {f : T → Ordinal} {n} (x : T) :
      o_le n (f x) → o_le n (oChoice T f)

attribute [rocq_alias dimsum.core.ordinal.o_le_O] o_le.O
attribute [rocq_alias dimsum.core.ordinal.o_le_S_S] o_le.S_S
attribute [rocq_alias dimsum.core.ordinal.o_le_choice_l] o_le.choice_l
attribute [rocq_alias dimsum.core.ordinal.o_le_choice_r] o_le.choice_r

@[rocq_alias dimsum.core.ordinal.o_le_subseteq]
instance o_le_subseteq : HasSubset Ordinal := ⟨o_le⟩

instance : HasSSubset Ordinal := ⟨fun n m => n ⊆ m ∧ ¬ m ⊆ n⟩

@[rocq_alias dimsum.core.ordinal.o_le_equiv]
instance o_le_equiv : HasEquiv Ordinal := ⟨fun n m => n ⊆ m ∧ m ⊆ n⟩

theorem o_le.refl (n : Ordinal) : n ⊆ n := by
  induction n with
  | oO => exact .O
  | oS _ ih => exact .S_S ih
  | oChoice _ _ ih => exact .choice_l fun x => .choice_r x (ih x)

theorem o_le.trans {x y z : Ordinal} (h : x ⊆ y) (g : y ⊆ z) : x ⊆ z := by
  induction h generalizing z with
  | O => exact .O
  | S_S _ ih =>
    induction z with
    | oO => cases g
    | oS _ _ => cases g with | S_S h' => exact .S_S (ih h')
    | oChoice _ _ iz => cases g with | choice_r i h' => exact .choice_r i (iz i h')
  | choice_l _ ih => exact .choice_l fun i => ih i g
  | choice_r i _ ih =>
    induction z with
    | oO => cases g with | choice_l h' => exact ih (h' i)
    | oS _ _ => cases g with | choice_l h' => exact ih (h' i)
    | oChoice _ _ iz =>
      cases g with
      | choice_l h' => exact ih (h' i)
      | choice_r j h' => exact .choice_r j (iz j h')

instance : LE Ordinal := ⟨o_le⟩

@[rocq_alias dimsum.core.ordinal.o_le_preorder]
instance o_le_preorder : Std.IsPreorder Ordinal where
  le_refl := o_le.refl
  le_trans _ _ _ := o_le.trans

instance : Std.Refl (α := Ordinal) (· ⊆ ·) := ⟨o_le.refl⟩
instance : Trans (α := Ordinal) (· ⊆ ·) (· ⊆ ·) (· ⊆ ·) := ⟨o_le.trans⟩

@[rocq_alias dimsum.core.ordinal.o_equiv_equiv]
theorem o_equiv_equiv : Equivalence (α := Ordinal) (· ≈ ·) where
  refl n := ⟨o_le.refl n,o_le.refl n⟩
  symm h := ⟨h.2,h.1⟩
  trans h h' := ⟨o_le.trans h.1 h'.1,o_le.trans h'.2 h.2⟩

@[rocq_alias dimsum.core.ordinal.oChoice_mono]
theorem oChoice_mono (T : Type s) (f₁ f₂ : T → Ordinal.{s}) :
    (∀ x, f₁ x ⊆ f₂ x) → oChoice T f₁ ⊆ oChoice T f₂ :=
  fun h => .choice_l fun x => .choice_r x (h x)

@[rocq_alias dimsum.core.ordinal.o_le_choice_inv]
theorem o_le_choice_inv (n : Ordinal.{s}) (T : Type s) (f : T → Ordinal.{s}) :
    oS n ⊆ oChoice T f → ∃ x, oS n ⊆ f x := by
  intro h
  cases h with | choice_r i h => exact ⟨i,h⟩

@[rocq_alias dimsum.core.ordinal.oS_maybe]
def oS_maybe (b : Bool) (n : Ordinal) := if b then oS n else n

scoped notation:72 "oS? " b:max n:72 => oS_maybe b n

@[rocq_alias dimsum.core.ordinal.nat_to_ord]
def nat_to_ord : Nat → Ordinal
  | 0 => oO
  | n + 1 => oS (nat_to_ord n)

/-- The outer recursion takes a left choice first. A right choice
survives even when the left argument is zero. -/
@[rocq_alias dimsum.core.ordinal.o_min]
noncomputable def o_min : Ordinal.{s} → Ordinal.{s} → Ordinal.{s} :=
  Ordinal.rec (motive := fun _ => Ordinal → Ordinal)
    (Ordinal.rec (motive := fun _ => Ordinal) oO
      (fun _ _ => oO) (fun T _ ih => oChoice T ih))
    (fun _ left => Ordinal.rec (motive := fun _ => Ordinal) oO
      (fun m _ => oS (left m)) (fun T _ ih => oChoice T ih))
    (fun T _ left m => oChoice T (fun i => left i m))

@[rocq_alias dimsum.core.ordinal.o_min_choice_l_1]
theorem o_min_choice_l_1 (T : Type s) (f : T → Ordinal.{s}) (n : Ordinal) :
    oChoice T (fun x => o_min (f x) n) ⊆ o_min (oChoice T f) n := o_le.refl _

@[rocq_alias dimsum.core.ordinal.o_min_choice_l_2]
theorem o_min_choice_l_2 (T : Type s) (f : T → Ordinal.{s}) (n : Ordinal) :
    o_min (oChoice T f) n ⊆ oChoice T (fun x => o_min (f x) n) := o_le.refl _

@[rocq_alias dimsum.core.ordinal.o_min_choice_r_1]
theorem o_min_choice_r_1 (T : Type s) (f : T → Ordinal.{s}) (n : Ordinal) :
    oChoice T (fun x => o_min n (f x)) ⊆ o_min n (oChoice T f) := by
  induction n with
  | oO => exact o_le.refl _
  | oS => exact o_le.refl _
  | oChoice U g ih =>
    apply o_le.choice_l
    intro x
    apply o_le.choice_l
    intro y
    apply o_le.choice_r y
    exact o_le.trans (.choice_r x (o_le.refl _)) (ih y)

@[rocq_alias dimsum.core.ordinal.o_min_choice_r_2]
theorem o_min_choice_r_2 (T : Type s) (f : T → Ordinal.{s}) (n : Ordinal) :
    o_min n (oChoice T f) ⊆ oChoice T (fun x => o_min n (f x)) := by
  induction n with
  | oO => exact o_le.refl _
  | oS => exact o_le.refl _
  | oChoice U g ih =>
    apply o_le.choice_l
    intro y
    refine o_le.trans (ih y) (oChoice_mono _ _ _ ?_)
    intro x
    exact .choice_r y (o_le.refl _)

@[rocq_alias dimsum.core.ordinal.o_min_mono]
theorem o_min_mono (n m n' m' : Ordinal) :
    n ⊆ n' → m ⊆ m' → o_min n m ⊆ o_min n' m' := by
  intro hn
  induction hn generalizing m m' with
  | @O n =>
    intro hm
    induction hm generalizing n with
    | O => exact .O
    | S_S => exact .O
    | choice_l _ ih => exact .choice_l fun x => ih x
    | @choice_r T f _ x _ ih =>
      exact o_le.trans (.choice_r x ih) (o_min_choice_r_1 T f n)
  | S_S _ ih =>
    intro hm
    induction hm with
    | O => exact .O
    | S_S h => exact .S_S (ih _ _ h)
    | choice_l _ ih' => exact .choice_l ih'
    | choice_r x _ ih' => exact .choice_r x ih'
  | choice_l _ ih =>
    intro hm
    exact .choice_l fun x => ih x _ _ hm
  | choice_r x _ ih =>
    intro hm
    exact .choice_r x (ih _ _ hm)

@[rocq_alias dimsum.core.ordinal.o_mono_proper]
theorem o_mono_proper (n n' : Ordinal) (hn : n ⊆ n') (m m' : Ordinal) (hm : m ⊆ m') :
    o_min n m ⊆ o_min n' m' := o_min_mono n m n' m' hn hm

@[rocq_alias dimsum.core.ordinal.o_mono_flip_proper]
theorem o_mono_flip_proper (n n' : Ordinal) (hn : n' ⊆ n) (m m' : Ordinal) (hm : m' ⊆ m) :
    o_min n' m' ⊆ o_min n m := o_min_mono n' m' n m hn hm

@[rocq_alias dimsum.core.ordinal.o_mono_equiv_proper]
theorem o_mono_equiv_proper (n n' : Ordinal) (hn : n ≈ n') (m m' : Ordinal) (hm : m ≈ m') :
    o_min n m ≈ o_min n' m' :=
  And.intro (o_min_mono _ _ _ _ hn.1 hm.1) (o_min_mono _ _ _ _ hn.2 hm.2)

@[rocq_alias dimsum.core.ordinal.o_min_comm_1]
theorem o_min_comm_1 (n m : Ordinal) : o_min n m ⊆ o_min m n := by
  induction n generalizing m with
  | oO =>
    induction m with
    | oO | oS => exact .O
    | oChoice _ _ ih => exact oChoice_mono _ _ _ ih
  | oS n ih =>
    induction m with
    | oO => exact .O
    | oS m _ => exact .S_S (ih m)
    | oChoice _ _ ih' => exact oChoice_mono _ _ _ ih'
  | oChoice T f ih =>
    refine o_le.trans ?_ (o_min_choice_r_1 T f m)
    exact oChoice_mono _ _ _ fun x => ih x m

@[rocq_alias dimsum.core.ordinal.o_min_comm]
theorem o_min_comm (n m : Ordinal) : o_min n m ≈ o_min m n :=
  And.intro (o_min_comm_1 n m) (o_min_comm_1 m n)

@[rocq_alias dimsum.core.ordinal.o_min_assoc_1]
theorem o_min_assoc_1 (n m p : Ordinal) :
    o_min n (o_min m p) ⊆ o_min (o_min n m) p := by
  induction n generalizing m p with
  | oO =>
    induction m generalizing p with
    | oO =>
      induction p with
      | oO | oS => exact .O
      | oChoice _ _ ip => exact oChoice_mono _ _ _ ip
    | oS =>
      induction p with
      | oO | oS => exact .O
      | oChoice _ _ ip => exact oChoice_mono _ _ _ ip
    | oChoice _ _ im => exact oChoice_mono _ _ _ fun x => im x p
  | oS n ih =>
    induction m generalizing p with
    | oO =>
      induction p with
      | oO | oS => exact .O
      | oChoice _ _ ip => exact oChoice_mono _ _ _ ip
    | oS m _ =>
      induction p with
      | oO => exact .O
      | oS p _ => exact .S_S (ih m p)
      | oChoice _ _ ip => exact oChoice_mono _ _ _ ip
    | oChoice _ _ im => exact oChoice_mono _ _ _ fun x => im x p
  | oChoice T f ih =>
    refine o_le.trans (o_min_choice_l_2 _ _ _) ?_
    refine o_le.trans (oChoice_mono T _ (fun x => o_min (o_min (f x) m) p) (fun x => ih x m p)) ?_
    exact o_min_choice_l_1 T (fun x => o_min (f x) m) p

@[rocq_alias dimsum.core.ordinal.o_min_assoc_2]
theorem o_min_assoc_2 (n m p : Ordinal) :
    o_min (o_min n m) p ⊆ o_min n (o_min m p) := by
  calc
    _ ⊆ o_min (o_min m n) p := o_min_mono _ _ _ _ (o_min_comm_1 n m) (o_le.refl p)
    _ ⊆ o_min p (o_min m n) := o_min_comm_1 _ _
    _ ⊆ o_min (o_min p m) n := o_min_assoc_1 _ _ _
    _ ⊆ o_min (o_min m p) n := o_min_mono _ _ _ _ (o_min_comm_1 p m) (o_le.refl n)
    _ ⊆ _ := o_min_comm_1 _ _

@[rocq_alias dimsum.core.ordinal.o_min_assoc]
theorem o_min_assoc (n m p : Ordinal) : o_min n (o_min m p) ≈ o_min (o_min n m) p :=
  And.intro (o_min_assoc_1 n m p) (o_min_assoc_2 n m p)

@[rocq_alias dimsum.core.ordinal.o_min_le_l]
theorem o_min_le_l (n m : Ordinal) : o_min n m ⊆ n := by
  induction n generalizing m with
  | oO =>
    induction m with
    | oO | oS => exact .O
    | oChoice _ _ ih => exact .choice_l ih
  | oS n ih =>
    induction m with
    | oO => exact .O
    | oS m _ => exact .S_S (ih m)
    | oChoice _ _ im => exact .choice_l im
  | oChoice _ _ ih => exact .choice_l fun i => .choice_r i (ih i m)

@[rocq_alias dimsum.core.ordinal.o_min_le_r]
theorem o_min_le_r (n m : Ordinal) : o_min n m ⊆ m :=
  o_le.trans (o_min_comm_1 n m) (o_min_le_l m n)

@[rocq_alias dimsum.core.ordinal.o_min_l_2]
theorem o_min_l_2 (n m : Ordinal) : n ⊆ m → n ⊆ o_min n m := by
  intro h
  induction h with
  | O => exact .O
  | S_S _ ih => exact .S_S ih
  | choice_l _ ih => exact .choice_l fun i => .choice_r i (ih i)
  | @choice_r T f n i _ ih => exact o_le.trans (.choice_r i ih) (o_min_choice_r_1 T f n)

@[rocq_alias dimsum.core.ordinal.o_min_l]
theorem o_min_l (n m : Ordinal) : n ⊆ m → o_min n m ≈ n :=
  fun h => And.intro (o_min_le_l n m) (o_min_l_2 n m h)

@[rocq_alias dimsum.core.ordinal.o_min_r_2]
theorem o_min_r_2 (n m : Ordinal) : m ⊆ n → m ⊆ o_min n m :=
  fun h => o_le.trans (o_min_l_2 m n h) (o_min_comm m n).1

@[rocq_alias dimsum.core.ordinal.o_min_r]
theorem o_min_r (n m : Ordinal) : m ⊆ n → o_min n m ≈ m :=
  fun h => And.intro (o_min_le_r n m) (o_min_r_2 n m h)

@[rocq_alias dimsum.core.ordinal.o_min_id]
theorem o_min_id (n : Ordinal) : o_min n n ≈ n := o_min_l n n (o_le.refl n)

@[rocq_alias dimsum.core.ordinal.o_le_S]
theorem o_le_S (n : Ordinal) : n ⊆ oS n := by
  induction n with
  | oO => exact .O
  | oS _ ih => exact .S_S ih
  | oChoice _ _ ih =>
    exact .choice_l fun i => o_le.trans (ih i) (.S_S (.choice_r i (o_le.refl _)))

@[rocq_alias dimsum.core.ordinal.o_le_S_maybe]
theorem o_le_S_maybe (n : Ordinal) (b : Bool) : n ⊆ oS? b n := by
  cases b
  · exact o_le.refl n
  · exact o_le_S n

@[rocq_alias dimsum.core.ordinal.oS_maybe_orb]
theorem oS_maybe_orb (n : Ordinal) (b₁ b₂ : Bool) :
    oS? (b₁ || b₂) n ⊆ oS? b₁ (oS? b₂ n) := by
  cases b₁ <;> cases b₂
  · exact o_le.refl _
  · exact o_le.refl _
  · exact o_le.refl _
  · exact o_le_S _

@[rocq_alias dimsum.core.ordinal.oS_maybe_mono]
theorem oS_maybe_mono (n₁ n₂ : Ordinal) (b₁ b₂ : Bool) :
    (b₁ → b₂) → n₁ ⊆ n₂ → oS? b₁ n₁ ⊆ oS? b₂ n₂ := by
  intro hb hn
  cases b₁ <;> cases b₂
  · exact hn
  · exact o_le.trans (o_le_S _) (.S_S hn)
  · cases hb rfl
  · exact .S_S hn

@[rocq_alias dimsum.core.ordinal.o_lt_impl_le]
theorem o_lt_impl_le (n₁ n₂ : Ordinal) : oS n₁ ⊆ n₂ → n₁ ⊆ n₂ :=
  o_le.trans (o_le_S n₁)

@[rocq_alias dimsum.core.ordinal.o_not_le_S]
theorem o_not_le_S (n : Ordinal) : ¬ oS n ⊆ n := by
  induction n with
  | oO => intro h; cases h
  | oS _ ih => intro h; cases h with | S_S h' => exact ih h'
  | oChoice _ _ ih =>
    intro h
    cases h with
    | choice_r i h' => exact ih i (o_le.trans (.S_S (.choice_r i (o_le.refl _))) h')

@[rocq_alias dimsum.core.ordinal.o_lt_S]
theorem o_lt_S (n : Ordinal) : n ⊂ oS n := And.intro (o_le_S n) (o_not_le_S n)

@[rocq_alias dimsum.core.ordinal.o_lt_ind]
theorem o_lt_ind (P : Ordinal → Prop) :
    (∀ x : Ordinal, (∀ y, oS y ⊆ x → P y) → P x) → ∀ a, P a := by
  intro hp
  suffices h : ∀ a n : Ordinal, oS n ⊆ a → P n from fun a => hp a (h a)
  intro a
  induction a with
  | oO => intro n h; cases h
  | oS n ih =>
    intro n' h
    cases h with
    | S_S h' => exact hp n' fun y hy => ih y (o_le.trans hy h')
  | oChoice T f ih =>
    intro n h
    cases h with
    | choice_r x h' =>
      exact hp n fun y hy => ih x y (o_le.trans (o_le.trans hy (o_le_S n)) h')

end DimSum
