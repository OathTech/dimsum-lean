module

import DimSum.Base
import Iris.ProofMode

open DimSum

-- Check that a rejected callback actually works when chosen explicitly.
local macro "manual_split " tac:tactic : tactic =>
  `(tactic| ((fail_if_success split_step ($tac:tactic)); $tac:tactic))
local macro "manual_isplit " tac:tactic : tactic =>
  `(tactic| ((fail_if_success iSplit_step ($tac:tactic)); $tac:tactic))

section
variable (P Q : Prop) (h : P → Q) (p : P)
include h p in
example : Q ∧ (True → Q) := by split_tac (apply h)

example (n : Nat) (f : Nat → Prop) (H : f n) : ∃ m, f m ∧ m = n := by
  split_tac fail

example (f : Nat → Prop) (H : f 4) : ∃ m, f m ∧ True := by
  split_tac (exact H)

include h p in
example (R : Prop) : Q ∨ R := by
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
end

inductive Emits : Nat → Nat → Prop where
  | next (n : Nat) : Emits n (n+1)

example (i j k : Nat) (h : Emits i j) (h' : Emits j k) : k = i+2 := by
  inv_all Emits
  rfl

example (i j k : Nat) (h : Emits i j) (h' : Emits j k) : Emits (i+1) k := by
  inv_all (Emits i)
  exact h'

example (P Q : Prop) (h : Q) : P ∨ Q := by
  fail_if_success econs 3
  econs 2
  exact h

example (P Q : Nat → Prop) (p q : Nat × Nat)
    (h : match p with | (i,j) => P i ∧ Q j) : P p.1 ∧ q = q := by
  destruct!
  fail_if_success guard_hyp p : Nat × Nat
  guard_hyp q : Nat × Nat
  exact ⟨by assumption,rfl⟩

example (P Q R : Prop) (h : ¬P) (hr : R) : (P ∧ Q) ∨ R := by split!
example (x y z : Int) (f : Bool → Prop) (h : f (decide (y < z)))
    (ht : f true) (hf : f false) : f (decide (x < z)) ∧ f (decide (y < z)) := by
  constructor
  fail_if_success case_bool_decide (x = _)
  case_bool_decide (x < _) as hx
  · guard_hyp hx : x < z
    guard_hyp h : f (decide (y < z))
    exact ht
  · guard_hyp hx : ¬x < z
    guard_hyp h : f (decide (y < z))
    exact hf
  exact h

example (x y z : Int) (f : Bool → Prop) (h : f (decide (y < z)))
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

abbrev NMap := GMap Nat

example (m : NMap Nat) (P : NMap Nat → Prop)
    (h : P (<[0 := 4]> (<[1 := 2]> (<[2 := 8]> m)))) :
    P (<[2 := 8]> (<[1 := 2]> (<[0 := 4]> m))) := by
  sort_map_insert
  exact h

example (m : NMap Nat) (P : NMap Nat → Prop)
    (h : P (<[0 := 4]> (<[1 := 2]> (<[1 := 3]> m)))) :
    P (<[1 := 2]> (<[0 := 4]> (<[1 := 3]> m))) := by
  sort_map_insert
  exact h

example (m : NMap Nat) (i : Nat) (_hi : i = 2) (P : NMap Nat → Prop)
    (h : P (<[i := 4]> (<[1 := 2]> m))) : P (<[i := 4]> (<[1 := 2]> m)) := by
  sort_map_insert
  exact h

example (R : (Nat → GMap Nat Nat) → Prop)
    (m : GMap Nat Nat) (h : R (fun x => <[2:=x]>(<[0:=4]>m))) :
    R (fun x => <[2:=x]>(<[0:=4]>m)) := by
  sort_map_insert
  exact h

open Iris.Std Iris.Std.PartialMap
local notation "domₙ " m => (FiniteMap.dom_set m : GSet Nat)

example (m : GMap Nat Bool) (i : Nat) (v : Bool) (h : m !! i = some v) :
    decide (i ∈ domₙ m) = true := by simpl_map_decide
example (m : GMap Nat Bool) (i : Nat) (h : m !! i = none) :
    decide (i ∈ domₙ m) = false := by simpl_map_decide
example (m : GMap Nat Bool) (s : GSet Nat) (i : Nat) (v : Bool)
    (hd : s ## domₙ m) (h : m !! i = some v) :
    decide (i ∈ s) = false := by simpl_map_decide

example (s t : GSet Nat) (i : Nat) (_h : i ∉ s) (_hd : s ## t) :
    decide (i ∈ t) = false ∨ i ∈ t := by
  simpl_map_decide
  guard_target =ₛ (decide (i ∈ t) = false ∨ i ∈ t)
  case_bool_decide
  · exact .inr (by assumption)
  · exact .inl (by trivial)

example (s t : GSet Nat) (i : Nat) (h : i ∈ s) (hh : i ∈ s → i ∈ t) :
    decide (i ∈ t) = true := by
  fail_if_success solve | simpl_map_decide
  exact decide_eq_true (hh h)

example (s t u : GSet Nat) (hd : s ## t) (hu : u ⊆ t) : u ## s := by
  fast_set_solver

example (l : List Nat) (i j : Nat) (h : i ≠ j) : i ∈ l ++ [j] ↔ i ∈ l := by
  fast_set_solver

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
