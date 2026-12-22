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
