module

public import DimSum.ITreeMod

@[expose] public section

namespace DimSumTest.ITreeMod
open DimSum DimSum.ITree
open DimSum.itree_test (test_itree)

/-- Additional client for the goal aborted at itree_mod.v 1006. -/
theorem test_itree_self : trefines (itree_mod test_itree 0) (itree_mod test_itree 0) := by
  apply tsim_implies_trefines
  intro n
  change (↓ᵢtest_itree,0) ⪯{itree_trans Nat Nat,itree_trans Nat Nat,n,false} (↓ᵢtest_itree,0)
  unfold test_itree
  tstep_i; clear_itree
  tstep_i; clear_itree
  tstep_i; clear_itree
  tstep_i; clear_itree
  tstep_i; clear_itree
  tstep_s; clear_itree
  tstep_s; clear_itree
  tstep_s; clear_itree
  tstep_s; clear_itree
  tstep_s; clear_itree
  refine ⟨rfl,?_⟩
  clear_itree
  tstep_s; clear_itree
  tstep_i

abbrev E := moduleE Nat Nat

example (t : SmallITree.itree E void) (k : Nat → itree E void) (s x : Nat)
    (h : t ≈ ↓ᵢ(Vis (inl1 (EDemonic Nat)) k)) :
    itree_step Nat Nat (t,s) none (fun σ => σ = (↓ᵢ(k x),s)) :=
  @IDemonicS Nat Nat Nat x t k s h

-- Call the relation with the argument order used in both Rocq morphisms.
example (P : SmallITree.itree E Nat × Bool → Prop) (x : SmallITree.itree E Nat × Bool)
    (h : @itree_mod_rel E Nat Bool inferInstance P x) : P x :=
  h _ (Std.Refl.refl _)

-- A stuck later hypothesis can have the same user name.
example (t : itree E Nat) (x y : SmallITree.itree E Nat)
    (h : x ⊒ ↓ᵢ(ITree.bind (Ret ()) (fun _ => t))) (h : y ⊒ ↓ᵢt) : x ⊒ ↓ᵢt ∧ y ⊒ ↓ᵢt := by
  itree_step
  exact ⟨by assumption,h⟩

-- Clear the intermediate tree and make the composed proof available to search.
example (t : itree E Nat) (x y : SmallITree.itree E Nat)
    (h : x ⊒ y) (k : y ⊒ ↓ᵢt) : x ⊒ ↓ᵢt := by
  clear_itree
  have _ : ITreeModEq x t := inferInstance
  exact k

-- Replacing a proof modifies only the first goal.
example (t : itree E Nat) (x : SmallITree.itree E Nat)
    (h : x ⊒ ↓ᵢ(ITree.bind (Ret ()) (fun _ => t))) :
    x ⊒ ↓ᵢt ∧ x ⊒ ↓ᵢ(ITree.bind (Ret ()) (fun _ => t)) := by
  constructor
  clear_itree
  have _ : ITreeModEq x (ITree.bind (Ret ()) (fun _ => t)) := inferInstance
  itree_step
  have _ : ITreeModEq x t := inferInstance
  exact h
  exact h

example (t : itree E Nat) (x : SmallITree.itree E Nat)
    (h : x ⊒ ↓ᵢ(ITree.bind (Ret ()) (fun _ => t))) : x ⊒ ↓ᵢt := by
  clear_itree
  itree_step_hyp h
  fail_if_success have : ITreeModEq x (ITree.bind (Ret ()) (fun _ => t)) := inferInstance
  exact h

-- A dependent proof blocks the first candidate.
example (t : itree E Nat) (x y : SmallITree.itree E Nat)
    (h : x ⊒ ↓ᵢ(ITree.bind (Ret ()) (fun _ => t))) (h' : y ⊒ ↓ᵢ(ITree.bind (Ret ()) (fun _ => t)))
    (Q : (y ⊒ ↓ᵢ(ITree.bind (Ret ()) (fun _ => t))) → Prop)
    (hq : Q h') : x ⊒ ↓ᵢt ∧ Q h' := by
  fail_if_success itree_step_hyp h'
  itree_step
  exact ⟨h,hq⟩

theorem step_ret (t : itree E Nat) (x : SmallITree.itree E Nat)
    (h : x ⊒ ↓ᵢ(ITree.bind (Ret ()) (fun _ => t))) : x ⊒ ↓ᵢt := by
  itree_step
  exact h

example (f : Nat → itree (callE Nat Nat +' E) Nat) :
    ITreeTStep true (interp (recursive' f) (get_state (S := Nat))) (get_state (S := Nat)) := inferInstance

theorem step_pair (t : itree E Nat) (x y : SmallITree.itree E Nat)
    (h : x ⊒ ↓ᵢ(ITree.bind (Ret ()) (fun _ => ITree.bind (Ret true) (fun _ => t))))
    (h' : y ⊒ ↓ᵢt) : x ⊒ ↓ᵢt ∧ y ⊒ ↓ᵢt := by
  repeat itree_step
  exact ⟨h,h'⟩

example (P : Prop) (k : PUnit → itree E void) :
    ITreeTStepI (ITree.bind (assert P) k) 0
      (fun G => P → G true none (fun G' => G' (k .unit) 0)) := inferInstance

example (o : Option Nat) (k : Nat → itree E void) :
    ITreeTStepS (ITree.bind (assume_option o) k) 0 none
      (fun G => ∀ x, o = some x → G (k x) 0) := inferInstance

section
variable (k : PUnit → itree E void) (e : Nat)
local notation "prog" => ITree.bind (visible e) k
abbrev emit (_ : Unit) : itree E void := prog
local notation "start" => ITree.bind (Ret ()) (emit k e)

example : ITreeTStepS start 0 none (fun G => G (emit k e ()) 0) := inferInstance
example : ITreeTStepS start 0 (some e) (fun G => G (k .unit) 0) := inferInstance
example : ITreeTStepI start 0 (fun G => G false none (fun Q => Q (emit k e ()) 0)) := inferInstance
example : ITreeTStepI start 0 (fun G => G true (some e) (fun Q => Q (k .unit) 0)) := inferInstance

-- Supply either output, or ask for the preferred step with neither one.
example : ITreeTStepS start 0 none (fun G => G (emit k e ()) 0) := by
  have byEvent := (inferInstance : ITreeTStepS start 0 none _)
  fail_if_success have : ITreeTStepS start 0 (some e) (fun G => G (emit k e ()) 0) := inferInstance
  exact byEvent

example : ITreeTStepS start 0 none (fun G => G (emit k e ()) 0) := by
  have byPost := (inferInstance : ITreeTStepS start 0 _ (fun G => G (emit k e ()) 0))
  exact byPost

example : ITreeTStepS start 0 (some e) (fun G => G (k .unit) 0) := by
  have automatic := (inferInstance : ITreeTStepS start 0 _ _)
  exact automatic

example : ITreeTStepI start 0 (fun G => G true (some e) (fun Q => Q (k .unit) 0)) := by
  have automatic := (inferInstance : ITreeTStepI start 0 _)
  exact automatic

example (x : SmallITree.itree E Nat) (t t' : itree E Nat)
    (h : x ⊒ ↓ᵢt) (h' : x ⊒ ↓ᵢt') : ITreeModEq x t ∧ ITreeModEq x t' := by
  letI : ITreeModEq x t := ⟨h⟩
  letI : ITreeModEq x t' := ⟨h'⟩
  exact ⟨inferInstance,inferInstance⟩

variable (l : Nat → itree E Nat) (r : Nat → itree E Nat) (a : Nat)
example : ITreeTStep true (ITree.bind (ITree.bind (Ret a) l) r) (ITree.bind (l a) r) := inferInstance
example : ITreeTStep true (ITree.bind (ITree.bind (Ret a) l) r)
    (ITree.bind (Ret a) (fun v => ITree.bind (l v) r)) := inferInstance
example : ITreeTStepEq true (ITree.bind (ITree.bind (Ret a) l) r) (ITree.bind (l a) r) := inferInstance
example : ITreeTStepEq true (ITree.bind (ITree.bind (Ret a) l) r)
    (ITree.bind (Ret a) (fun v => ITree.bind (l v) r)) := inferInstance
end

#print axioms step_pair
#print axioms interp_translate
#print axioms itree_step_mono
#print axioms steps_impl_itree_equiv_mono
#print axioms steps_spec_itree_equiv_mono
#print axioms itree_mod_rel_elim
#print axioms itree_tstep_s
#print axioms itree_tstep_i
#print axioms itree_tstep_interp_rec_call
#print axioms itree_tstep_interp_rec_inr
#print axioms itree_step_Exist_i
#print axioms itree_step_Assume_i
#print axioms itree_step_AssumeOpt_s
#print axioms test_itree_self
#print axioms step_ret

end DimSumTest.ITreeMod
