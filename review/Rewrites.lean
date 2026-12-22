module

import DimSum.SpecMod
import DimSum.ITreeMod

open DimSum

section
variable (k : Unit → spec Nat Unit void) (e : Nat)
local notation "prog" => Spec.bind (TVis e) k

example : SpecTStepS (STau prog) () none (fun G => G prog ()) :=
  spec_step_s_spec_step_no_cont Nat Unit (STau prog) prog ()
example : SpecTStepS (STau prog) () (some e) (fun G => G (k ()) ()) := inferInstance
example : SpecTStepI (STau prog) () (fun G => G false none (fun Q => Q prog ())) :=
  spec_step_i_spec_step_no_cont Nat Unit (STau prog) prog ()
example : SpecTStepI (STau prog) () (fun G => G true (some e) (fun Q => Q (k ()) ())) := inferInstance

example (t : spec Nat Unit void) : SpecEq (STau t) (STau t) ∧ SpecEq (STau t) t :=
  ⟨SpecEq_refl _,⟨stau_equiv _⟩⟩

example (t : spec Nat Unit void) :
    SpecTStep true (STau t) (STau t) ∧ SpecTStep true (STau t) t :=
  ⟨⟨spec_equiv_equiv.refl _⟩,spec_tstep_Tau _ _⟩

example (x y z : spec Nat Nat Nat) (h : x ≈ y) (k : y ≈ z) :
    x ≈ z ∧ y ≈ z := ⟨spec_equiv_equiv.trans h k,k⟩
end

open DimSum.ITree

section
abbrev E := moduleE Nat Nat
variable (k : PUnit → itree E void) (e : Nat)
local notation "prog" => ITree.bind (visible e) k
abbrev emit (_ : Unit) : itree E void := prog
local notation "start" => ITree.bind (Ret ()) (emit k e)

example : ITreeTStepS start 0 none (fun G => G (emit k e ()) 0) :=
  itree_step_s_itree_step_no_cont Nat Nat start (emit k e ()) 0
example : ITreeTStepS start 0 (some e) (fun G => G (k .unit) 0) := inferInstance
example : ITreeTStepI start 0 (fun G => G false none (fun Q => Q (emit k e ()) 0)) :=
  itree_step_i_itree_step_no_cont Nat Nat start (emit k e ()) 0
example : ITreeTStepI start 0 (fun G => G true (some e) (fun Q => Q (k .unit) 0)) := inferInstance

example (x : SmallITree.itree E Nat) (t t' : itree E Nat)
    (h : x ⊒ ↓ᵢt) (h' : x ⊒ ↓ᵢt') : ITreeModEq x t ∧ ITreeModEq x t' := ⟨⟨h⟩,⟨h'⟩⟩

variable (l : Nat → itree E Nat) (r : Nat → itree E Nat) (a : Nat)
example : ITreeTStep true (ITree.bind (ITree.bind (Ret a) l) r) (ITree.bind (l a) r) := inferInstance
example : ITreeTStep true (ITree.bind (ITree.bind (Ret a) l) r)
    (ITree.bind (Ret a) (fun v => ITree.bind (l v) r)) :=
  itree_tstep_bind Nat Nat Nat r l _ true
example : ITreeTStepEq true (ITree.bind (ITree.bind (Ret a) l) r) (ITree.bind (l a) r) := inferInstance
example : ITreeTStepEq true (ITree.bind (ITree.bind (Ret a) l) r)
    (ITree.bind (Ret a) (fun v => ITree.bind (l v) r)) :=
  itree_tstep_eq_bind Nat Nat Nat r l _ true

example (t : itree E Nat) (x y : SmallITree.itree E Nat)
    (h : x ⊒ ↓ᵢ(ITree.bind (Ret ()) (fun _ => t))) (h' : y ⊒ ↓ᵢ(ITree.bind (Ret ()) (fun _ => t)))
    (Q : (y ⊒ ↓ᵢ(ITree.bind (Ret ()) (fun _ => t))) → Prop)
    (hq : Q h') : x ⊒ ↓ᵢt ∧ Q h' :=
  ⟨tac_itree_step_auto h,hq⟩

example (t : itree E Nat) (x y : SmallITree.itree E Nat)
    (h : x ⊒ y) (k : y ⊒ ↓ᵢt) : x ⊒ ↓ᵢt := Trans.trans h k
end
