module

import DimSum.SpecMod
import DimSum.ITreeMod

open DimSum

section
variable (k : Unit → spec Nat Unit void) (e : Nat)
local notation "prog" => Spec.bind (TVis e) k

example : SpecTStepS (STau prog) () none (fun G => G prog ()) := inferInstance
example : SpecTStepS (STau prog) () (some e) (fun G => G (k ()) ()) := inferInstance
example : SpecTStepI (STau prog) () (fun G => G false none (fun Q => Q prog ())) := inferInstance
example : SpecTStepI (STau prog) () (fun G => G true (some e) (fun Q => Q (k ()) ())) := inferInstance

example (t : spec Nat Unit void) : SpecEq (STau t) (STau t) ∧ SpecEq (STau t) t := by
  letI : SpecEq (STau t) t := ⟨stau_equiv _⟩
  exact ⟨inferInstance,inferInstance⟩

example (t : spec Nat Unit void) :
    SpecTStep true (STau t) (STau t) ∧ SpecTStep true (STau t) t := by
  letI : SpecTStep true (STau t) (STau t) := ⟨spec_equiv_equiv.refl _⟩
  exact ⟨inferInstance,inferInstance⟩
end

open DimSum.ITree

section
abbrev E := moduleE Nat Nat
variable (k : PUnit → itree E void) (e : Nat)
local notation "prog" => ITree.bind (visible e) k
abbrev emit (_ : Unit) : itree E void := prog
local notation "start" => ITree.bind (Ret ()) (emit k e)

example : ITreeTStepS start 0 none (fun G => G (emit k e ()) 0) := inferInstance
example : ITreeTStepS start 0 (some e) (fun G => G (k .unit) 0) := inferInstance
example : ITreeTStepI start 0 (fun G => G false none (fun Q => Q (emit k e ()) 0)) := inferInstance
example : ITreeTStepI start 0 (fun G => G true (some e) (fun Q => Q (k .unit) 0)) := inferInstance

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
