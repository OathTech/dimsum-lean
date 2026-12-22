module

public import DimSum.Spec

@[expose] public section

namespace DimSumTest.Spec
open DimSum

example : Type 1 := spec Nat Nat Nat
example : Type 2 := ITree.itree (specE.{0,0,0} Nat Nat) Nat

section
open scoped SpecNotations
variable (t : spec Nat Bool Nat) (f g : Nat → spec Nat Bool Nat)

example : f ≫= g ≫= t = Spec.bind (Spec.bind t g) f := by
  fail_if_success have _ : spec Nat Bool Nat := t ≫= f
  rfl
example : (∀ₛ (x : Bool) y, ∃ₛ z, (TRet ((x,y),z) : spec Nat Bool ((Bool × Nat) × Nat))) =
    Spec.bind (TAll Bool) (fun x => Spec.bind (TAll Nat) (fun y =>
      Spec.bind (TExist Nat) (fun z => TRet ((x,y),z)))) := rfl
example : (∀ₛ (x y : Nat), ∃ₛ z, (TRet (x+y+z) : spec Nat Bool Nat)) =
    Spec.bind (TAll Nat) (fun x => Spec.bind (TAll Nat) (fun y =>
      Spec.bind (TExist Nat) (fun z => TRet (x+y+z)))) := rfl
end

theorem choices_distinct : ¬ ((TUb : spec Nat Nat void) ≈ TNb) := by
  intro h
  have h' := spec_equiv_inv _ _ h
  rw [spec_equiv_,TUb,TNb,sobserve_sgo,sobserve_sgo] at h'
  exact h'

theorem recover_domain {A B : Type} (k : A → spec Nat Nat void) (l : B → spec Nat Nat void)
    (h : SAll k ≈ SAll l) : A = B := by
  have h' := spec_equiv_inv _ _ h
  rw [spec_equiv_,sobserve_sgo,sobserve_sgo,specView] at h'
  exact h'.choose

theorem erase_silent (s : spec Nat Nat Nat) :
    Spec.bind (STau s) (fun x => STau (TRet x)) ≈ Spec.bind s TRet :=
  bind_Proper (stau_equiv _) fun _ => stau_equiv _

theorem proof_choice (p : Prop) :
    (TAssume p : spec Nat Nat Unit) ≈ SAll (fun _ : PLift p => SRet ()) :=
  spec_equiv_equiv.refl _

#print axioms DimSum.Spec.pack_unpack
#print axioms DimSum.Spec.unpack_pack
#print axioms DimSum.Spec.coind_eq
#print axioms DimSum.Spec.iter_eq
#print axioms unfold_spec_to_itree_eq
#print axioms spec_equiv_inv
#print axioms unfold_bind_
#print axioms spec_to_itree_bind
#print axioms bind_Proper
#print axioms bind_bind
#print axioms unfold_forever
#print axioms unfold_iter
#print axioms choices_distinct
#print axioms recover_domain

end DimSumTest.Spec
