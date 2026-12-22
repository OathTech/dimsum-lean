module

public import DimSum.Prepost
public import DimSumTest.Link

@[expose] public section

namespace DimSumTest.Prepost

open DimSum DimSum.IrisAdapter DimSumTest.IOMod DimSumTest.Link Iris Iris.BI Iris.ORA
local stepindex Nat

example (e : Bool) : (PPRecv1 e : PPCase) = (PPRecv1 e : @PPCase.{0,0,0} Nat Bool) := rfl

section interpretation
variable {M : Type _} [UCMRA M] (P Q : UPred M) (F : Nat → UPred M → Prop)

example :
    ¬pp_to_ex (pp_prop False (pp_end 0) : DimSum.Prepost.{0} Nat M) F :=
  fun h => h.1

example : pp_to_all (pp_prop False (pp_end 0) : DimSum.Prepost.{0} Nat M) F :=
  fun h => h.elim

example : pp_to_ex (pp_quant fun X : Type => pp_star P (pp_star Q (pp_end X))) (fun X y =>
    X = Nat ∧ y = iprop(P ∗ Q ∗ True)) := ⟨Nat,rfl,rfl⟩

example : pp_to_all (pp_quant fun n : Nat => pp_star P (pp_end n)) F ↔
    ∀ n, F n iprop(P ∗ True) := Iff.rfl

end interpretation

section shrinking

local instance : Shrink.{1,0} (PUnit.{2} → Unit) where
  small_car := Unit
  type_to_small _ := ()
  small_to_type _ _ := ()
  type_to_small_bij _ := rfl
  small_to_type_bij _ := rfl

example (P : UPred (PUnit.{2} → Unit)) :
    uPred_expand (uPred_shrink P) = P := uPred_expand_shrink P

example : Type := uPred_small (PUnit.{2} → Unit)

example : Shrink.{0,0} (Option Nat) := by
  fail_if_success infer_instance
  exact Shrink.refl _

-- A client uses the inverse law without reducing the shrink witness.
example (x : Unit × Unit) :
    small_to_type _ (type_to_small (Unit × Unit) x) = x := by
  fail_if_success with_unfolding_all rfl
  exact small_to_type_bij _ x

example : Shrink.{1,0} ((PUnit.{2} → Unit) × Unit) := inferInstance

example : Shrink.{1,0} ((PUnit.{2} → Unit) × Option Nat) :=
  @prod_shrink _ _ inferInstance (Shrink.refl _)

end shrinking

example (GF : BundledGFunctors.{1,1,1}) : IncOrd (IResUR GF) := by
  fail_if_success have _ := (inferInstance : UCMRA (IResUR GF))
  infer_instance

example (GF : BundledGFunctors.{1,1,1}) (P Q : IProp GF) :
    satisfiable iprop(P ∗ Q) → satisfiable P ∧ satisfiable Q := satisfiable_sep_2 _ _

example {GF : BundledGFunctors.{1,1,1}} {M : Type 1} [UCMRA M] [SatG GF M]
    (P : UPred M) (γ : SatName M) :
    satI_def (GF := GF) γ P =
      iprop(∃ m : M, ⌜uPred_holds P 0 m⌝ ∗
        (⌜m ≼ unit⌝ ∨ constantOwn (A := Auth M) (g := SatG.sat_inG)
          γ.sat_name_name (◯ m))) :=
  satI_def_of_extension γ P _ (uPred_holds_valid P 0)

abbrev identityWrapper := prepost_id.{0,0} (EV := Nat)

example : RespectfulIO (prepost_mod identityWrapper identityWrapper alternating () iprop(True)) :=
  inferInstance

example (m : Module.{1} (io_event Nat)) :
    RespectfulIO (prepost_mod identityWrapper identityWrapper m () iprop(True)) := inferInstance

example (m m' : Module.{1} (io_event Nat)) [VisNoAng m.m_trans] (h : trefines m m') :
    trefines (prepost_mod identityWrapper identityWrapper m () iprop(True))
      (prepost_mod identityWrapper identityWrapper m' () iprop(True)) :=
  prepost_mod_trefines _ _ _ _ _ _ h

example (m : Module.{1} (io_event Nat)) :
    trefines (prepost_mod identityWrapper identityWrapper
      (prepost_mod identityWrapper identityWrapper m () iprop(True)) () iprop(True))
      (prepost_mod identityWrapper identityWrapper m () iprop(True)) :=
  prepost_id_l Unit Unit Nat Nat m _ _ _ _

-- The link request maps 4 to 0, the private handoff maps 1 to 0 and
-- the final reply maps 1 to 9. Only the last two routes start at a component.
theorem routed (m₁ m₂ : Module.{1} (io_event Nat))
    [VisNoAng m₁.m_trans] [VisNoAng m₂.m_trans] :
    trefines (link_mod route
      (prepost_mod identityWrapper identityWrapper m₁ () iprop(True))
      (prepost_mod identityWrapper identityWrapper m₂ () iprop(True)) ())
      (prepost_mod identityWrapper identityWrapper (link_mod route m₁ m₂ ()) () iprop(True)) := by
  have ht : satisfiable (M := Unit) iprop(True) := satisfiable_emp_valid _ true_intro
  have hr (x : UPred Unit) (h : satisfiable x) : satisfiable iprop(x ∗ True ∗ True) := by
    iSatMono h
    iintro h
    iframe
    isplit <;> ipureintro <;> trivial
  have hl (x : UPred Unit) (h : satisfiable x) : satisfiable iprop(True ∗ True ∗ x) := by
    iSatMono h
    iintro h
    iframe
  apply prepost_link (fun _ _ _ _ x₁ x₂ x _ _ => satisfiable x₁ ∧ satisfiable x₂ ∧ satisfiable x)
  · intro _ _ _ _ _ _ _ h
    cases h <;> intro h <;> cases h
  · exact ⟨ht,ht,ht⟩
  · rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨h₁,h₂,_⟩ h
    cases h
    intro x hs
    exact ⟨rfl,4,(),iprop(True),true,hr _ h₁,rfl,route.request,
      fun _ => ⟨ht,h₂,(satisfiable_sep_2 _ _ (satisfiable_sep_2 _ _ hs).2).2⟩⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ h
    cases h
  · rintro _ _ _ _ _ _ _ _ _ _ ⟨_,h₂,hx⟩ _ _ x₁ hs h
    cases h
    exact ⟨rfl,(),iprop(True),true,hr _ h₂,route.handoff,
      fun _ => ⟨(satisfiable_sep_2 _ _ hs).1,ht,hx⟩⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    cases h
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    cases h
  · rintro _ _ _ _ _ _ _ _ _ _ ⟨h₁,_,hx⟩ _ _ x₂ hs h
    cases h
    exact ⟨9,(),true,route.reply,rfl,rfl,iprop(True),hl _ hx,rfl,h₁,(satisfiable_sep_2 _ _ hs).1,ht⟩

local instance (x : Unit) : CoreCancelable x := by
  cases x
  exact coreid_core_cancelable unit

-- Use the same signature twice, and the three distinct names supplied by the rule.
theorem combine (m : Module.{1} (io_event Nat)) [VisNoAng m.m_trans] :
    trefines (prepost_mod identityWrapper identityWrapper
      (prepost_mod identityWrapper identityWrapper m () iprop(True)) () iprop(True))
      (prepost_mod identityWrapper identityWrapper m () iprop(True)) := by
  apply mod_prepost_combine_bi
  let GF := toBundled («satΣ» Unit ++ «satΣ» Unit)
  haveI : SatG GF Unit := inferInstanceAs (SatG (toBundled («satΣ» Unit ++ «satΣ» Unit)) Unit)
  refine ⟨GF,inferInstance,inferInstance,inferInstance,?_⟩
  intro γ₁ γ₂ γ
  refine ⟨fun _ _ _ _ => iprop(True),?_,?_,?_⟩
  · intro e
    simp only [identityWrapper,prepost_id,pp_to_all]
    iintro -
    iexists (iprop(True) : UPred Unit),(iprop(True) : UPred Unit)
    have hs : satisfiable (M := Unit) iprop(True ∗ True) := by
      apply satisfiable_emp_valid
      isplit <;> ipureintro <;> trivial
    isplitr
    · ipureintro
      exact hs
    isplitr
    · ipureintro
      exact hs
    iintro ht₁ ht₂ ht - -
    imodintro
    iframe
    iapply weak_embed_True
    ipureintro
    trivial
  · intro _ _ _ e
    simp only [identityWrapper,prepost_id,pp_to_all,pp_to_ex_bi]
    iintro ht₁ ht₂ ht - -
    imodintro
    iframe
  · intro _ _ _ e
    simp only [identityWrapper,prepost_id,pp_to_all,pp_to_ex_bi]
    iintro ht₁ ht₂ ht - - -
    imodintro
    iframe

#print axioms DimSum.pp_to_ex_exists
#print axioms DimSum.pp_to_all_forall
#print axioms DimSum.pp_to_ex_bi_to_ex
#print axioms DimSum.uPred_eq
#print axioms DimSum.uPred_expand_shrink
#print axioms DimSum.uPred_shrink_inj
#print axioms DimSum.prepost_mod_trefines
#print axioms DimSum.prepost_trans_step_Recv1_i
#print axioms DimSum.prepost_trans_step_Inside_s
#print axioms DimSum.prepost_id_l
#print axioms DimSum.prepost_link
#print axioms DimSum.mod_prepost_combine
#print axioms DimSum.mod_prepost_combine_bi
#print axioms DimSum.mod_prepost_impl
#print axioms DimSum.mod_prepost_impl_prop
#print axioms DimSum.prepost_mod_respectfulIO
#print axioms routed
#print axioms combine

end DimSumTest.Prepost
