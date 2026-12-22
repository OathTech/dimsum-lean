/-
Additional client for the behavior of a module with a silent self-loop.
This file is outside the pinned DimSum inventory.
-/
module

public import DimSum.ProofTechniques
public import DimSum.LRefines
public import DimSum.RefinementExamples
public import DimSum.RefinesMeta

@[expose] public section

namespace DimSumTest.Silent

open DimSum

universe s e

inductive spin_step (E : Type e) :
    PUnit.{s+1} → Option E → (PUnit.{s+1} → Prop) → Prop where
  | silent : spin_step E .unit none (· = .unit)

abbrev spin (E : Type e) : Module.{s,e} E := ⟨⟨spin_step E⟩,.unit⟩

theorem spin_refines {E : Type e} (spec : Module.{s,e} E) : trefines (spin E) spec := by
  refine inv_implies_trefines _ _ (fun _ _ => True) trivial ?_
  intro u t P k _ hs
  cases hs
  exact TTraceEnd ⟨.unit,rfl,trivial⟩ .nil

theorem spin_traces (u : (spin.{0} Nat).m_trans.m_state) (xs : List Nat) (Q) :
    u ~{(spin Nat).m_trans, xs}~>ₗ Q → xs = [] := by
  intro ht
  induction ht with
  | LTraceEnd => rfl
  | LTraceStep hs _ he ih =>
    cases hs
    subst_vars
    exact ih .unit rfl

theorem spin_strict : trefines (spin Nat) mod1 ∧ ¬trefines mod1 (spin Nat) := by
  refine ⟨spin_refines _,?_⟩
  intro hr
  obtain ⟨h⟩ := trefines_lrefines _ _ hr
  have ht : mod1.m_init ~{mod1.m_trans, [1]}~>ₗ - :=
    LTraceStep (xs := []) T1S0 (fun _ _ => LTraceEnd trivial) rfl
  cases spin_traces _ _ _ (h _ ht)

example (m : Module.{1} Nat) : trefines (spin Nat) m := spin_refines m

#print axioms spin_refines
#print axioms spin_strict

end DimSumTest.Silent
