module

import DimSum.Satisfiable

namespace DimSumTest.Satisfiable

open DimSum Iris Iris.BI Iris.ORA
local stepindex Nat
variable {M : Type _} [UCMRA M]
local bi (UPred M)

example (P : UPred M) : satisfiable P ↔ ∃ r : M, ∃ hv : ✓{0} r, P.holds_unpacked 0 r hv :=
  satisfiable_iff_holds _

example (P : Type 2 → UPred M) : satisfiable iprop(∃ x, P x) ↔ ∃ x, satisfiable (P x) :=
  ⟨satisfiable_exist_2 _, satisfiable_exist_1 _⟩

example (P Q R : UPred M) (hs : satisfiable iprop(□ P ∗ Q ∗ R)) :
    satisfiable iprop(□ P ∗ Q) := by
  iSatStart hs
  iintro ⟨#hp,hq,hr⟩
  iclear hr
  iSatStop hs'
  guard_hyp hs' : satisfiable (sat_of_envs iprop(□ P ∗ Q))
  iSatMono hs'
  iframe hq
  iexact hp

example (P : UPred M) (hs : satisfiable iprop(|==> P)) : satisfiable P := by
  iSatStartBupd hs
  iintro >hp
  imodintro
  iSatStop hs'
  iSatMonoBupd hs'
  imodintro
  iexact hp

example (P Q : UPred M) (h₁ : satisfiable P) (_h₂ : satisfiable Q) : satisfiable P := by
  have h : True := trivial
  fail_if_success iSatStart h
  fail_if_success iSatMono h
  iSatMono h₁
  iintro hp
  fail_if_success iSatAccu
  fail_if_success iSatStop
  iexact hp

example {N : Type _} [UCMRA N] (P : UPred M) (Q : UPred N)
    (hp : satisfiable P) (hq : satisfiable Q) : satisfiable P ∧ satisfiable Q := by
  constructor
  · fail_if_success iSatMono hq
    iSatMono hp
    iintro h
    iexact h
  · fail_if_success iSatMono hp
    iSatMono hq
    iintro h
    iexact h

-- A local fact added before iSatMono can annotate the remaining target.
example (P : UPred M) (hs : satisfiable P) (x y : Nat) (hne : x ≠ y) :
    satisfiable iprop(P ∗ ⌜y ≠ x⌝) := by
  have hy : y ≠ x := hne.symm
  iSatMono hs
  iintro hp
  iframe
  ipureintro
  exact hy

#print axioms DimSum.satisfiable_proper
#print axioms DimSum.satisfiable_valid
#print axioms DimSum.satisfiable_init
#print axioms DimSum.sat_start_elim_tac
#print axioms DimSum.sat_start_bupd_elim_tac
#print axioms DimSum.tac_sat_accu
#print axioms DimSum.tac_sat_start_proof

end DimSumTest.Satisfiable
