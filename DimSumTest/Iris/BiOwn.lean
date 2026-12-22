module

public import DimSum.Iris.BiOwn

@[expose] public section

namespace DimSumTest.BiOwn
open DimSum DimSum.IrisAdapter Iris Iris.BI Iris.ORA
local stepindex Nat
universe u v

variable {A : Type u} [UCMRA A] [ORA.Discrete A]

-- The same interface can be instantiated within the resource logic.
def baseOwn (A : Type u) [UCMRA A] [ORA.Discrete A] : DimSum.BiOwn (UPred A) A where
  bi_own := UPred.ownM
  bi_own_valid x := (UPred.ownM_valid x).trans internalCmraValid_discrete.mp
  bi_own_op := UPred.ownM_op
  bi_own_bupd _ _ := UPred.bupd_ownM_update
  bi_own_core _ := inferInstance
  bi_own_proper := congrArg UPred.ownM

example (x : A) [CoreId x] : Persistent (bi_own (baseOwn A) x) := inferInstance

omit [ORA.Discrete A] in
theorem updatePair {PROP : Type v} [BI PROP] [BIUpdate PROP]
    (O : DimSum.BiOwn PROP A) (x y z : A) (h : x ~~> y • z) :
    bi_own O x ⊢ |==> (bi_own O y ∗ bi_own O z) := by
  rw [← (bi_own_op O y z).to_eq]
  exact bi_own_bupd O _ _ h

example {GF : BundledGFunctors.{u,u,u}} [g : ElemG GF (constantRF A)]
    (γ : GName) (x : A) :
    letI := ConstantG.direct g
    bi_own (bi_own_own (GF := GF) γ) x = iOwn (GF := GF) (F := constantRF A) γ x := rfl

example {GF : BundledGFunctors.{v,v,v}} [ConstantG GF A] (γ : GName) (x y z : A)
    (h : x ~~> y • z) :
    constantOwn (GF := GF) γ x ⊢ |==> (constantOwn γ y ∗ constantOwn γ z) :=
  updatePair (bi_own_own γ) x y z h

#print axioms DimSum.bi_own_own
#print axioms baseOwn
#print axioms updatePair

end DimSumTest.BiOwn
