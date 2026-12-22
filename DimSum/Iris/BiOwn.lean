/-
DimSum, dimsum/iris/biown.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Iris.Adapter.Constant

/-! Resource ownership in a BI with basic updates. -/

@[expose] public section

namespace DimSum

open Iris Iris.ORA Iris.BI IrisAdapter
local stepindex Nat
universe u v

@[rocq_alias dimsum.core.iris.biown.BiOwn]
structure BiOwn (PROP : Type v) [BI PROP] [BUpd PROP] (A : Type u) [UCMRA A] where
  bi_own : A → PROP
  bi_own_valid (x : A) : bi_own x ⊢ ⌜✓ x⌝
  bi_own_op (x y : A) : bi_own (x • y) ⊣⊢ bi_own x ∗ bi_own y
  bi_own_bupd (x y : A) : x ~~> y → bi_own x ⊢ |==> bi_own y
  bi_own_core (x : A) [CoreId x] : Persistent (bi_own x)
  bi_own_proper : ∀ {x y}, x = y → bi_own x = bi_own y

attribute [rocq_alias dimsum.core.iris.biown.Build_BiOwn] BiOwn.mk
attribute [rocq_alias dimsum.core.iris.biown.bi_own] BiOwn.bi_own
attribute [rocq_alias dimsum.core.iris.biown.bi_own_valid] BiOwn.bi_own_valid
attribute [rocq_alias dimsum.core.iris.biown.bi_own_op] BiOwn.bi_own_op
attribute [rocq_alias dimsum.core.iris.biown.bi_own_bupd] BiOwn.bi_own_bupd
attribute [rocq_alias dimsum.core.iris.biown.bi_own_core] BiOwn.bi_own_core
attribute [rocq_alias dimsum.core.iris.biown.bi_own_proper] BiOwn.bi_own_proper
export BiOwn (bi_own bi_own_valid bi_own_op bi_own_bupd bi_own_core bi_own_proper)

attribute [instance] BiOwn.bi_own_core

@[rocq_alias dimsum.core.iris.biown.bi_own_own]
def bi_own_own {A : Type u} [UCMRA A] {GF : BundledGFunctors.{v,v,v}}
    [ConstantG GF A] [ORA.Discrete A] (γ : GName) : BiOwn (IProp GF) A where
  bi_own := constantOwn γ
  bi_own_valid _ := constantOwn_cmraValid.trans internalCmraValid_discrete.mp
  bi_own_op _ _ := constantOwn_op
  bi_own_bupd _ _ h := constantOwn_update h
  bi_own_core _ := inferInstance
  bi_own_proper := congrArg (constantOwn γ)

end DimSum
