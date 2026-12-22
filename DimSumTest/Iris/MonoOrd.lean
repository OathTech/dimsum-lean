module

public import DimSum.Iris.MonoOrd

@[expose] public section

namespace DimSumTest.MonoOrd

open DimSum Iris Iris.ORA
local stepindex Nat
universe s

def tree : OrdinalMax.{s} := OrdMax (oChoice PUnit fun _ => oO)

theorem rep : tree.{s} ≈ OrdMax oO :=
  ⟨o_le.choice_l fun _ => .O,o_le.O⟩

example : tree.{s} ≠ OrdMax oO := by unfold tree; intro h; cases h

example : MinOrd tree.{s} = MinOrd (OrdMax oO) := MinOrd_eq_iff.mpr rep

example (n : OrdinalMax) : MinOrd n ≼ MinOrd tree :=
  (min_ord_included_mk _ _).mpr (calc
    tree ⊆ OrdMax oO := rep.1
    _ ⊆ n := by cases n; exact o_le.O; exact True.intro)

section Minimum
variable {SI : Type _} [SIdx SI]
local stepindex SI

-- The CMRA and UCMRA recover the local operations used to prove inclusion.
noncomputable example : UCMRA min_ordUR.{s} := inferInstance
example : ORA.Discrete min_ordR.{s} := inferInstance
example : (inferInstance : HasOp min_ord.{s}) = min_ord_op_instance := rfl
example : (inferInstance : HasPCore min_ord.{s}) = min_ord_pcore_instance := rfl
example : (inferInstance : HasValid min_ord.{s}) = min_ord_valid_instance := rfl
example : (inferInstance : HasValidN min_ord.{s}) = min_ord_validN_instance := rfl
example : (inferInstance : HasUnit min_ord.{s}) = min_ord_unit_instance := rfl

end Minimum

example : Iris.Std.LeftAbsorb Eq (MinOrd.{s} (OrdMax oO)) (· • ·) := inferInstance
example : Iris.Std.RightAbsorb Eq (MinOrd.{s} (OrdMax oO)) (· • ·) := inferInstance
example : Iris.Std.Idempotent (α := min_ord.{s}) Eq (· • ·) := inferInstance

theorem fractional (p q : Qp) (h : p + q ≤ 1) :
    ✓ (mono_ord_auth p tree.{s} • mono_ord_auth q (OrdMax oO)) :=
  (mono_ord_auth_frac_op_valid _ _ _ _).mpr ⟨h,rep⟩

example (n m : OrdinalMax) : ¬ ✓ (mono_ord_auth 1 n • mono_ord_auth 1 m) :=
  (mono_ord_auth_op_valid _ _).mp

example (n : OrdinalMax) : mono_ord_auth 1 OrdMaxMax ~~> mono_ord_auth 1 n :=
  mono_ord_update _ (by cases n <;> exact True.intro)

example (n m : OrdinalMax) : CoreId (mono_ord_ub (ord_max_min n m)) := inferInstance

example (n m : OrdinalMax) : IsOp .split (MinOrd (ord_max_min n m)) (MinOrd n) (MinOrd m) :=
  inferInstance

example (n m : OrdinalMax) : IsOp .merge (MinOrd (ord_max_min n m)) (MinOrd n) (MinOrd m) :=
  inferInstance

#print axioms DimSum.ord_max_lt_ind
#print axioms DimSum.min_ord_ra_mixin
#print axioms DimSum.min_ord_ucmra_mixin
#print axioms DimSum.min_ord_included
#print axioms DimSum.mono_ord_auth_frac_op_valid
#print axioms DimSum.mono_ord_both_valid
#print axioms DimSum.mono_ord_update
#print axioms fractional

end DimSumTest.MonoOrd
