/-
DimSum, dimsum/iris/mono_ord.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Ordinal
public import Iris.Algebra.Numbers
public import Iris.Algebra.Auth

/-! Adjoining a maximum, the minimum algebra and its decreasing authority. -/

@[expose] public section

noncomputable section
namespace DimSum

universe s

/-! ## Ordinals with an adjoined maximum (10–109) -/

@[rocq_alias dimsum.core.iris.mono_ord.ordinal_max]
inductive OrdinalMax : Type (s+1) where
  | OrdMax (o : Ordinal.{s})
  | OrdMaxMax

attribute [rocq_alias dimsum.core.iris.mono_ord.OrdMax] OrdinalMax.OrdMax
attribute [rocq_alias dimsum.core.iris.mono_ord.OrdMaxMax] OrdinalMax.OrdMaxMax
export OrdinalMax (OrdMax OrdMaxMax)

@[rocq_alias dimsum.core.iris.mono_ord.ord_max_min]
def ord_max_min : OrdinalMax → OrdinalMax → OrdinalMax
  | OrdMax n, OrdMax m => OrdMax (o_min n m)
  | OrdMax n, OrdMaxMax => OrdMax n
  | OrdMaxMax, m => m

@[rocq_alias dimsum.core.iris.mono_ord.ord_max_subseteq]
instance ord_max_subseteq : HasSubset OrdinalMax where
  Subset
    | OrdMax n, OrdMax m => n ⊆ m
    | OrdMaxMax, OrdMax _ => False
    | _, OrdMaxMax => True

@[rocq_alias dimsum.core.iris.mono_ord.ord_max_lt]
def ord_max_lt : OrdinalMax → OrdinalMax → Prop
  | OrdMax n, OrdMax m => oS n ⊆ m
  | OrdMax _, OrdMaxMax => True
  | OrdMaxMax, _ => False

@[rocq_alias dimsum.core.iris.mono_ord.ord_max_equiv]
instance ord_max_equiv : HasEquiv OrdinalMax := ⟨fun x y => x ⊆ y ∧ y ⊆ x⟩

instance : LE OrdinalMax := ⟨(· ⊆ ·)⟩

@[rocq_alias dimsum.core.iris.mono_ord.ord_max_preorder]
instance ord_max_preorder : Std.IsPreorder OrdinalMax where
  le_refl x := by cases x; exact o_le.refl _; exact True.intro
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;> intro h g
    · exact o_le.trans h g
    · exact True.intro
    · exact False.elim g
    · exact True.intro
    · exact False.elim h
    · exact True.intro
    · exact False.elim g
    · exact True.intro

instance : Std.Refl (α := OrdinalMax) (· ⊆ ·) := ⟨Std.le_refl⟩
instance : Trans (α := OrdinalMax) (· ⊆ ·) (· ⊆ ·) (· ⊆ ·) :=
  ⟨fun h g => Std.le_trans (α := OrdinalMax) h g⟩

@[rocq_alias dimsum.core.iris.mono_ord.ord_max_equiv_equiv]
theorem ord_max_equiv_equiv : Equivalence (α := OrdinalMax) (· ≈ ·) where
  refl x := ⟨Std.le_refl x, Std.le_refl x⟩
  symm h := ⟨h.2,h.1⟩
  trans h g := ⟨Trans.trans h.1 g.1,Trans.trans g.2 h.2⟩

@[rocq_alias dimsum.core.iris.mono_ord.ord_max_min_mono]
theorem ord_max_min_mono (n m n' m' : OrdinalMax) :
    n ⊆ n' → m ⊆ m' → ord_max_min n m ⊆ ord_max_min n' m' := by
  cases n <;> cases m <;> cases n' <;> cases m' <;> intro hn hm <;>
    first | exact False.elim hn | exact False.elim hm | exact True.intro | assumption
          | exact o_min_mono _ _ _ _ hn hm
          | exact o_le.trans (o_min_le_l _ _) hn
          | exact o_le.trans (o_min_le_r _ _) hm

@[rocq_alias dimsum.core.iris.mono_ord.ord_max_mono_proper]
theorem ord_max_mono_proper (n n' : OrdinalMax) (hn : n ⊆ n')
    (m m' : OrdinalMax) (hm : m ⊆ m') : ord_max_min n m ⊆ ord_max_min n' m' :=
  ord_max_min_mono n m n' m' hn hm

@[rocq_alias dimsum.core.iris.mono_ord.o_mono_flip_proper]
theorem MonoOrd.o_mono_flip_proper (n n' : OrdinalMax) (hn : n' ⊆ n)
    (m m' : OrdinalMax) (hm : m' ⊆ m) : ord_max_min n' m' ⊆ ord_max_min n m :=
  ord_max_min_mono n' m' n m hn hm

@[rocq_alias dimsum.core.iris.mono_ord.o_mono_equiv_proper]
theorem MonoOrd.o_mono_equiv_proper (n n' : OrdinalMax) (hn : n ≈ n')
    (m m' : OrdinalMax) (hm : m ≈ m') : ord_max_min n m ≈ ord_max_min n' m' :=
  ⟨ord_max_min_mono n m n' m' hn.1 hm.1,ord_max_min_mono n' m' n m hn.2 hm.2⟩

@[rocq_alias dimsum.core.iris.mono_ord.ord_max_min_comm]
theorem ord_max_min_comm (n m : OrdinalMax) : ord_max_min n m ≈ ord_max_min m n := by
  cases n <;> cases m <;> first | exact ord_max_equiv_equiv.refl _ | exact o_min_comm _ _

@[rocq_alias dimsum.core.iris.mono_ord.ord_max_min_assoc]
theorem ord_max_min_assoc (n m p : OrdinalMax) :
    ord_max_min n (ord_max_min m p) ≈ ord_max_min (ord_max_min n m) p := by
  cases n <;> cases m <;> cases p <;>
    first | exact ord_max_equiv_equiv.refl _ | exact o_min_assoc _ _ _

@[rocq_alias dimsum.core.iris.mono_ord.ord_max_min_le_l]
theorem ord_max_min_le_l (n m : OrdinalMax) : ord_max_min n m ⊆ n := by
  cases n <;> cases m <;> first | exact True.intro | exact o_le.refl _ | exact o_min_le_l _ _

@[rocq_alias dimsum.core.iris.mono_ord.ord_max_min_le_r]
theorem ord_max_min_le_r (n m : OrdinalMax) : ord_max_min n m ⊆ m := by
  cases n <;> cases m <;> first | exact True.intro | exact o_le.refl _ | exact o_min_le_r _ _

@[rocq_alias dimsum.core.iris.mono_ord.ord_max_min_l]
theorem ord_max_min_l (n m : OrdinalMax) : n ⊆ m → ord_max_min n m ≈ n := by
  cases n <;> cases m <;> intro h <;>
    first | exact False.elim h | exact ord_max_equiv_equiv.refl _ | exact o_min_l _ _ h

@[rocq_alias dimsum.core.iris.mono_ord.ord_max_min_r]
theorem ord_max_min_r (n m : OrdinalMax) : m ⊆ n → ord_max_min n m ≈ m := by
  cases n <;> cases m <;> intro h <;>
    first | exact False.elim h | exact ord_max_equiv_equiv.refl _ | exact o_min_r _ _ h

@[rocq_alias dimsum.core.iris.mono_ord.ord_max_min_id]
theorem ord_max_min_id (n : OrdinalMax) : ord_max_min n n ≈ n :=
  ord_max_min_r n n (Std.le_refl n)

@[rocq_alias dimsum.core.iris.mono_ord.ord_max_lt_mono]
theorem ord_max_lt_mono (n m n' m' : OrdinalMax) :
    n ⊆ n' → m' ⊆ m → ord_max_lt n' m' → ord_max_lt n m := by
  cases n <;> cases m <;> cases n' <;> cases m' <;> intro hn hm hlt <;>
    first | exact False.elim hn | exact False.elim hm | exact False.elim hlt | exact True.intro
          | exact o_le.trans (.S_S hn) (o_le.trans hlt hm)

@[rocq_alias dimsum.core.iris.mono_ord.ord_max_lt_ind]
theorem ord_max_lt_ind (P : OrdinalMax → Prop) :
    (∀ x, (∀ y, ord_max_lt y x → P y) → P x) → ∀ a, P a := by
  intro hp a
  apply hp
  intro v h
  cases v with
  | OrdMax y =>
    clear h a
    refine o_lt_ind (fun z => P (OrdMax z)) ?_ y
    intro x ih
    apply hp
    intro v h
    cases v with
    | OrdMax z => exact ih z h
    | OrdMaxMax => exact False.elim h
  | OrdMaxMax => cases a <;> exact False.elim h

/-! ## The discrete minimum algebra (111–186)

A discrete Iris-Lean OFE identifies elements at distance zero. Only
the algebra carrier is quotiented. The transition system, induction
principle and ghost operations continue to take raw trees. -/

open Iris Iris.ORA

def ordMaxSetoid : Setoid OrdinalMax := ⟨(· ≈ ·), ord_max_equiv_equiv⟩

@[rocq_alias dimsum.core.iris.mono_ord.min_ord]
abbrev min_ord := Quotient ordMaxSetoid

@[rocq_alias dimsum.core.iris.mono_ord.MinOrd]
def MinOrd (x : OrdinalMax) : min_ord := Quotient.mk ordMaxSetoid x

@[rocq_alias dimsum.core.iris.mono_ord.min_ord_car]
def min_ord_car (x : min_ord.{s}) : OrdinalMax.{s} := Classical.choose (Quotient.exists_rep x)

@[rocq_alias dimsum.core.iris.mono_ord.min_ord_equiv]
instance min_ord_equiv : HasEquiv min_ord := ⟨fun x y => min_ord_car x ≈ min_ord_car y⟩

@[rocq_alias dimsum.core.iris.mono_ord.min_ord_equivalence]
theorem min_ord_equivalence : Equivalence (α := min_ord) (· ≈ ·) where
  refl x := ord_max_equiv_equiv.refl (min_ord_car x)
  symm h := ord_max_equiv_equiv.symm h
  trans h g := ord_max_equiv_equiv.trans h g

theorem MinOrd_eq_iff {x y : OrdinalMax} : MinOrd x = MinOrd y ↔ x ≈ y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem MinOrd_car (x : min_ord) : MinOrd (min_ord_car x) = x :=
  Classical.choose_spec (Quotient.exists_rep x)

theorem min_ord_car_MinOrd (n : OrdinalMax) : min_ord_car (MinOrd n) ≈ n :=
  MinOrd_eq_iff.mp (MinOrd_car _)

theorem min_ord_equiv_iff_eq (x y : min_ord) : x ≈ y ↔ x = y := by
  change (min_ord_car x ≈ min_ord_car y) ↔ _
  rw [← MinOrd_eq_iff, MinOrd_car, MinOrd_car]

@[rocq_alias dimsum.core.iris.mono_ord.MinOrd_proper]
theorem MinOrd_proper (x y : OrdinalMax) (h : x ≈ y) : MinOrd x ≈ MinOrd y :=
  (min_ord_equiv_iff_eq _ _).mpr (MinOrd_eq_iff.mpr h)

@[rocq_alias dimsum.core.iris.mono_ord.min_ordO]
abbrev min_ordO := min_ord

section Minimum
variable {SI : Type _} [SIdx SI]
local stepindex SI

instance : COFE min_ord := COFE.ofDiscrete _
instance : OFE.Discrete min_ord := ⟨fun h => h⟩

@[rocq_alias dimsum.core.iris.mono_ord.min_ord_unit_instance]
local instance min_ord_unit_instance : HasUnit min_ord := ⟨MinOrd OrdMaxMax⟩

@[rocq_alias dimsum.core.iris.mono_ord.min_ord_valid_instance]
local instance min_ord_valid_instance : HasValid min_ord := ⟨fun _ => True⟩

@[rocq_alias dimsum.core.iris.mono_ord.min_ord_validN_instance]
local instance min_ord_validN_instance : HasValidN min_ord where
  ValidN _ x := ✓ x
  validN_lt h _ := h

@[rocq_alias dimsum.core.iris.mono_ord.min_ord_pcore_instance]
local instance min_ord_pcore_instance : HasPCore min_ord where
  pcore := some
  pcore_idem _ := rfl

namespace MonoOrd

def minOrdOp (x y : min_ord) : min_ord :=
  Quotient.liftOn₂ x y (fun a b => MinOrd (ord_max_min a b))
    fun _ _ _ _ ha hb => MinOrd_eq_iff.mpr (MonoOrd.o_mono_equiv_proper _ _ ha _ _ hb)

theorem minOrdAssoc (x y z : min_ord) :
    minOrdOp x (minOrdOp y z) = minOrdOp (minOrdOp x y) z :=
  Quotient.inductionOn₃ x y z fun a b c => MinOrd_eq_iff.mpr (ord_max_min_assoc a b c)

theorem minOrdComm (x y : min_ord) : minOrdOp x y = minOrdOp y x :=
  Quotient.inductionOn₂ x y fun a b => MinOrd_eq_iff.mpr (ord_max_min_comm a b)

end MonoOrd
open MonoOrd

/-- Iris-Lean needs both laws here as well as in the mixin below. -/
@[rocq_alias dimsum.core.iris.mono_ord.min_ord_op_instance]
local instance min_ord_op_instance : HasOp min_ord where
  op := minOrdOp
  assoc := minOrdAssoc _ _ _
  comm := minOrdComm _ _

@[rocq_alias dimsum.core.iris.mono_ord.min_ord_op_min]
theorem min_ord_op_min (x y : OrdinalMax) :
    MinOrd x • MinOrd y = MinOrd (ord_max_min x y) := rfl

@[rocq_alias dimsum.core.iris.mono_ord.min_ord_included]
theorem min_ord_included (x y : min_ord) : x ≼ y ↔ min_ord_car y ⊆ min_ord_car x := by
  constructor
  · rintro ⟨z,h⟩
    rw [← MinOrd_car y,← MinOrd_car x,← MinOrd_car z,min_ord_op_min,MinOrd_eq_iff] at h
    exact Trans.trans h.1 (ord_max_min_le_l _ _)
  · intro h
    refine ⟨y,?_⟩
    rw [← MinOrd_car x,← MinOrd_car y,min_ord_op_min]
    exact (MinOrd_eq_iff.mpr (ord_max_min_r _ _ h)).symm

theorem min_ord_included_mk (x y : OrdinalMax) : MinOrd x ≼ MinOrd y ↔ y ⊆ x := by
  rw [min_ord_included]
  have hx := min_ord_car_MinOrd x
  have hy := min_ord_car_MinOrd y
  exact ⟨fun h => Trans.trans hy.2 (Trans.trans h hx.1),
    fun h => Trans.trans hy.1 (Trans.trans h hx.2)⟩

/-- The proof arguments of `CMRA.ofDiscreteTotal`. Separating them keeps
the mixin opaque and the operations of the canonical structure reducible. -/
structure TotalRAMixin {A : Type _} (core : A → A) (op : A → A → A) (valid : A → Prop) : Prop where
  assoc (x y z : A) : op x (op y z) = op (op x y) z
  comm (x y : A) : op x y = op y x
  core_op_left (x : A) : op (core x) x = x
  core_idem (x : A) : core (core x) = core x
  valid_op_left (x y : A) : valid (op x y) → valid x
  core_op_mono (x y : A) : ∃ z, core (op x y) = op (core x) z

@[rocq_alias dimsum.core.iris.mono_ord.min_ord_ra_mixin]
theorem min_ord_ra_mixin : TotalRAMixin (A := min_ord) PCore.core (· • ·) (✓ ·) where
  assoc := minOrdAssoc
  comm := minOrdComm
  core_op_left x := Quotient.inductionOn x fun a => by
    change MinOrd a • MinOrd a = MinOrd a
    rw [min_ord_op_min]
    exact MinOrd_eq_iff.mpr (ord_max_min_id a)
  core_idem _ := rfl
  valid_op_left _ _ _ := trivial
  core_op_mono _ y := ⟨y,rfl⟩

@[rocq_alias dimsum.core.iris.mono_ord.min_ordR]
abbrev min_ordR := min_ord

instance : CMRA min_ordR :=
  CMRA.ofDiscreteTotal PCore.core (· • ·) (✓ ·)
    min_ord_ra_mixin.assoc min_ord_ra_mixin.comm min_ord_ra_mixin.core_op_left
    min_ord_ra_mixin.core_idem min_ord_ra_mixin.valid_op_left min_ord_ra_mixin.core_op_mono

@[rocq_alias dimsum.core.iris.mono_ord.min_ord_cmra_discrete]
instance min_ord_cmra_discrete : ORA.Discrete min_ordR where
  discrete_valid {x} := fun h => (show ✓{(0 : SI)} x from h)

@[rocq_alias dimsum.core.iris.mono_ord.min_ord_cmra_total]
instance min_ord_cmra_total : IsTotal min_ordR where
  total x := ⟨x,rfl⟩

@[rocq_alias dimsum.core.iris.mono_ord.min_ord_ucmra_mixin]
theorem min_ord_ucmra_mixin : Unital min_ord where
  unit_valid := trivial
  unit_left_id {x} := Quotient.inductionOn x fun _ => rfl
  pcore_unit := rfl

@[rocq_alias dimsum.core.iris.mono_ord.min_ordUR]
abbrev min_ordUR := min_ord

instance : UCMRA min_ordUR :=
  UORA.ofUCMRAData { toHasUnit := min_ord_unit_instance, toUnital := min_ord_ucmra_mixin }

end Minimum

local stepindex Nat

@[rocq_alias dimsum.core.iris.mono_ord.min_ord_core_id]
instance min_ord_core_id (x : min_ord) : CoreId x where
  core_id := rfl

@[rocq_alias dimsum.core.iris.mono_ord.min_ord_local_update]
theorem min_ord_local_update (x y x' : min_ord) (h : min_ord_car x' ⊆ min_ord_car x) :
    (x,y) ~l~> (x',x') := by
  rw [LocalUpdate.discrete]
  rintro (_|z) _ he
  · exact ⟨trivial,rfl⟩
  · change x = y • z at he
    rw [← MinOrd_car x,← MinOrd_car y,← MinOrd_car z,min_ord_op_min,MinOrd_eq_iff] at he
    have hz := Trans.trans h (Trans.trans he.1 (ord_max_min_le_r _ _))
    refine ⟨trivial,?_⟩
    change x' = x' • z
    rw [← MinOrd_car x',← MinOrd_car z,min_ord_op_min,MinOrd_eq_iff]
    exact ⟨(ord_max_min_l _ _ hz).2,ord_max_min_le_l _ _⟩

theorem min_ord_zero_l (x : min_ord) : MinOrd (OrdMax oO) • x = MinOrd (OrdMax oO) := by
  refine Quotient.inductionOn x fun a => ?_
  change MinOrd (OrdMax oO) • MinOrd a = MinOrd (OrdMax oO)
  rw [min_ord_op_min]
  apply MinOrd_eq_iff.mpr
  apply ord_max_min_l
  cases a
  · exact o_le.O
  · exact True.intro

@[rocq_alias dimsum.core.iris.mono_ord.LeftAbsorb_instance_0]
instance min_ord_left_absorb : Iris.Std.LeftAbsorb Eq (MinOrd (OrdMax oO)) (· • ·) where
  left_absorb := min_ord_zero_l _

theorem min_ord_zero_r (x : min_ord) : x • MinOrd (OrdMax oO) = MinOrd (OrdMax oO) := by
  refine Quotient.inductionOn x fun a => ?_
  change MinOrd a • MinOrd (OrdMax oO) = MinOrd (OrdMax oO)
  rw [min_ord_op_min]
  apply MinOrd_eq_iff.mpr
  apply ord_max_min_r
  cases a
  · exact o_le.O
  · exact True.intro

@[rocq_alias dimsum.core.iris.mono_ord.RightAbsorb_instance_0]
instance min_ord_right_absorb : Iris.Std.RightAbsorb Eq (MinOrd (OrdMax oO)) (· • ·) where
  right_absorb := min_ord_zero_r _

@[rocq_alias dimsum.core.iris.mono_ord.IdemP_instance_0]
instance min_ord_idemp : Iris.Std.Idempotent (α := min_ord) Eq (· • ·) where
  idem {x} := Quotient.inductionOn x fun a => by
    change MinOrd a • MinOrd a = MinOrd a
    rw [min_ord_op_min]
    exact MinOrd_eq_iff.mpr (ord_max_min_id _)

-- As in Iris.MinNat, the direction determines the IPM inputs at tactic time.
set_option synthInstance.checkSynthOrder false in
@[rocq_alias dimsum.core.iris.mono_ord.min_ord_is_op]
instance min_ord_is_op {x y : OrdinalMax} :
    IsOp d (MinOrd (ord_max_min x y)) (MinOrd x) (MinOrd y) where
  is_op := rfl

/-! ## Decreasing authority and persistent upper bounds (188–285) -/

open Iris.Auth

@[rocq_alias dimsum.core.iris.mono_ord.mono_ord]
abbrev mono_ord := Auth min_ordUR

@[rocq_alias dimsum.core.iris.mono_ord.mono_ordR]
abbrev mono_ordR := mono_ord

@[rocq_alias dimsum.core.iris.mono_ord.mono_ordUR]
abbrev mono_ordUR := mono_ord

/-- The matching fragment is part of the authority. No update is needed to project it. -/
@[rocq_alias dimsum.core.iris.mono_ord.mono_ord_auth]
def mono_ord_auth (q : Qp) (n : OrdinalMax) : mono_ord :=
  (●{.own q} (MinOrd n)) • (◯ (MinOrd n))

@[rocq_alias dimsum.core.iris.mono_ord.mono_ord_ub]
def mono_ord_ub (n : OrdinalMax) : mono_ord := ◯ (MinOrd n)

@[rocq_alias dimsum.core.iris.mono_ord.mono_ord_ub_core_id]
instance mono_ord_ub_core_id (n : OrdinalMax) : CoreId (mono_ord_ub n) := by
  unfold mono_ord_ub
  infer_instance

private theorem groupAuthorities {A : Type _} [HasOp A] (a b c d : A) :
    (a • b) • (c • d) = (a • c) • (b • d) := by
  rw [ORA.assoc', ← ORA.assoc' (x := a), ORA.comm' (x := b) (y := c),
    ORA.assoc' (x := a), ← ORA.assoc']

@[rocq_alias dimsum.core.iris.mono_ord.mono_ord_auth_frac_op]
theorem mono_ord_auth_frac_op (q₁ q₂ : Qp) (n : OrdinalMax) :
    mono_ord_auth q₁ n • mono_ord_auth q₂ n = mono_ord_auth (q₁ + q₂) n := by
  unfold mono_ord_auth
  rw [groupAuthorities, ← auth_dfrac_op, DFrac.op_own, op_self]

@[rocq_alias dimsum.core.iris.mono_ord.mono_ord_ub_op]
theorem mono_ord_ub_op (n₁ n₂ : OrdinalMax) :
    mono_ord_ub n₁ • mono_ord_ub n₂ = mono_ord_ub (ord_max_min n₁ n₂) := by
  unfold mono_ord_ub
  rw [← frag_op, min_ord_op_min]

@[rocq_alias dimsum.core.iris.mono_ord.mono_ord_auth_ub_op]
theorem mono_ord_auth_ub_op (q : Qp) (n : OrdinalMax) :
    mono_ord_auth q n = mono_ord_auth q n • mono_ord_ub n := by
  unfold mono_ord_auth mono_ord_ub
  rw [← ORA.assoc, ← frag_op, min_ord_op_min, MinOrd_eq_iff.mpr (ord_max_min_id _)]

@[rocq_alias dimsum.core.iris.mono_ord.mono_ord_ub_op_le_l]
theorem mono_ord_ub_op_le_l (n n' : OrdinalMax) (h : n ⊆ n') :
    mono_ord_ub n = mono_ord_ub n' • mono_ord_ub n := by
  rw [mono_ord_ub_op]
  unfold mono_ord_ub
  rw [MinOrd_eq_iff.mpr (ord_max_min_r _ _ h)]

@[rocq_alias dimsum.core.iris.mono_ord.mono_ord_auth_frac_valid]
theorem mono_ord_auth_frac_valid (q : Qp) (n : OrdinalMax) :
    (✓ mono_ord_auth q n) ↔ q ≤ 1 := by
  unfold mono_ord_auth
  rw [both_dfrac_valid_discrete]
  exact ⟨fun h => h.1,fun h => ⟨h, inc_refl _,trivial⟩⟩

@[rocq_alias dimsum.core.iris.mono_ord.mono_ord_auth_valid]
theorem mono_ord_auth_valid (n : OrdinalMax) : ✓ mono_ord_auth 1 n :=
  auth_both_valid_2 trivial (inc_refl _)

@[rocq_alias dimsum.core.iris.mono_ord.mono_ord_auth_frac_op_valid]
theorem mono_ord_auth_frac_op_valid (q₁ q₂ : Qp) (n₁ n₂ : OrdinalMax) :
    (✓ (mono_ord_auth q₁ n₁ • mono_ord_auth q₂ n₂)) ↔ q₁ + q₂ ≤ 1 ∧ n₁ ≈ n₂ := by
  constructor
  · unfold mono_ord_auth
    rw [groupAuthorities]
    intro hv
    obtain ⟨h,e,_⟩ := auth_dfrac_op_valid.mp (valid_op_left hv)
    exact ⟨h, MinOrd_eq_iff.mp e⟩
  · rintro ⟨h,e⟩
    have he : mono_ord_auth q₁ n₁ = mono_ord_auth q₁ n₂ := by
      unfold mono_ord_auth
      rw [MinOrd_eq_iff.mpr e]
    rw [he, mono_ord_auth_frac_op, mono_ord_auth_frac_valid]
    exact h

@[rocq_alias dimsum.core.iris.mono_ord.mono_ord_auth_op_valid]
theorem mono_ord_auth_op_valid (n₁ n₂ : OrdinalMax) :
    (✓ (mono_ord_auth 1 n₁ • mono_ord_auth 1 n₂)) ↔ False := by
  rw [mono_ord_auth_frac_op_valid]
  exact ⟨fun h => (by grind : ¬ (1 : Rat) + 1 ≤ 1) h.1, False.elim⟩

@[rocq_alias dimsum.core.iris.mono_ord.mono_ord_both_frac_valid]
theorem mono_ord_both_frac_valid (q : Qp) (n m : OrdinalMax) :
    (✓ (mono_ord_auth q n • mono_ord_ub m)) ↔ q ≤ 1 ∧ n ⊆ m := by
  unfold mono_ord_auth mono_ord_ub
  rw [← ORA.assoc, ← frag_op, both_dfrac_valid_discrete, min_ord_op_min, min_ord_included_mk]
  exact ⟨fun h => ⟨h.1, Trans.trans h.2.1 (ord_max_min_le_r n m)⟩,
    fun h => ⟨h.1, (ord_max_min_l n m h.2).2, trivial⟩⟩

@[rocq_alias dimsum.core.iris.mono_ord.mono_ord_both_valid]
theorem mono_ord_both_valid (n m : OrdinalMax) :
    (✓ (mono_ord_auth 1 n • mono_ord_ub m)) ↔ n ⊆ m := by
  rw [mono_ord_both_frac_valid]
  exact ⟨And.right,fun h => ⟨DFrac.valid_own_one,h⟩⟩

@[rocq_alias dimsum.core.iris.mono_ord.mono_ord_ub_mono]
theorem mono_ord_ub_mono (n₁ n₂ : OrdinalMax) (h : n₂ ⊆ n₁) :
    mono_ord_ub n₁ ≼ mono_ord_ub n₂ :=
  frag_inc_of_inc ((min_ord_included_mk _ _).mpr h)

@[rocq_alias dimsum.core.iris.mono_ord.mono_ord_included]
theorem mono_ord_included (q : Qp) (n : OrdinalMax) : mono_ord_ub n ≼ mono_ord_auth q n :=
  inc_op_right _ _

@[rocq_alias dimsum.core.iris.mono_ord.mono_ord_update]
theorem mono_ord_update {n : OrdinalMax} (n' : OrdinalMax) (h : n' ⊆ n) :
    mono_ord_auth 1 n ~~> mono_ord_auth 1 n' :=
  auth_update (min_ord_local_update _ _ _
    ((min_ord_included _ _).mp ((min_ord_included_mk _ _).mpr h)))

end DimSum
