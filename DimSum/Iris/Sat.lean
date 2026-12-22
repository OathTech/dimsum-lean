/-
DimSum, dimsum/iris/sat.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import Iris.Algebra.Auth
public import Iris.Algebra.Csum
public import Iris.Algebra.IsOp
public import Iris.Algebra.LocalUpdates
public import Iris.Instances.IProp
public import DimSum.Satisfiable
public import DimSum.Iris.WeakEmbed
public import DimSum.Iris.Adapter.Constant
import Iris.Algebra.HeapView
import DimSum.Stdpp
import DimSum.Axioms

/-! Core cancellation and the embedding of satisfiable predicates into Iris. -/

@[expose] public section

namespace DimSum

open Iris Iris.OFE Iris.ORA Iris.Std
local stepindex Nat

/-! ## View updates and fragment inclusions (11–51) -/

section view
variable {A : Type _} {B : Type _} [OFE A] [UCMRA B]
  (rel : ViewRel A B) [IsViewRel rel]

@[rocq_alias dimsum.core.iris.sat.view_updateP]
theorem view_updateP (a : A) (b : B) (P : View rel → Prop)
    (h : ∀ n bf, rel n a (b • bf) →
      ∃ a' b', P ((●V a') • ◯V b') ∧ rel n a' (b' • bf)) :
    ((●V a) • ◯V b : View rel) ~~>: P :=
  (View.auth_one_op_frag_updateP (R := rel) (a := a) (b := b)
    (Pab := fun a' b' => P ((●V a') • ◯V b')) h).weaken fun _ ⟨_,_,he,hp⟩ => he.symm ▸ hp

@[rocq_alias dimsum.core.iris.sat.view_frag_proj_included]
theorem view_frag_proj_included (b : B) (y : View rel) :
    (◯V b : View rel) ≼ y → b ≼ y.frag := by
  rintro ⟨z,rfl⟩
  exact inc_op_left b z.frag

@[rocq_alias dimsum.core.iris.sat.view_frag_proj_frag_included]
theorem view_frag_proj_frag_included (x : View rel) :
    (◯V x.frag : View rel) ≼ x := by
  rcases x with ⟨a,f⟩
  refine ⟨⟨a,unit⟩,?_⟩
  change View.mk a f = View.mk (none • a) (f • unit)
  rw [unit_right_id]
  rfl

end view

@[rocq_alias dimsum.core.iris.sat.cmra_opM_op_assoc]
theorem cmra_opM_op_assoc {A : Type _} [CMRA A] (x₁ : A) (x₂ x₃ : Option A) :
    x₁ •? (x₂ • x₃) = (x₁ •? x₂) •? x₃ :=
  Option.opM_opM_assoc.symm

/-! ## Cancelling while retaining the core (53–140) -/

@[rocq_alias dimsum.core.iris.sat.CoreCancelable]
class CoreCancelable {A : Type _} [CMRA A] (x : A) : Prop where
  core_cancelableN : ∀ (n : Nat) (y : A) (z : Option A),
    ✓{n} (x • y) → x • y ≡{n}≡ x •? z → some y • pcore x ≡{n}≡ z • pcore x

attribute [rocq_alias dimsum.core.iris.sat.core_cancelableN] CoreCancelable.core_cancelableN
export CoreCancelable (core_cancelableN)

section cancellation
variable {A : Type _} [CMRA A]

@[rocq_alias dimsum.core.iris.sat.CoreCancelable_proper]
theorem CoreCancelable_proper {x y : A} (h : x = y) : CoreCancelable x ↔ CoreCancelable y :=
  h ▸ Iff.rfl

@[rocq_alias dimsum.core.iris.sat.core_cancelable]
theorem core_cancelable (x : A) [CoreCancelable x] (y : A) (z : Option A)
    (hv : ✓ (x • y)) (he : x • y = x •? z) :
    some y • pcore x = z • pcore x :=
  OFE.eq_dist.mpr fun n => core_cancelableN (x := x) n y z hv.validN he.dist

@[rocq_alias dimsum.core.iris.sat.discrete_core_cancelable]
theorem discrete_core_cancelable (x : A) [ORA.Discrete A]
    (h : ∀ y z, ✓ (x • y) → x • y = x •? z → some y • pcore x = z • pcore x) :
    CoreCancelable x where
  core_cancelableN n y z hv he :=
    (h y z ((valid_iff_validN' n).mpr hv) (OFE.Discrete.discrete he)).dist

@[rocq_alias dimsum.core.iris.sat.core_cancelableN_total]
theorem core_cancelableN_total (x : A) [CoreCancelable x] [IsTotal A] (n : Nat) (y z : A)
    (hv : ✓{n} (x • y)) (he : x • y ≡{n}≡ x • z) :
    y • core x ≡{n}≡ z • core x := by
  have hc := core_cancelableN (x := x) n y (some z) hv he
  rw [pcore_eq_core] at hc
  exact hc

@[rocq_alias dimsum.core.iris.sat.core_cancelable_total]
theorem core_cancelable_total (x : A) [CoreCancelable x] [IsTotal A] (y z : A)
    (hv : ✓ (x • y)) (he : x • y = x • z) : y • core x = z • core x :=
  OFE.eq_dist.mpr fun n => core_cancelableN_total x n y z hv.validN he.dist

@[rocq_alias dimsum.core.iris.sat.total_core_cancelableN]
theorem total_core_cancelableN (x : A) [IsTotal A]
    (h : ∀ n y z, ✓{n} (x • y) → x • y ≡{n}≡ x • z → y • core x ≡{n}≡ z • core x) :
    CoreCancelable x where
  core_cancelableN n y z hv he := by
    have hc := h n y (z.getD (core x)) hv (by
      refine he.trans ?_
      cases z
      · exact (op_core x).symm.dist
      · exact .rfl)
    rw [pcore_eq_core]
    cases z
    · simp only [Option.getD, core_op_core] at hc
      exact hc
    · exact hc

@[rocq_alias dimsum.core.iris.sat.cancelable_core_cancelable]
instance cancelable_core_cancelable (x : A) [Cancelable (some x)] : CoreCancelable x where
  core_cancelableN n y z hv he := by
    have hc : some y ≡{n}≡ z := cancelableN (x := some x) hv (by
      rw [Option.some_op_opM (ma := z)]
      exact he)
    exact hc.op .rfl

@[rocq_alias dimsum.core.iris.sat.coreid_core_cancelable]
instance coreid_core_cancelable (x : A) [CoreId x] : CoreCancelable x where
  core_cancelableN n y z _ he := by
    rw [CoreId.core_id, comm' (x := some y), comm' (x := z), Option.some_op_opM (ma := z)]
    exact he


@[rocq_alias dimsum.core.iris.sat.core_cancelable_op]
theorem core_cancelable_op (x₁ x₂ : A) (h₁ : CoreCancelable x₁) (h₂ : CoreCancelable x₂)
    (he : pcore (x₁ • x₂) = pcore x₁ • pcore x₂) : CoreCancelable (x₁ • x₂) where
  core_cancelableN n y z hv hz := by
    rw [he, assoc', assoc', Option.some_op_opM]
    apply h₂.core_cancelableN
    · have hv' : ✓{n} (x₂ • (y • x₁)) := by
        rw [assoc',comm' (y := x₁),assoc']
        exact hv
      apply validN_of_inc _ hv'
      apply op_mono_right
      cases hc : pcore x₁ with
      | some c => exact op_mono_right y (pcore_inc_self hc)
      | none => exact inc_op_left y x₁
    · have hc := h₁.core_cancelableN n (x₂ • y) (some (x₂ •? z))
        (by rw [assoc']; exact hv)
        (by rw [assoc']; rw [op_opM_assoc] at hz; exact hz)
      rw [Option.some_op_opM,Option.some_op_opM] at hc
      rw [← op_opM_assoc, cmra_opM_op_assoc]
      exact Option.dist_of_some_dist_some hc

end cancellation

/-! ## Instances (142–304) -/

@[rocq_alias dimsum.core.iris.sat.dfrac_core_cancelable]
instance dfrac_core_cancelable (dq : DFrac) : CoreCancelable dq := by
  cases dq with
  | own q => infer_instance
  | discard => infer_instance
  | ownDiscard q =>
    change CoreCancelable (DFrac.own q • DFrac.discard)
    exact core_cancelable_op _ _ inferInstance inferInstance rfl

section pairs
variable {A : Type _} {B : Type _} [CMRA A] [CMRA B]

@[rocq_alias dimsum.core.iris.sat.prod_core_cancelable]
theorem prod_core_cancelable (x₁ : A) (x₂ : B) (h₁ : CoreCancelable x₁) (h₂ : CoreCancelable x₂)
    (hp₁ : (pcore x₁).isSome) (hp₂ : (pcore x₂).isSome) : CoreCancelable (x₁,x₂) where
  core_cancelableN n y z hv he := by
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hp₁
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hp₂
    obtain ⟨y₁,y₂⟩ := y
    have hc₁ := h₁.core_cancelableN n y₁ (z.map Prod.fst) hv.1 (by
      cases z <;> exact he.1)
    have hc₂ := h₂.core_cancelableN n y₂ (z.map Prod.snd) hv.2 (by
      cases z <;> exact he.2)
    rw [Prod.mk_pcore,ha,hb]
    rw [ha] at hc₁
    rw [hb] at hc₂
    cases z <;> exact ⟨hc₁,hc₂⟩

@[rocq_alias dimsum.core.iris.sat.prod_total_core_cancelable]
instance prod_total_core_cancelable (x : A × B) [IsTotal A] [IsTotal B]
    [h₁ : CoreCancelable x.1] [h₂ : CoreCancelable x.2] : CoreCancelable x :=
  prod_core_cancelable x.1 x.2 h₁ h₂ (by rw [pcore_eq_core]; rfl) (by rw [pcore_eq_core]; rfl)

end pairs

section sums
variable {A : Type _} {B : Type _} [CMRA A] [CMRA B]

@[rocq_alias dimsum.core.iris.sat.Cinl_opM]
theorem Cinl_opM (x : A) (y : Option A) :
    (Csum.inl (β := B)) x •? y.map Csum.inl = Csum.inl (x •? y) := by
  cases y <;> rfl

@[rocq_alias dimsum.core.iris.sat.Cinr_opM]
theorem Cinr_opM (x : B) (y : Option B) :
    (Csum.inr (α := A)) x •? y.map Csum.inr = Csum.inr (x •? y) := by
  cases y <;> rfl

@[rocq_alias dimsum.core.iris.sat.core_cancelable_Cinl]
instance core_cancelable_Cinl (x : A) [h : CoreCancelable x] :
    CoreCancelable ((Csum.inl (β := B)) x) where
  core_cancelableN n y z hv he := by
    cases y with
    | inr | invalid => exact False.elim hv
    | inl y =>
      change some ((Csum.inl (β := B)) y) • (pcore x).map Csum.inl ≡{n}≡ z • (pcore x).map Csum.inl
      rw [Option.some_op_opM,Cinl_opM]
      cases z with
      | some z =>
        cases z with
        | inr | invalid => exact False.elim he
        | inl z =>
          have hc := h.core_cancelableN n y (some z) hv (Csum.inl_injN (β := B) he)
          rw [Option.some_op_opM,Option.some_op_opM] at hc
          rw [Option.some_op_opM,Cinl_opM]
          exact Option.dist_of_some_dist_some hc
      | none =>
        have hc := h.core_cancelableN n y none hv (Csum.inl_injN (β := B) he)
        rw [Option.some_op_opM] at hc
        cases hh : pcore x with
        | none =>
          rw [hh] at hc
          exact False.elim hc
        | some a =>
          rw [hh] at hc
          exact hc

@[rocq_alias dimsum.core.iris.sat.core_cancelable_Cinr]
instance core_cancelable_Cinr (x : B) [h : CoreCancelable x] :
    CoreCancelable ((Csum.inr (α := A)) x) where
  core_cancelableN n y z hv he := by
    cases y with
    | inl | invalid => exact False.elim hv
    | inr y =>
      change some ((Csum.inr (α := A)) y) • (pcore x).map Csum.inr ≡{n}≡ z • (pcore x).map Csum.inr
      rw [Option.some_op_opM,Cinr_opM]
      cases z with
      | some z =>
        cases z with
        | inl | invalid => exact False.elim he
        | inr z =>
          have hc := h.core_cancelableN n y (some z) hv (Csum.inr_injN (α := A) he)
          rw [Option.some_op_opM,Option.some_op_opM] at hc
          rw [Option.some_op_opM,Cinr_opM]
          exact Option.dist_of_some_dist_some hc
      | none =>
        have hc := h.core_cancelableN n y none hv (Csum.inr_injN (α := A) he)
        rw [Option.some_op_opM] at hc
        cases hh : pcore x with
        | none =>
          rw [hh] at hc
          exact False.elim hc
        | some a =>
          rw [hh] at hc
          exact hc

@[rocq_alias dimsum.core.iris.sat.core_cancelable_Csuminvalid]
instance core_cancelable_Csuminvalid : CoreCancelable (Csum.invalid : Csum A B) where
  core_cancelableN _ y _ hv _ := by cases y <;> exact False.elim hv

@[rocq_alias dimsum.core.iris.sat.core_cancelable_csum]
instance core_cancelable_csum (x : Csum A B) [∀ a : A, CoreCancelable a]
    [∀ b : B, CoreCancelable b] : CoreCancelable x := by
  cases x <;> infer_instance

end sums

@[rocq_alias dimsum.core.iris.sat.core_cancelable_Some]
instance core_cancelable_Some {A : Type _} [CMRA A] (a : A) [h : CoreCancelable a] :
    CoreCancelable (some a) where
  core_cancelableN n y z hv he := by
    rw [Option.pcore_some]
    cases y with
    | some b =>
      cases z with
      | some c =>
        change some (a • b) ≡{n}≡ some a • c at he
        rw [Option.some_op_opM] at he
        exact h.core_cancelableN n b c hv (Option.dist_of_some_dist_some he)
      | none =>
        have hc := h.core_cancelableN n b none hv he
        exact hc
    | none =>
      cases z with
      | none => exact .rfl
      | some c =>
        cases c with
        | none => exact .rfl
        | some c =>
          have eq : a • c ≡{n}≡ a := Option.dist_of_some_dist_some he.symm
          exact (h.core_cancelableN n c none (eq.validN.mpr hv) eq).symm

@[rocq_alias dimsum.core.iris.sat.option_core_cancelable]
instance option_core_cancelable {A : Type _} [CMRA A] (x : Option A)
    [∀ a : A, CoreCancelable a] : CoreCancelable x := by
  cases x <;> infer_instance

open Iris.Std.PartialMap Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap

@[rocq_alias dimsum.core.iris.sat.gmap_core_cancelable]
instance gmap_core_cancelable {K A : Type _} {M : Type _ → Type _}
    [LawfulFiniteMap M K] [CMRA A] (m : M A) [∀ a : A, CoreCancelable a] :
    CoreCancelable m := by
  apply total_core_cancelableN
  intro n m₁ m₂ hv he i
  change (m₁ • core m) !! i ≡{n}≡ (m₂ • core m) !! i
  rw [Heap.get?_op,Heap.get?_op,Heap.get?_core]
  apply core_cancelableN_total (m !! i)
  · rw [← Heap.get?_op]
    exact hv i
  · rw [← Heap.get?_op,← Heap.get?_op]
    exact he i

@[rocq_alias dimsum.core.iris.sat.prod_dfrac_agree_core_cancelable]
instance prod_dfrac_agree_core_cancelable {A : Type _} [OFE A] (x : DFrac × Agree A) :
    CoreCancelable x := by
  rcases x with ⟨q,a⟩
  cases q with
  | own q => infer_instance
  | discard | ownDiscard =>
    apply prod_core_cancelable
    · infer_instance
    · infer_instance
    · rfl
    · rfl

@[rocq_alias dimsum.core.iris.sat.view_core_cancelable]
instance view_core_cancelable {A B : Type _} [OFE A] [UCMRA B] (rel : ViewRel A B)
    [IsViewRel rel] (x : View rel) [CoreCancelable x.frag] : CoreCancelable x := by
  apply total_core_cancelableN
  intro n y z hv he
  have hp := View.ValidN.pair (x := x • y) (n := n) hv
  exact ⟨core_cancelableN_total x.auth n y.auth z.auth hp.1 he.1,
    core_cancelableN_total x.frag n y.frag z.frag hp.2 he.2⟩

/-! ## Authoritative resource, name and embedding (306–338) -/

open IrisAdapter Iris.BI
universe u v

@[rocq_alias dimsum.core.iris.sat.satG]
class SatG (GF : BundledGFunctors.{v,v,v}) (M : Type u) [UCMRA M] where
  sat_inG : ConstantG GF (Auth M)

attribute [rocq_alias dimsum.core.iris.sat.SatG] SatG.mk
attribute [rocq_alias dimsum.core.iris.sat.sat_inG] SatG.sat_inG
export SatG (sat_inG)
attribute [reducible] SatG.sat_inG
attribute [local instance] SatG.sat_inG

@[rocq_alias dimsum.core.iris.sat.«satΣ»]
def «satΣ» (M : Type u) [UCMRA M] : GFunctors.{u} :=
  [⟨constantRF (Auth M)⟩]

/-- Use identity storage when no universe lift is required. -/
@[instance_reducible]
def SatG.ofSubG {GF : BundledGFunctors.{u,u,u}} (M : Type u) [UCMRA M]
    (h : SubG («satΣ» M) GF) : SatG GF M where
  sat_inG := ConstantG.direct (h.get ⟨0,Nat.zero_lt_succ 0⟩)

@[instance, rocq_alias dimsum.core.iris.sat.«subG_satΣ»]
opaque «subG_satΣ» (GF : BundledGFunctors.{u,u,u}) (M : Type u) [UCMRA M]
    [h : SubG («satΣ» M) GF] : SatG GF M :=
  SatG.ofSubG M h

/-- The same signature placed in a higher universe, e.g. next to the module-state package. -/
def «satLiftΣ» (M : Type u) [UCMRA M] : GFunctors.{max u v} :=
  [⟨constantRF (PUnit.{v+1} → Auth M)⟩]

instance (priority := 900) «subG_satLiftΣ» (GF : BundledGFunctors.{max u v,max u v,max u v})
    (M : Type u) [UCMRA M] [h : SubG («satLiftΣ».{u,v} M) GF] : SatG GF M where
  sat_inG := ConstantG.lifted (A := Auth M) (h.get ⟨0,Nat.zero_lt_succ 0⟩)

@[rocq_alias dimsum.core.iris.sat.sat_name]
structure SatName (M : Type u) where
  sat_name_name : GName

attribute [rocq_alias dimsum.core.iris.sat.Build_sat_name] SatName.mk
attribute [rocq_alias dimsum.core.iris.sat.sat_name_name] SatName.sat_name_name
export SatName (sat_name_name)

variable {GF : BundledGFunctors.{v,v,v}} {M : Type u} [UCMRA M] [SatG GF M]
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.sat.satI_def]
def satI_def (γ : SatName M) (P : UPred M) : IProp GF :=
  iprop(∃ m : M, ⌜∀ hv, P.holds_unpacked 0 m hv⌝ ∗
    (⌜m ≼ unit⌝ ∨ constantOwn (A := Auth M) γ.sat_name_name (◯ m)))

@[rocq_alias dimsum.core.iris.sat.satI_aux]
protected opaque satI_aux :
    { f : ∀ {GF : BundledGFunctors.{v,v,v}} {M : Type u} [UCMRA M] [SatG GF M],
        SatName M → UPred M → IProp GF // @f = @satI_def.{u,v} } :=
  ⟨@satI_def, rfl⟩

@[rocq_alias dimsum.core.iris.sat.satI]
def satI (γ : SatName M) (P : UPred M) : IProp GF := DimSum.satI_aux.val γ P

@[rocq_alias dimsum.core.iris.sat.satI_unseal]
protected theorem satI_unseal : @satI.{u,v} = @satI_def.{u,v} := DimSum.satI_aux.property

open DimSum (satI_unseal)

@[rocq_alias dimsum.core.iris.sat.sat_embed]
def sat_embed (γ : SatName M) : WeakEmbed (UPred M) (IProp GF) where
  weak_embed P := satI γ P
  weak_embed_tok :=
    iprop(∃ m : M, constantOwn (A := Auth M) γ.sat_name_name (● m))

/-! ## Relating the two UPred representations -/

/-- On a valid resource the order-based separating conjunction in Iris-Lean
has the source's exact split. Assign the excess frame to the right conjunct. -/
theorem uPred_sep_holds (P Q : UPred M) (n : Nat) (x : M) (hv : ✓{n} x) :
    (iprop(P ∗ Q)).holds_unpacked n x hv ↔
      ∃ a b : M, x ≡{n}≡ a • b ∧
        (∀ ha, P.holds_unpacked n a ha) ∧ (∀ hb, Q.holds_unpacked n b hb) := by
  constructor
  · rintro ⟨a,b,hle,hp,hq⟩
    obtain ⟨c,hc⟩ := OrdIncN.ordN_incN hle
    rw [← assoc'] at hc
    refine ⟨a,b • c,hc,fun _ => hp,fun hb => ?_⟩
    exact Q.mono hq (IncOrd.incN_ordN (incN_op_left n b c)) (Nat.le_refl _)
  · rintro ⟨a,b,he,hp,hq⟩
    exact ⟨a,b,he.symm.to_ordN,hp _,hq _⟩

section embedding
variable (γ : SatName M)

private theorem sat_resource_valid (m : M) :
    (⌜m ≼ unit⌝ ∨ constantOwn (A := Auth M) γ.sat_name_name (◯ m)) ⊢@{IProp GF}
      ⌜✓{0} m⌝ := by
  refine or_elim (pure_mono fun h => h.validN unit_validN) ?_
  exact constantOwn_cmraValid.trans <|
    (internalCmraValid_elim (◯ m)).trans (pure_mono Auth.frag_validN.mp)

/-- The choice of a truth value on invalid resources is immaterial. Either
alternative in the resource condition already entails validity at zero. -/
theorem satI_def_of_extension (P : UPred M) (H : M → Prop)
    (h : ∀ m hv, H m ↔ P.holds_unpacked 0 m hv) :
    satI_def (GF := GF) γ P =
      iprop(∃ m : M, ⌜H m⌝ ∗ (⌜m ≼ unit⌝ ∨ constantOwn (A := Auth M) γ.sat_name_name (◯ m))) := by
  apply BI.equiv_iff.mpr
  unfold satI_def
  refine exists_congr fun m => ?_
  rcases AxClassic (✓{0} m) with hv|hv
  · have hh : (∀ v, P.holds_unpacked 0 m v) ↔ H m :=
      ⟨fun ht => (h _ hv).mpr (ht hv), fun ht v => (h _ v).mp ht⟩
    rw [hh]
    exact .rfl
  · constructor <;> (iintro ⟨-,hr⟩; ihave %h' := sat_resource_valid γ m $$ hr; contradiction)


/-! ## Laws of the satisfiability embedding (340–474) -/

@[rocq_alias dimsum.core.iris.sat.sat_ne]
instance sat_ne : NonExpansive (sat_embed (GF := GF) γ).weak_embed where
  ne n P Q he := by
    change satI (GF := GF) γ P ≡{n}≡ satI γ Q
    rw [satI_unseal]
    unfold satI_def
    refine BI.exists_ne fun m => ?_
    rcases AxClassic (✓{0} m) with hv|hv
    · have hh : (∀ v, P.holds_unpacked 0 m v) ↔ (∀ v, Q.holds_unpacked 0 m v) :=
        ⟨fun h v => (he 0 m (Nat.zero_le n) hv).mp (h v),
         fun h v => (he 0 m (Nat.zero_le n) hv).mpr (h v)⟩
      rw [hh]
    · apply Dist.of_eq
      apply BI.equiv_iff.mpr
      constructor <;> (iintro ⟨-,hr⟩; ihave %h' := sat_resource_valid γ m $$ hr; contradiction)

@[rocq_alias dimsum.core.iris.sat.sat_mono]
theorem sat_mono (P₁ P₂ : UPred M) (h : P₁ ⊢@{UPred M} P₂) :
    ⌈P₁ @ᵂ sat_embed (GF := GF) γ⌉ ⊢ ⌈P₂ @ᵂ sat_embed (GF := GF) γ⌉ := by
  change satI (GF := GF) γ P₁ ⊢ satI γ P₂
  rw [satI_unseal]
  unfold satI_def
  iintro ⟨%m,hp,(he|hm)⟩
  · icases hp with %hp
    icases he with %he
    iexists unit
    isplitr
    · ipureintro
      intro hv
      exact h 0 ⟨unit,hv⟩ (P₁.mono (hp (he.validN hv)) (IncOrd.incN_ordN he.incN) (Nat.le_refl _))
    · ileft
      ipureintro
      exact inc_refl unit
  · icases hp with %hp
    ihave #hv := constantOwn_cmraValid $$ hm
    iexists m
    isplitr [hm]
    · rcases AxClassic (✓{0} m) with hv'|hv'
      · ipureintro
        exact fun v => h 0 ⟨m,v⟩ (hp hv')
      · ihave %ha := internalCmraValid_elim (◯ m) $$ hv
        exact (hv' (Auth.frag_validN.mp ha)).elim
    · iright
      iexact hm

@[rocq_alias dimsum.core.iris.sat.sat_emp]
theorem sat_emp : ⊢ ⌈emp @ᵂ sat_embed (GF := GF) γ⌉ := by
  change ⊢ satI (GF := GF) γ iprop(emp)
  rw [satI_unseal]
  unfold satI_def
  iexists unit
  isplitr
  · ipureintro
    exact fun _ => ordN_refl unit
  · ileft
    ipureintro
    exact inc_refl unit

@[rocq_alias dimsum.core.iris.sat.sat_and_2]
theorem sat_and_2 [ORA.Discrete M] (γ : SatName M) (P₁ P₂ : UPred M) :
    ⌈P₁ @ᵂ sat_embed (GF := GF) γ⌉ ∧ ⌈P₂ @ᵂ sat_embed (GF := GF) γ⌉ ⊢ ⌈P₁ ∧ P₂ @ᵂ sat_embed (GF := GF) γ⌉ := by
  change satI (GF := GF) γ P₁ ∧ satI γ P₂ ⊢ satI γ iprop(P₁ ∧ P₂)
  simp only [satI_unseal,satI_def]
  refine and_exists_right.mp.trans (exists_elim fun m₁ => ?_)
  refine and_exists_left.mp.trans (exists_elim fun m₂ => ?_)
  refine (and_mono persistent_and_sep.mpr persistent_and_sep.mpr).trans ?_
  refine and_assoc.mp.trans (pure_elim_left fun hp₁ => ?_)
  refine and_symm.trans (and_assoc.mp.trans (pure_elim_left fun hp₂ => ?_))
  have hholds (x : M) (h₁ : m₁ ≼ x) (h₂ : m₂ ≼ x) :
      ∀ hv, (iprop(P₁ ∧ P₂)).holds_unpacked 0 x hv :=
    fun hv => ⟨P₁.mono (hp₁ (h₁.validN hv)) (IncOrd.incN_ordN h₁.incN) (Nat.le_refl _),
      P₂.mono (hp₂ (h₂.validN hv)) (IncOrd.incN_ordN h₂.incN) (Nat.le_refl _)⟩
  refine and_symm.trans (and_or_left.mp.trans (or_elim
    (and_or_right.mp.trans (or_elim ?_ ?_)) (and_or_right.mp.trans (or_elim ?_ ?_))))
  · refine pure_elim_left fun h₁ => pure_elim' fun h₂ => ?_
    iintro -
    iexists unit
    isplitr
    · ipureintro
      exact hholds unit h₁ h₂
    · ileft
      ipureintro
      exact inc_refl unit
  · refine pure_elim_right fun h₂ => ?_
    iintro h₁
    iexists m₁
    isplitr
    · ipureintro
      exact hholds m₁ (inc_refl _) (h₂.trans inc_unit)
    · iright
      iexact h₁
  · refine pure_elim_left fun h₁ => ?_
    iintro h₂
    iexists m₂
    isplitr
    · ipureintro
      exact hholds m₂ (h₁.trans inc_unit) (inc_refl _)
    · iright
      iexact h₂
  · refine constantOwn_and_total.trans ?_
    iintro ⟨%m,hm,hi₁,hi₂⟩
    icases hi₁ with %hi₁
    icases hi₂ with %hi₂
    iexists (View.frag m)
    isplitr
    · ipureintro
      exact hholds (View.frag m) (view_frag_proj_included AuthViewRel _ _ hi₁)
        (view_frag_proj_included AuthViewRel _ _ hi₂)
    · iright
      iapply constantOwn_mono (view_frag_proj_frag_included AuthViewRel m) $$ hm

@[rocq_alias dimsum.core.iris.sat.sat_exist_2]
theorem sat_exist_2 (C : Sort _) (P : C → UPred M) :
    ⌈∃ x, P x @ᵂ sat_embed (GF := GF) γ⌉ ⊢ ∃ x, ⌈P x @ᵂ sat_embed (GF := GF) γ⌉ := by
  change satI (GF := GF) γ iprop(∃ x, P x) ⊢ ∃ x, satI γ (P x)
  simp only [satI_unseal,satI_def]
  iintro ⟨%m,hp,hr⟩
  icases hp with %hp
  ihave ⟨hv,hr⟩ := persistent_entails_right (sat_resource_valid γ m) $$ hr
  icases hv with %hv
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := hp hv
  iexists x,m
  isplitr
  · ipureintro
    exact fun _ => hx
  · iexact hr

private theorem sat_own_frag_op (a b : M) :
    constantOwn (A := Auth M) γ.sat_name_name (◯ (a • b)) ⊣⊢
      constantOwn (A := Auth M) γ.sat_name_name (◯ a) ∗
      constantOwn (A := Auth M) γ.sat_name_name (◯ b) := by
  rw [Auth.frag_op]
  exact constantOwn_op

@[rocq_alias dimsum.core.iris.sat.sat_sep]
theorem sat_sep [ORA.Discrete M] (γ : SatName M) (P₁ P₂ : UPred M) :
    ⌈P₁ ∗ P₂ @ᵂ sat_embed (GF := GF) γ⌉ ⊣⊢ ⌈P₁ @ᵂ sat_embed (GF := GF) γ⌉ ∗ ⌈P₂ @ᵂ sat_embed (GF := GF) γ⌉ := by
  change satI (GF := GF) γ iprop(P₁ ∗ P₂) ⊣⊢ satI γ P₁ ∗ satI γ P₂
  simp only [satI_unseal,satI_def]
  constructor
  · iintro ⟨%m,hp,hr⟩
    icases hp with %hp
    ihave ⟨hv,hr⟩ := persistent_entails_right (sat_resource_valid γ m) $$ hr
    icases hv with %hv
    obtain ⟨a,b,he,ha,hb⟩ := (uPred_sep_holds P₁ P₂ 0 m hv).mp (hp hv)
    have h : m = a • b := OFE.Discrete.discrete he
    subst m
    icases hr with (hle|hm)
    · icases hle with %hle
      isplitl
      · iexists a
        isplitr
        · ipureintro
          exact ha
        · ileft
          ipureintro
          exact (inc_op_left _ _).trans hle
      · iexists b
        isplitr
        · ipureintro
          exact hb
        · ileft
          ipureintro
          exact (inc_op_right _ _).trans hle
    · ihave ⟨ha',hb'⟩ := (sat_own_frag_op (GF := GF) γ a b).mp $$ hm
      isplitl [ha']
      · iexists a
        isplitr
        · ipureintro
          exact ha
        · iright
          iexact ha'
      · iexists b
        isplitr
        · ipureintro
          exact hb
        · iright
          iexact hb'
  · iintro ⟨⟨%a,ha,hr⟩,⟨%b,hb,hs⟩⟩
    icases ha with %ha
    icases hb with %hb
    iexists (a • b)
    isplitr
    · ipureintro
      exact fun hv => (uPred_sep_holds _ _ _ _ hv).mpr ⟨a,b,.rfl,ha,hb⟩
    icases hr with (ha'|ha')
    · icases ha' with %ha'
      have h : a • b ≼ b := by simpa only [unit_left_id] using op_mono_left b ha'
      icases hs with (hb'|hb')
      · icases hb' with %hb'
        ileft
        ipureintro
        exact h.trans hb'
      · iright
        iapply constantOwn_mono (GF := GF) (A := Auth M) (Auth.frag_inc_of_inc h) $$ hb'
    · iright
      icases hs with (hb'|hb')
      · icases hb' with %hb'
        have h : a • b ≼ a := by simpa only [unit_right_id] using op_mono_right a hb'
        iapply constantOwn_mono (GF := GF) (A := Auth M) (Auth.frag_inc_of_inc h) $$ ha'
      · iapply (sat_own_frag_op (GF := GF) γ a b).mpr
        iframe

@[rocq_alias dimsum.core.iris.sat.sat_persistently_1]
theorem sat_persistently_1 (P : UPred M) :
    ⌈<pers> P @ᵂ sat_embed (GF := GF) γ⌉ ⊢ <pers> ⌈P @ᵂ sat_embed (GF := GF) γ⌉ := by
  change satI (GF := GF) γ iprop(<pers> P) ⊢ <pers> satI γ P
  simp only [satI_unseal,satI_def]
  iintro ⟨%m,hp,hr⟩
  icases hp with %hp
  ihave ⟨hv,hr⟩ := persistent_entails_right (sat_resource_valid γ m) $$ hr
  icases hv with %hv
  iexists (core m)
  isplitr
  · imodintro
    ipureintro
    exact fun _ => hp hv
  · icases hr with (hle|hm)
    · icases hle with %hle
      imodintro
      ileft
      ipureintro
      exact core_inc_self.trans hle
    · ihave #hc := constantOwn_mono (GF := GF) (A := Auth M) (Auth.frag_inc_of_inc (core_inc_self (x := m))) $$ hm
      imodintro
      iright
      iexact hc

end embedding

section satLaws
variable [ORA.Discrete M] (γ : SatName M)

@[rocq_alias dimsum.core.iris.sat.sat_mixin]
theorem sat_mixin :
    BiWeakEmbedMixin (UPred M) (IProp GF) (sat_embed γ) where
  bi_weak_embed_mixin_ne := sat_ne γ
  bi_weak_embed_mixin_mono := sat_mono γ _ _
  bi_weak_embed_mixin_emp := ⟨Affine.affine,sat_emp γ⟩
  bi_weak_embed_mixin_True :=
    Affine.affine.trans ((sat_emp γ).trans (sat_mono γ _ _ true_intro))
  bi_weak_embed_mixin_and_2 := sat_and_2 γ
  bi_weak_embed_mixin_exist_1 := BiWeakEmbedMixin.exist_of_witness (sat_embed γ) (sat_exist_2 γ)
  bi_weak_embed_mixin_sep := sat_sep γ
  bi_weak_embed_mixin_persistently_1 := sat_persistently_1 γ

@[rocq_alias dimsum.core.iris.sat.sat]
def sat : BiWeakEmbed (UPred M) (IProp GF) :=
  ⟨sat_embed γ, sat_mixin γ⟩

private theorem sat_update (P : UPred M) (ma mf : M)
    (h : ∀ hv, (iprop(|==> P)).holds_unpacked 0 mf hv) :
    (● ma) • (◯ mf) ~~>: fun k =>
      ∃ ma' mf' : M, k = (● ma') • (◯ mf') ∧ ∀ hv, P.holds_unpacked 0 mf' hv := by
  apply view_updateP AuthViewRel
  intro n f hrel
  obtain ⟨⟨i,hi⟩,hv⟩ := AuthViewRel.iff_inc.mp hrel
  have eq : ma = (mf • f) • i := OFE.Discrete.discrete hi
  have hv' : ✓{0} (mf • (f • i)) := by
    rw [assoc',← eq]
    exact ((valid_iff_validN' n).mpr hv).validN
  obtain ⟨x,hx,hp⟩ := h (validN_op_left hv') 0 (f • i) (Nat.le_refl _) hv'
  refine ⟨(x • f) • i,x,⟨(x • f) • i,x,rfl,fun _ => hp⟩,AuthViewRel.of_inc ⟨incN_op_left _ _ _,?_⟩⟩
  rw [← assoc']
  exact ((valid_iff_validN' 0).mpr hx).validN

local notation "ownS" => constantOwn (GF := GF) (A := Auth M) γ.sat_name_name

@[rocq_alias dimsum.core.iris.sat.sat_bupd]
theorem sat_bupd (P : UPred M) :
    ⌈|==> P @ᵂ sat_embed (GF := GF) γ⌉ ==∗⌈sat (GF := GF) γ⌉ ⌈P @ᵂ sat_embed (GF := GF) γ⌉ := by
  refine entails_wand (BIBase.Entails.trans ?_ (weak_embed_bupd_intro (sat γ) _))
  change satI (GF := GF) γ iprop(|==> P) ⊢
    (∃ ma : M, ownS (● ma)) ==∗ (∃ ma : M, ownS (● ma)) ∗ satI γ P
  simp only [satI_unseal,satI_def]
  iintro ⟨%mf,hp,hf⟩ ⟨%ma,ha⟩
  icases hp with %hp
  ihave >hf' : (|==> ownS (◯ mf)) $$ [hf]
  · icases hf with (hle|hf)
    · icases hle with %hle
      imod constantOwn_unit (GF := GF) (A := Auth M)
        (γ := γ.sat_name_name) with h
      imodintro
      iapply constantOwn_mono (GF := GF) (A := Auth M) (Auth.frag_inc_of_inc hle) $$ h
    · imodintro
      iexact hf
  ihave h := (constantOwn_op (GF := GF) (A := Auth M)).mpr $$ [$ha $hf']
  imod constantOwn_updateP (GF := GF) (A := Auth M) (sat_update P ma mf hp) $$
    h with ⟨%k,hk,h⟩
  icases hk with %hk
  obtain ⟨ma',mf',rfl,hp'⟩ := hk
  ihave ⟨ha,hf⟩ := (constantOwn_op (GF := GF) (A := Auth M)).mp $$ h
  imodintro
  isplitl [ha]
  · iexists ma'
    iexact ha
  · iexists mf'
    isplitr
    · ipureintro
      exact hp'
    · iright
      iexact hf

@[rocq_alias dimsum.core.iris.sat.bi_sat_bupd]
instance bi_sat_bupd : BiWeakEmbedBUpd (sat (GF := GF) γ) where
  weak_embed_bupd_bupd := sat_bupd γ

end satLaws

variable [ORA.Discrete M]

@[rocq_alias dimsum.core.iris.sat.sat_closed]
abbrev sat_closed (γ : SatName M) (b : Bool) (F : UPred M) : IProp GF :=
  iprop(∀ P' : UPred M, ⌜satisfiable iprop(P' ∗ F)⌝ ==∗ ⌈{sat (GF := GF) γ}⌉ ∗
    ⌈bif b then iprop(P' ∗ F) else P' @ᵂ sat (GF := GF) γ⌉)

/-! ## Allocation and switching (539–598) -/

@[rocq_alias dimsum.core.iris.sat.sat_alloc_open]
theorem sat_alloc_open (P : UPred M) (h : satisfiable P) :
    ⊢ |==> ∃ γ : SatName M, ⌈{sat (GF := GF) γ}⌉ ∗ ⌈P @ᵂ sat (GF := GF) γ⌉ := by
  obtain ⟨⟨x,hv⟩,hp⟩ := h
  have hv' : ✓ ((● x) • ◯ x) :=
    Auth.auth_both_valid_discrete.mpr ⟨inc_refl _,(valid_iff_validN' 0).mpr hv⟩
  imod constantOwn_alloc (GF := GF) (A := Auth M) ((● x) • ◯ x) hv' with ⟨%γ,h⟩
  ihave ⟨ha,hf⟩ := (constantOwn_op (GF := GF) (A := Auth M)).mp $$ h
  imodintro
  iexists (SatName.mk (M := M) γ)
  simp only [sat,sat_embed,satI_unseal,satI_def]
  isplitl [ha]
  · iexists x
    iexact ha
  · iexists x
    isplitr
    · ipureintro
      exact fun _ => hp
    · iright
      iexact hf

@[rocq_alias dimsum.core.iris.sat.sat_alloc_closed]
theorem sat_alloc_closed (F : UPred M) :
    ⊢ |==> ∃ γ : SatName M, sat_closed (GF := GF) γ true F := by
  imod constantOwn_alloc (GF := GF) (A := Auth M) (● (unit : M))
    (Auth.auth_valid.mpr unit_valid) with ⟨%γ,ha⟩
  imodintro
  iexists (SatName.mk (M := M) γ)
  unfold sat_closed
  iintro %P %hs
  obtain ⟨⟨x,hv⟩,hp⟩ := hs
  have hu : (● (unit : M)) ~~> (● x) • ◯ x := by
    apply Auth.auth_update_alloc
    have hl := LocalUpdate.op_discrete unit unit x fun _ => by
      rw [unit_right_id]
      exact (valid_iff_validN' 0).mpr hv
    rwa [unit_right_id] at hl
  imod constantOwn_update (GF := GF) (A := Auth M) hu $$ ha with h
  ihave ⟨ha,hf⟩ := (constantOwn_op (GF := GF) (A := Auth M)).mp $$ h
  imodintro
  simp only [sat,sat_embed,satI_unseal,satI_def]
  isplitl [ha]
  · iexists x
    iexact ha
  · iexists x
    isplitr
    · ipureintro
      exact fun _ => hp
    · iright
      iexact hf

@[rocq_alias dimsum.core.iris.sat.sat_switch]
theorem sat_switch (γ : SatName M) (P : UPred M) (Q G : IProp GF)
    (h : P ⊢@{UPred M} ∃ P' : UPred M, P' ∗ ⌜⊢ ⌈P' @ᵂ sat (GF := GF) γ⌉ ∗ Q -∗ G⌝) :
    ⊢ ⌈P @ᵂ sat (GF := GF) γ⌉ ∗ Q -∗ G := by
  iintro ⟨hs,hq⟩
  ihave ⟨%P',hs,hg⟩ := weak_embed_mono (sat (GF := GF) γ) h $$ hs
  icases hg with %hg
  iapply hg
  iframe

@[rocq_alias dimsum.core.iris.sat.sat_switch_sep]
theorem sat_switch_sep (γ : SatName M) (P : UPred M) (Q : IProp GF) (G₁ : UPred M)
    (G₂ : IProp GF)
    (h : P ⊢@{UPred M} ∃ P' : UPred M, G₁ ∗ P' ∗ ⌜⊢ ⌈P' @ᵂ sat (GF := GF) γ⌉ ∗ Q -∗ G₂⌝) :
    ⊢ ⌈P @ᵂ sat (GF := GF) γ⌉ ∗ Q -∗ ⌈G₁ @ᵂ sat (GF := GF) γ⌉ ∗ G₂ := by
  apply sat_switch
  iintro hp
  ihave ⟨%P',hg₁,hp,hg⟩ := h $$ hp
  icases hg with %hg
  iexists _
  isplitl
  · iaccu
  · ipureintro
    iintro ⟨⟨hg₁,hp⟩,hq⟩
    iframe hg₁
    iapply hg
    iframe

@[rocq_alias dimsum.core.iris.sat.sat_switch_bupd]
theorem sat_switch_bupd (γ : SatName M) (P : UPred M) (Q G : IProp GF)
    (h : P ⊢@{UPred M} |==> ∃ P' : UPred M, P' ∗ ⌜⌈P' @ᵂ sat (GF := GF) γ⌉ ∗ Q ==∗⌈sat (GF := GF) γ⌉ G⌝) :
    ⌈P @ᵂ sat (GF := GF) γ⌉ ∗ Q ==∗⌈sat (GF := GF) γ⌉ G := by
  iintro ⟨hs,hq⟩
  ihave hs := weak_embed_mono (sat (GF := GF) γ) h $$ hs
  imod weak_embed_bupd_bupd (W := sat (GF := GF) γ) _ $$ hs with ⟨%P',hs,hg⟩
  icases hg with %hg
  iapply hg
  iframe

/-! ## Closing and reopening (600–641) -/

private theorem sat_close_update [∀ x : M, CoreCancelable x] (m f a b : M)
    (hv : ✓ (a • ((core m • f) • b))) :
    ((● (m • f)) • ◯ m) ~~> (● (a • ((core m • f) • b))) • ◯ ((a • core m) • b) := by
  apply Auth.auth_update
  apply (local_update_unital_discrete _ _ _ _).mpr
  intro z hz he
  have hc := core_cancelable_total m f z hz he
  rw [comm' (x := f), comm' (x := z)] at hc
  refine ⟨hv,?_⟩
  rw [hc, ← assoc' (x := core m), comm' (x := z), assoc' (x := a), assoc']

omit [ORA.Discrete M] in
private theorem sat_close_frag (γ : SatName M) (a m : M) :
    (constantOwn (A := Auth M) γ.sat_name_name (● a)) ∗
      (⌜m ≼ unit⌝ ∨ constantOwn (A := Auth M) γ.sat_name_name (◯ m)) ⊢
    constantOwn (A := Auth M) γ.sat_name_name (◯ m) ∗
      constantOwn (A := Auth M) γ.sat_name_name (● a) := by
  iintro ⟨ha,(hle|hm)⟩
  · icases hle with %hle
    have hu : ((◯ (unit : M)) • ● a) ≼ (● a) := by
      change (unit • (● a)) ≼ (● a)
      rw [unit_left_id]
    ihave hu := constantOwn_mono (GF := GF) (A := Auth M) hu $$ ha
    ihave ⟨he,ha⟩ := (constantOwn_op (GF := GF) (A := Auth M)).mp $$ hu
    iframe ha
    iapply constantOwn_mono (GF := GF) (A := Auth M) (Auth.frag_inc_of_inc hle) $$ he
  · iframe

@[rocq_alias dimsum.core.iris.sat.sat_close]
theorem sat_close (γ : SatName M) (P : UPred M) [∀ x : M, CoreCancelable x] :
    ⊢ ⌈P @ᵂ sat (GF := GF) γ⌉ -∗ ⌈{sat (GF := GF) γ}⌉ -∗
      ∃ F : UPred M, ⌜satisfiable iprop(P ∗ F)⌝ ∗ sat_closed (GF := GF) γ false F := by
  simp only [sat,sat_embed,satI_unseal,satI_def]
  iintro ⟨%m,hp,hr⟩ ⟨%a,ha⟩
  icases hp with %hp
  ihave ⟨hm,ha⟩ := sat_close_frag γ a m $$ [$ha $hr]
  ihave ⟨hv,h⟩ := persistent_entails_right
    (constantOwn_cmraValid_op (GF := GF) (A := Auth M) (γ := γ.sat_name_name)
      (a1 := ● a) (a2 := ◯ m)) $$ [$ha $hm]
  icases hv with %hv
  obtain ⟨⟨f,rfl⟩,hf⟩ := Auth.auth_both_valid_discrete.mp hv
  iexists (UPred.ownM (core m • f))
  isplitr
  · ipureintro
    refine ⟨⟨m • f,hf.validN⟩,?_⟩
    apply (uPred_sep_holds P (UPred.ownM (core m • f)) _ _ _).mpr
    refine ⟨m,core m • f,?_,hp,fun _ => ordN_refl _⟩
    rw [assoc',op_core]
  unfold sat_closed
  iintro %P' %hs
  obtain ⟨⟨x,hx⟩,hx'⟩ := hs
  obtain ⟨a₁,a₂,he,ha₁,ha₂⟩ :=
    (uPred_sep_holds P' (UPred.ownM (core m • f)) 0 x hx).mp hx'
  have heq : x = a₁ • a₂ := OFE.Discrete.discrete he
  have hi : core m • f ≼ₒ{0} a₂ := ha₂ (validN_op_right (he.validN.mp hx))
  obtain ⟨a₂',he₂⟩ := discrete_inc_r (OrdIncN.ordN_incN hi)
  have hu : ((● (m • f)) • ◯ m) ~~> (● x) • ◯ ((a₁ • core m) • a₂') := by
    have hxv := (valid_iff_validN' 0).mpr hx
    rw [heq,he₂] at hxv ⊢
    exact sat_close_update m f a₁ a₂' hxv
  imod constantOwn_update_op (GF := GF) (A := Auth M) hu $$ h with h
  ihave ⟨ha,hf⟩ := (constantOwn_op (GF := GF) (A := Auth M)).mp $$ h
  imodintro
  simp only [sat,sat_embed,satI_unseal,satI_def]
  isplitl [ha]
  · iexists x
    iexact ha
  · iexists ((a₁ • core m) • a₂')
    isplitr
    · ipureintro
      have hincl := (inc_op_left a₁ (core m)).trans (inc_op_left _ a₂')
      intro v
      exact P'.mono (ha₁ (hincl.validN v)) (IncOrd.incN_ordN hincl.incN) (Nat.le_refl _)
    · iright
      iexact hf

end DimSum
