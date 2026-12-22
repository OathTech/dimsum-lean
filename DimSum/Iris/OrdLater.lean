/-
DimSum, dimsum/iris/ord_later.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Iris.MonoOrd
public import DimSum.Iris.Adapter
public import Iris.ProofMode

/-! Ordinal later, its laws and the proof mode modality. -/

@[expose] public section

noncomputable section
namespace DimSum

open Iris Iris.BI Iris.OFE Iris.ORA IrisAdapter
local stepindex Nat
universe s

/-! ## Signature and sealed definitions (79–133) -/

@[rocq_alias dimsum.core.iris.ord_later.ord_laterPreG]
class OrdLaterPreG (GF : BundledGFunctors.{s+1,s+1,s+1}) where
  ord_later_pre_inG : ElemG GF (constantRF mono_ordR.{s})

attribute [rocq_alias dimsum.core.iris.ord_later.OrdLaterPreG] OrdLaterPreG.mk
attribute [rocq_alias dimsum.core.iris.ord_later.ord_later_pre_inG] OrdLaterPreG.ord_later_pre_inG
export OrdLaterPreG (ord_later_pre_inG)
attribute [reducible, instance] OrdLaterPreG.ord_later_pre_inG

@[rocq_alias dimsum.core.iris.ord_later.ord_laterGS]
class OrdLaterGS (GF : BundledGFunctors.{s+1,s+1,s+1})
    extends ord_later_inG : OrdLaterPreG GF where
  ord_later_name : GName

attribute [rocq_alias dimsum.core.iris.ord_later.OrdLaterGS] OrdLaterGS.mk
attribute [rocq_alias dimsum.core.iris.ord_later.ord_later_inG] OrdLaterGS.ord_later_inG
attribute [rocq_alias dimsum.core.iris.ord_later.ord_later_name] OrdLaterGS.ord_later_name
export OrdLaterGS (ord_later_inG ord_later_name)

@[rocq_alias dimsum.core.iris.ord_later.«ord_laterΣ»]
def «ord_laterΣ» : GFunctors.{s+1} := [⟨constantRF mono_ordR.{s}⟩]

@[instance, rocq_alias dimsum.core.iris.ord_later.«subG_ord_laterΣ»]
opaque «subG_ord_laterΣ» (GF : BundledGFunctors.{s+1,s+1,s+1})
    [h : SubG «ord_laterΣ» GF] : OrdLaterPreG GF := {
  ord_later_pre_inG :=
    { τ := (h.in_subG ⟨0,Nat.zero_lt_succ 0⟩).val
      transp := (h.in_subG ⟨0,Nat.zero_lt_succ 0⟩).property.symm }
}

variable {GF : BundledGFunctors.{s+1,s+1,s+1}}
local bi (IProp GF)

section definitions
variable [H : OrdLaterGS GF]

@[rocq_alias dimsum.core.iris.ord_later.ord_later_auth_def]
def ord_later_auth_def (n : OrdinalMax.{s}) : IProp GF :=
  iOwn (F := constantRF mono_ordR.{s}) H.ord_later_name (mono_ord_auth 1 n)

@[rocq_alias dimsum.core.iris.ord_later.ord_later_auth_aux]
opaque ord_later_auth_aux : {f : OrdinalMax.{s} → IProp GF // f = ord_later_auth_def (GF := GF)} := ⟨_,rfl⟩

@[rocq_alias dimsum.core.iris.ord_later.ord_later_auth]
def ord_later_auth : OrdinalMax.{s} → IProp GF := (ord_later_auth_aux (GF := GF)).val

@[rocq_alias dimsum.core.iris.ord_later.ord_later_auth_eq]
theorem ord_later_auth_eq : ord_later_auth (GF := GF) = ord_later_auth_def (GF := GF) :=
  (ord_later_auth_aux (GF := GF)).property

@[rocq_alias dimsum.core.iris.ord_later.ord_later_ub_def]
def ord_later_ub_def (n : OrdinalMax.{s}) : IProp GF :=
  iOwn (F := constantRF mono_ordR.{s}) H.ord_later_name (mono_ord_ub n)

@[rocq_alias dimsum.core.iris.ord_later.ord_later_ub_aux]
opaque ord_later_ub_aux : {f : OrdinalMax.{s} → IProp GF // f = ord_later_ub_def (GF := GF)} := ⟨_,rfl⟩

@[rocq_alias dimsum.core.iris.ord_later.ord_later_ub]
def ord_later_ub : OrdinalMax.{s} → IProp GF := (ord_later_ub_aux (GF := GF)).val

@[rocq_alias dimsum.core.iris.ord_later.ord_later_ub_eq]
theorem ord_later_ub_eq : ord_later_ub (GF := GF) = ord_later_ub_def (GF := GF) :=
  (ord_later_ub_aux (GF := GF)).property

@[rocq_alias dimsum.core.iris.ord_later.ord_later_ctx_def]
def ord_later_ctx_def : IProp GF :=
  ord_later_ub OrdMaxMax

@[rocq_alias dimsum.core.iris.ord_later.ord_later_ctx_aux]
opaque ord_later_ctx_aux : {f : IProp GF // f = ord_later_ctx_def (GF := GF)} := ⟨_,rfl⟩

@[rocq_alias dimsum.core.iris.ord_later.ord_later_ctx]
def ord_later_ctx : IProp GF := (ord_later_ctx_aux (GF := GF)).val

@[rocq_alias dimsum.core.iris.ord_later.ord_later_ctx_eq]
theorem ord_later_ctx_eq : ord_later_ctx (GF := GF) = ord_later_ctx_def (GF := GF) :=
  (ord_later_ctx_aux (GF := GF)).property

@[rocq_alias dimsum.core.iris.ord_later.ord_later_def]
def ord_later_def (P : IProp GF) : IProp GF :=
  iprop(ord_later_ctx -∗ ∃ n, ord_later_ub n ∗
    ∀ n', ⌜ord_max_lt n' n⌝ -∗ ord_later_ub n' -∗ P)

@[rocq_alias dimsum.core.iris.ord_later.ord_later_aux]
opaque ord_later_aux : {f : IProp GF → IProp GF // f = ord_later_def (GF := GF)} := ⟨_,rfl⟩

@[rocq_alias dimsum.core.iris.ord_later.ord_later]
def ord_later : IProp GF → IProp GF := (ord_later_aux (GF := GF)).val

@[rocq_alias dimsum.core.iris.ord_later.ord_later_eq]
theorem ord_later_eq : ord_later (GF := GF) = ord_later_def (GF := GF) :=
  (ord_later_aux (GF := GF)).property

end definitions

scoped syntax:max "▷ₒ " term:40 : term

macro_rules
  | `(▷ₒ $P) => `(ord_later iprop($P))

/-! ## Ordinal later laws (135–283) -/

section lemmas
variable [H : OrdLaterGS GF]

@[rocq_alias dimsum.core.iris.ord_later.ord_later_auth_timeless]
instance ord_later_auth_timeless (n : OrdinalMax.{s}) :
    Timeless (ord_later_auth (GF := GF) n) := by
  rw [ord_later_auth_eq]
  unfold ord_later_auth_def mono_ord_auth
  infer_instance

@[rocq_alias dimsum.core.iris.ord_later.ord_later_ub_timeless]
instance ord_later_ub_timeless (n : OrdinalMax.{s}) :
    Timeless (ord_later_ub (GF := GF) n) := by
  rw [ord_later_ub_eq]
  unfold ord_later_ub_def mono_ord_ub
  infer_instance

@[rocq_alias dimsum.core.iris.ord_later.ord_later_ub_pers]
instance ord_later_ub_pers (n : OrdinalMax.{s}) :
    Persistent (ord_later_ub (GF := GF) n) := by
  rw [ord_later_ub_eq]
  unfold ord_later_ub_def
  infer_instance

@[rocq_alias dimsum.core.iris.ord_later.ord_later_ctx_timeless]
instance ord_later_ctx_timeless : Timeless (ord_later_ctx (GF := GF)) := by
  rw [ord_later_ctx_eq]
  unfold ord_later_ctx_def
  infer_instance

@[rocq_alias dimsum.core.iris.ord_later.ord_later_ctx_pers]
instance ord_later_ctx_pers : Persistent (ord_later_ctx (GF := GF)) := by
  rw [ord_later_ctx_eq]
  unfold ord_later_ctx_def
  infer_instance

@[rocq_alias dimsum.core.iris.ord_later.ord_later_ne]
instance ord_later_ne : NonExpansive (ord_later (GF := GF)) where
  ne n P Q h := by
    rw [ord_later_eq]
    unfold ord_later_def
    exact BI.wand_ne.ne .rfl (BI.exists_ne fun _ =>
      BI.sep_ne.ne .rfl (BI.forall_ne fun _ => BI.wand_ne.ne .rfl (BI.wand_ne.ne .rfl h)))

@[rocq_alias dimsum.core.iris.ord_later.ord_later_proper]
theorem ord_later_proper (_n : Nat) {P Q : IProp GF} (h : P = Q) :
    ord_later P = ord_later Q := congrArg ord_later h

@[rocq_alias dimsum.core.iris.ord_later.ord_later_intro]
theorem ord_later_intro (P : IProp GF) : P ⊢ ▷ₒ P := by
  rw [ord_later_eq]
  unfold ord_later_def
  rw [ord_later_ctx_eq]
  unfold ord_later_ctx_def
  iintro hp hctx
  iexists OrdMaxMax
  iframe hctx
  iintro %_ _ _
  iexact hp

@[rocq_alias dimsum.core.iris.ord_later.ord_later_mono]
theorem ord_later_mono (P₁ P₂ : IProp GF) :
    ⊢ ▷ₒ P₁ -∗ (P₁ -∗ P₂) -∗ ▷ₒ P₂ := by
  rw [ord_later_eq]
  unfold ord_later_def
  iintro hl hp hctx
  icases hl $$ hctx with ⟨%n, hn, hl⟩
  iexists n
  iframe hn
  iintro %n' %hlt hn'
  iapply hp
  iapply hl $$ %n' %hlt hn'

end lemmas

@[rocq_alias dimsum.core.iris.ord_later.ord_later_alloc]
theorem ord_later_alloc [pre : OrdLaterPreG GF] (n : OrdinalMax.{s}) :
    ⊢ |==> ∃ _ : OrdLaterGS GF, ord_later_auth n := by
  imod iOwn_alloc (F := constantRF mono_ordR.{s})
    (E := pre.ord_later_pre_inG) _ (mono_ord_auth_valid n) with ⟨%γ,ha⟩
  imodintro
  iexists OrdLaterGS.mk (GF := GF) γ
  rw [@ord_later_auth_eq GF (OrdLaterGS.mk (GF := GF) γ)]
  unfold ord_later_auth_def
  iexact ha

variable [H : OrdLaterGS GF]

@[rocq_alias dimsum.core.iris.ord_later.ord_later_ctx_alloc]
theorem ord_later_ctx_alloc (n : OrdinalMax.{s}) :
    ord_later_auth (GF := GF) n ⊢ ord_later_ctx := by
  rw [ord_later_auth_eq,ord_later_ctx_eq]
  unfold ord_later_auth_def ord_later_ctx_def
  rw [ord_later_ub_eq]
  unfold ord_later_ub_def
  apply iOwn_mono
  rw [mono_ord_auth_ub_op]
  exact inc_trans (mono_ord_ub_mono _ _ (by cases n <;> exact True.intro)) (inc_op_right _ _)

@[rocq_alias dimsum.core.iris.ord_later.ord_later_ctx_intro]
theorem ord_later_ctx_intro : ⊢ |==> ord_later_ctx (GF := GF) := by
  rw [ord_later_ctx_eq]
  unfold ord_later_ctx_def
  rw [ord_later_ub_eq]
  unfold ord_later_ub_def mono_ord_ub
  exact iOwn_unit (GF := GF) (F := constantRF mono_ordR.{s}) (ε := (unit : mono_ord.{s}))

@[rocq_alias dimsum.core.iris.ord_later.ord_later_update]
theorem ord_later_update (n n' : OrdinalMax.{s}) (h : n' ⊆ n) :
    ord_later_auth (GF := GF) n ⊢ |==> ord_later_auth n' := by
  rw [ord_later_auth_eq]
  unfold ord_later_auth_def
  exact iOwn_update (mono_ord_update _ h)

private theorem ord_later_ub_op (n₁ n₂ : OrdinalMax.{s}) :
    ord_later_ub (GF := GF) n₁ ∗ ord_later_ub n₂ ⊢ ord_later_ub (ord_max_min n₁ n₂) := by
  rw [ord_later_ub_eq]
  unfold ord_later_ub_def
  rw [← mono_ord_ub_op]
  exact iOwn_op.mpr

@[rocq_alias dimsum.core.iris.ord_later.ord_later_sep]
theorem ord_later_sep (P₁ P₂ : IProp GF) :
    ▷ₒ P₁ ∗ ▷ₒ P₂ ⊢ ▷ₒ (P₁ ∗ P₂) := by
  rw [ord_later_eq]
  unfold ord_later_def
  iintro ⟨h₁,h₂⟩ #hctx
  icases h₁ $$ hctx with ⟨%n₁,hn₁,h₁⟩
  icases h₂ $$ hctx with ⟨%n₂,hn₂,h₂⟩
  iexists ord_max_min n₁ n₂
  isplitl [hn₁ hn₂]
  · iapply ord_later_ub_op n₁ n₂ $$ [$hn₁ $hn₂]
  iintro %n' %hlt #hn'
  isplitl [h₁]
  · iapply h₁ $$ %n' %(ord_max_lt_mono _ _ _ _ (Std.le_refl n') (ord_max_min_le_l n₁ n₂) hlt) hn'
  · iapply h₂ $$ %n' %(ord_max_lt_mono _ _ _ _ (Std.le_refl n') (ord_max_min_le_r n₁ n₂) hlt) hn'

@[rocq_alias dimsum.core.iris.ord_later.ord_later_pers]
theorem ord_later_pers (P : IProp GF) : □ ▷ₒ P ⊢ ▷ₒ □ P := by
  rw [ord_later_eq]
  unfold ord_later_def
  iintro #hp #hctx
  icases hp $$ hctx with ⟨%n,hn,hp'⟩
  iexists n
  iframe hn
  iintro %n' %hlt #hn'
  imodintro
  iapply hp' $$ %n' %hlt hn'

@[rocq_alias dimsum.core.iris.ord_later.ord_later_and]
theorem ord_later_and (P Q : IProp GF) : ▷ₒ P ∧ ▷ₒ Q ⊢ ▷ₒ (P ∧ Q) := by
  rw [ord_later_eq]
  unfold ord_later_def
  iintro hpq #hctx
  let F (R : IProp GF) (n : OrdinalMax.{s}) :=
    iprop(ord_later_ub n ∗ ∀ n', ⌜ord_max_lt n' n⌝ -∗ ord_later_ub n' -∗ R)
  ihave h : ((∃ n, F P n) ∧ (∃ m, F Q m)) $$ [hpq]
  · iapply and_parallel $$ hpq
    isplit
    · iintro hp
      iapply hp $$ hctx
    · iintro hq
      iapply hq $$ hctx
  icases and_exists_left.mp $$ h with ⟨%m,h⟩
  icases and_exists_right.mp $$ h with ⟨%n,h⟩
  ihave #hn : ord_later_ub n $$ [h]
  · icases h with ⟨⟨hn,-⟩,-⟩
    iexact hn
  ihave #hm : ord_later_ub m $$ [h]
  · icases h with ⟨-,⟨hm,-⟩⟩
    iexact hm
  iexists ord_max_min n m
  isplitr
  · iapply ord_later_ub_op n m
    isplit
    · iexact hn
    · iexact hm
  iintro %n' %hlt #hn'
  isplit
  · icases h with ⟨⟨-,hp⟩,-⟩
    iapply hp $$ %n' %(ord_max_lt_mono _ _ _ _ (Std.le_refl n') (ord_max_min_le_l n m) hlt) hn'
  · icases h with ⟨-,⟨-,hq⟩⟩
    iapply hq $$ %n' %(ord_max_lt_mono _ _ _ _ (Std.le_refl n') (ord_max_min_le_r n m) hlt) hn'

@[rocq_alias dimsum.core.iris.ord_later.ord_loeb]
theorem ord_loeb (P : IProp GF) :
    ⊢ ord_later_ctx -∗ □ (□ ▷ₒ P -∗ P) -∗ P := by
  rw [ord_later_ctx_eq]
  unfold ord_later_ctx_def
  refine ord_max_lt_ind (fun n => ⊢ ord_later_ub n -∗ □ (□ ▷ₒ P -∗ P) -∗ P) ?_ OrdMaxMax
  intro n ih
  iintro #hn #hl
  iapply hl
  imodintro
  rw [ord_later_eq]
  unfold ord_later_def
  iintro -
  iexists n
  iframe hn
  iintro %n' %hlt #hn'
  rw [ord_later_eq] at ih
  unfold ord_later_def at ih
  iapply ih n' hlt $$ hn'
  imodintro
  iexact hl

@[rocq_alias dimsum.core.iris.ord_later.ord_later_sep_pers]
theorem ord_later_sep_pers (P₁ P₂ : IProp GF) :
    □ ▷ₒ (P₁ ∗ P₂) ⊢ □ ▷ₒ P₁ ∗ □ ▷ₒ P₂ := by
  iintro #hp
  isplit
  · imodintro
    iapply ord_later_mono $$ hp
    iintro ⟨h,-⟩
    iexact h
  · imodintro
    iapply ord_later_mono $$ hp
    iintro ⟨-,h⟩
    iexact h

@[rocq_alias dimsum.core.iris.ord_later.ord_later_elim]
theorem ord_later_elim (P Q : IProp GF) (n : OrdinalMax.{s}) :
    ⊢ ▷ₒ P -∗ ord_later_auth n -∗
      (ord_later_auth n ==∗ ∃ n', ⌜ord_max_lt n' n⌝ ∗ ord_later_auth n' ∗
        (ord_later_auth n' -∗ P ==∗ Q)) -∗ |==> Q := by
  iintro hp ha hwand
  ihave #hctx := ord_later_ctx_alloc n $$ ha
  rw [ord_later_eq]
  unfold ord_later_def
  icases hp $$ hctx with ⟨%m,hm,hp⟩
  rw [ord_later_auth_eq, ord_later_ub_eq]
  unfold ord_later_auth_def ord_later_ub_def
  icombine ha hm gives %hv
  have h := (mono_ord_both_valid n m).mp hv
  imod hwand $$ ha with ⟨%n',%hlt,ha,hwand⟩
  have split : ord_later_auth_def (GF := GF) n' ⊢
      ord_later_auth_def n' ∗ ord_later_ub_def n' := by
    unfold ord_later_auth_def ord_later_ub_def
    rw [← iOwn_op.to_eq, ← mono_ord_auth_ub_op]
  unfold ord_later_auth_def ord_later_ub_def at split
  icases split $$ ha with ⟨ha,hn'⟩
  ihave hp := hp $$ %n' %(ord_max_lt_mono _ _ _ _ (Std.le_refl n') h hlt) hn'
  iapply hwand $$ ha hp

/-! ## Proof-mode instances (285–330) -/

open Iris.ProofMode

@[rocq_alias dimsum.core.iris.ord_later.elim_modal_ord_later]
instance elim_modal_ord_later p io (P Q : IProp GF) :
    ElimModal True p io false (▷ₒ P) P (▷ₒ Q) Q where
  elim_modal _ := by
    refine (sep_mono_left intuitionisticallyIf_elim).trans ?_
    iintro ⟨hp,hq⟩
    iapply ord_later_mono $$ hp hq

@[ipm_class, rocq_alias dimsum.core.iris.ord_later.MaybeIntoOrdLater]
class MaybeIntoOrdLater (P : IProp GF) (Q : outParam (IProp GF)) : Prop where
  maybe_into_ord_later : P ⊢ ▷ₒ Q

attribute [rocq_alias dimsum.core.iris.ord_later.maybe_into_ord_later] MaybeIntoOrdLater.maybe_into_ord_later
export MaybeIntoOrdLater (maybe_into_ord_later)

@[ipm_class, rocq_alias dimsum.core.iris.ord_later.IntoOrdLater]
class IntoOrdLater (P : IProp GF) (Q : outParam (IProp GF)) : Prop
    extends into_ord_later : MaybeIntoOrdLater P Q

attribute [ipm_backtrack, rocq_alias dimsum.core.iris.ord_later.into_ord_later] IntoOrdLater.into_ord_later
export IntoOrdLater (into_ord_later)

@[rocq_alias dimsum.core.iris.ord_later.maybe_into_ord_later_default]
instance (priority := low) maybe_into_ord_later_default (P : IProp GF) :
    MaybeIntoOrdLater P P where
  maybe_into_ord_later := ord_later_intro P

@[rocq_alias dimsum.core.iris.ord_later.into_ord_later_ord_later]
instance (priority := low) into_ord_later_ord_later (P : IProp GF) :
    IntoOrdLater (▷ₒ P) P where
  maybe_into_ord_later := .rfl

@[rocq_alias dimsum.core.iris.ord_later.modality_ord_later_mixin]
theorem modality_ord_later_mixin :
    (∀ (P Q : IProp GF), MaybeIntoOrdLater P Q → □ P ⊢ ▷ₒ □ Q) ∧
    (∀ P Q : IProp GF, ▷ₒ P ∧ ▷ₒ Q ⊢ ▷ₒ (P ∧ Q)) ∧
    (∀ P Q : IProp GF, MaybeIntoOrdLater P Q → P ⊢ ▷ₒ Q) ∧
    (emp ⊢ ▷ₒ emp) ∧
    (∀ {P Q : IProp GF}, (P ⊢ Q) → ▷ₒ P ⊢ ▷ₒ Q) ∧
    (∀ P Q : IProp GF, ▷ₒ P ∗ ▷ₒ Q ⊢ ▷ₒ (P ∗ Q)) := by
  refine ⟨fun _ Q h => (intuitionistically_mono h.maybe_into_ord_later).trans (ord_later_pers Q),
    ord_later_and,fun _ _ h => h.maybe_into_ord_later,ord_later_intro _,?_,ord_later_sep⟩
  intro P Q h
  iintro hp
  iapply ord_later_mono $$ hp
  iintro hp
  iapply h $$ hp

@[rocq_alias dimsum.core.iris.ord_later.modality_ord_later]
def modality_ord_later : Modality (IProp GF) (IProp GF) where
  M := ord_later
  action _ := .transform MaybeIntoOrdLater
  spec
    | true => modality_ord_later_mixin.1
    | false => modality_ord_later_mixin.2.2.1
  emp := modality_ord_later_mixin.2.2.2.1
  mono := modality_ord_later_mixin.2.2.2.2.1
  sep := modality_ord_later_mixin.2.2.2.2.2 _ _

@[rocq_alias dimsum.core.iris.ord_later.from_modal_ord_later]
instance from_modal_ord_later io (P : IProp GF) :
    FromModal io modality_ord_later True (▷ₒ P) (▷ₒ P) P where
  from_modal _ := .rfl

end DimSum
