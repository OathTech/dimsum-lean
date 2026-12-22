/-
DimSum, dimsum/iris/expr.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Module
public import DimSum.TRefines
import DimSum.NBMod
public import DimSum.Iris.OrdLater
public import DimSum.Iris.Sim

/-! Expression judgments with evaluation contexts and suspended continuations. -/

@[expose] public section

noncomputable section
namespace DimSum

open Iris Iris.BI Iris.OFE Iris.ProofMode IrisAdapter
local stepindex Nat
universe s e u v

@[rocq_alias dimsum.core.iris.expr.mod_lang]
structure ModLang (EV : Type e) (GF : BundledGFunctors.{s+1,s+1,s+1}) where
  mexpr : Type u
  mectx : Type v
  mfill : mectx → mexpr → mexpr
  mcomp_ectx : mectx → mectx → mectx
  mtrans : ModTrans.{s,e} EV
  mexpr_rel : mtrans.m_state → mexpr → mectx → Prop
  mstate_interp : mtrans.m_state → IProp GF
  mfill_comp (σ : mtrans.m_state) (K₁ K₂ : mectx) (a : mexpr) :
    mexpr_rel σ (mfill K₂ a) K₁ ↔ mexpr_rel σ a (mcomp_ectx K₁ K₂)

attribute [rocq_alias dimsum.core.iris.expr.ModLang] ModLang.mk
attribute [rocq_alias dimsum.core.iris.expr.mexpr] ModLang.mexpr
attribute [rocq_alias dimsum.core.iris.expr.mectx] ModLang.mectx
attribute [rocq_alias dimsum.core.iris.expr.mfill] ModLang.mfill
attribute [rocq_alias dimsum.core.iris.expr.mcomp_ectx] ModLang.mcomp_ectx
attribute [rocq_alias dimsum.core.iris.expr.mtrans] ModLang.mtrans
attribute [rocq_alias dimsum.core.iris.expr.mexpr_rel] ModLang.mexpr_rel
attribute [rocq_alias dimsum.core.iris.expr.mstate_interp] ModLang.mstate_interp
attribute [rocq_alias dimsum.core.iris.expr.mfill_comp] ModLang.mfill_comp
export ModLang (mexpr mectx mfill mcomp_ectx mtrans mexpr_rel mstate_interp mfill_comp)

instance {EV : Type e} {GF : BundledGFunctors.{s+1,s+1,s+1}} :
    CoeOut (ModLang EV GF) (ModTrans.{s,e} EV) := ⟨mtrans⟩

section expr
variable {EV : Type e} {GF : BundledGFunctors.{s+1,s+1,s+1}}
local bi (IProp GF)

section definition
variable {Λ : ModLang.{s,e,u,v} EV GF} [DimsumGS GF] {ts : TgtSrc}
local instance : OFE Λ.mexpr := OFE.ofDiscrete _
local notation "Post" => Λ.mexpr → IProp GF
local notation "Handler" => DSHandler (GF := GF) true ts Λ.mtrans

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_pre]
def sim_gen_expr_pre (π : Handler) (inner : Λ.mexpr → (Post) → IProp GF)
    (a : Λ.mexpr) (Φ : Post) : IProp GF :=
  iprop(∀ σ K, ⌜Λ.mexpr_rel σ a K⌝ -∗ Λ.mstate_interp σ -∗
    σ ≈≈> ⇑{ts,Λ.mtrans} (fun κ x =>
      iprop((∃ b, ⌜κ = none⌝ ∗ ⌜Λ.mexpr_rel x b K⌝ ∗ Λ.mstate_interp x ∗ Φ b) ∨
        (π.ds_handler_name ⤳ x ~[κ @ π]~> (∃ y b, ⌜Λ.mexpr_rel y b K⌝ ∗
          Λ.mstate_interp y ∗ π.ds_handler_name ⤳ y ∗ inner b Φ)))))

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_pre_ne]
theorem sim_gen_expr_pre_ne (π : Handler) (n : Nat) {R S : Λ.mexpr → (Post) → IProp GF}
    (hr : ∀ a b, a = b → ∀ p q, p ≡{n}≡ q → R a p ≡{n}≡ S b q)
    {a b : Λ.mexpr} (he : a = b) {Φ Ψ : Post} (h : Φ ≡{n}≡ Ψ) :
    sim_gen_expr_pre π R a Φ ≡{n}≡ sim_gen_expr_pre π S b Ψ := by
  subst b
  unfold sim_gen_expr_pre
  refine BI.forall_ne fun _ => BI.forall_ne fun _ => BI.wand_ne.ne .rfl (BI.wand_ne.ne .rfl ?_)
  refine sim_gen_ne (GF := GF) (m := Λ.mtrans) (b := false) (ts := ts) n ?_ rfl
  refine ⟨?_,rfl⟩
  intro κ σ
  simp only [ds_handler_lift]
  refine BI.or_ne.ne (BI.exists_ne fun x =>
    BI.sep_ne.ne .rfl (BI.sep_ne.ne .rfl (BI.sep_ne.ne .rfl (h x)))) (BI.wand_ne.ne .rfl ?_)
  refine switch_mod_ne n ⟨.rfl,rfl⟩ ⟨.rfl,rfl⟩ rfl ?_
  exact BI.exists_ne fun _ => BI.exists_ne fun y =>
    BI.sep_ne.ne .rfl (BI.sep_ne.ne .rfl (BI.sep_ne.ne .rfl (hr y y rfl Φ Ψ h)))

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_pre_mono]
theorem sim_gen_expr_pre_mono (π : Handler) (R S : Λ.mexpr → (Post) → IProp GF) :
    ⊢ (□ (∀ a Φ, R a Φ -∗ S a Φ) →
      ∀ a Φ, sim_gen_expr_pre π R a Φ -∗ sim_gen_expr_pre π S a Φ) := by
  iintro #hi %a %Φ h
  unfold sim_gen_expr_pre
  iintro %σ %K %he hs
  ihave h := h $$ %σ %K %he hs
  iapply sim_gen_wand $$ h
  simp only [ds_handler_lift]
  iintro %κ %x (h|h)
  · ileft
    iexact h
  iright
  iintro hx
  imod h $$ hx with ⟨%y,%b,%hb,hs,hy,h⟩
  iexists y,b
  iframe
  isplit
  · ipureintro
    exact hb
  iapply hi $$ %b %Φ h

abbrev SimGenExpr.functional (π : Handler) (R : Λ.mexpr × (Post) → IProp GF) :=
  Function.uncurry (sim_gen_expr_pre π (Function.curry R))

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_pre_monotone]
local instance sim_gen_expr_pre_monotone (π : Handler) :
    BIMonoPred (SimGenExpr.functional π) where
  mono_pred {X Y} _ _ := by
    iintro #hi %⟨a,Φ⟩ h
    simp only [SimGenExpr.functional,Function.uncurry]
    iapply sim_gen_expr_pre_mono $$ [] %a %Φ h
    iintro !> %b %Ψ h
    simp only [Function.curry]
    iapply hi $$ %(b,Ψ) h
  mono_pred_ne {X} hX := by
    constructor
    rintro n ⟨a,Φ⟩ ⟨b,Ψ⟩ ⟨he,hp⟩
    exact sim_gen_expr_pre_ne π n (fun _ _ e _ _ h => hX.ne ⟨e,h⟩) he hp

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr]
def sim_gen_expr (π : Handler) : Λ.mexpr → (Post) → IProp GF :=
  Function.curry (bi_least_fixpoint (SimGenExpr.functional π))

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_ne]
instance sim_gen_expr_ne (π : Handler) : NonExpansive₂ (sim_gen_expr π) :=
  NonExpansive.curry inferInstance

end definition

scoped syntax:max "TGT " term:max " @ " term:max ppSpace "{" noWs "{ " term " }" noWs "}" : term
scoped syntax:max "TGT " term:max " @ " term:max ppSpace "{" noWs "{ " ident ", " term " }" noWs "}" : term
scoped syntax:max "TGT " term:max " @ " term:max ppSpace "{" noWs "{ " "-" " }" noWs "}" : term
macro_rules
  | `(TGT $e @ $π {{ $Φ }}) => `(sim_gen_expr (ts := Tgt) $π $e $Φ)
  | `(TGT $e @ $π {{ $x:ident, $P }}) => `(sim_gen_expr (ts := Tgt) $π $e (fun $x => iprop($P)))
  | `(TGT $e @ $π {{ - }}) => `(sim_gen_expr (ts := Tgt) $π $e (fun _ => iprop(False)))

scoped syntax:max "SRC " term:max " @ " term:max ppSpace "{" noWs "{ " term " }" noWs "}" : term
scoped syntax:max "SRC " term:max " @ " term:max ppSpace "{" noWs "{ " ident ", " term " }" noWs "}" : term
scoped syntax:max "SRC " term:max " @ " term:max ppSpace "{" noWs "{ " "-" " }" noWs "}" : term
macro_rules
  | `(SRC $e @ $π {{ $Φ }}) => `(sim_gen_expr (ts := Src) $π $e $Φ)
  | `(SRC $e @ $π {{ $x:ident, $P }}) => `(sim_gen_expr (ts := Src) $π $e (fun $x => iprop($P)))
  | `(SRC $e @ $π {{ - }}) => `(sim_gen_expr (ts := Src) $π $e (fun _ => iprop(False)))

namespace Hotpot
scoped macro:max "WP " e:term:max " @ " π:term:max ppSpace "{" noWs "{ " Φ:term " }" noWs "}" :
    term => `(sim_gen_expr $π $e $Φ)
scoped macro:max "WP " e:term:max " @ " π:term:max ppSpace "{" noWs "{ " x:ident ", " P:term
    " }" noWs "}" : term => `(sim_gen_expr $π $e (fun $x => iprop($P)))
scoped macro:max "WP " e:term:max " @ " π:term:max ppSpace "{" noWs "{ " "-" " }" noWs "}" :
    term => `(sim_gen_expr $π $e (fun _ => iprop(False)))
end Hotpot

open scoped Hotpot

variable {ts : TgtSrc} {Λ : ModLang.{s,e,u,v} EV GF} [DimsumGS GF]
local instance : OFE Λ.mexpr := OFE.ofDiscrete _
local notation "Post" => Λ.mexpr → IProp GF
local notation "Handler" => DSHandler (GF := GF) true ts Λ.mtrans
attribute [local instance] sim_gen_expr_pre_monotone

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_unfold]
theorem sim_gen_expr_unfold (a : Λ.mexpr) (π : Handler) (Φ : Post) :
    WP a @ π {{ Φ }} ⊣⊢ sim_gen_expr_pre π (sim_gen_expr π) a Φ :=
  BiEntails.of_eq (least_fixpoint_unfold (SimGenExpr.functional π) (x := (a,Φ)))

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_strong_ind]
theorem sim_gen_expr_strong_ind (π : Handler) (R : Λ.mexpr → (Post) → IProp GF)
    (hne : NonExpansive₂ R) :
    ⊢ (□ ∀ a Φ, sim_gen_expr_pre π (fun b Ψ => iprop(R b Ψ ∧ WP b @ π {{ Ψ }})) a Φ -∗ R a Φ) -∗
      ∀ a Φ, WP a @ π {{ Φ }} -∗ R a Φ := by
  letI : NonExpansive (fun x : Λ.mexpr × (Post) => R x.1 x.2) := hne.uncurry
  iintro #hpre %a %Φ h
  simp only [sim_gen_expr,Function.curry]
  iapply least_fixpoint_ind (SimGenExpr.functional π) (fun x => R x.1 x.2) $$ [] %(a,Φ) h
  iintro !> %⟨b,Ψ⟩ h
  have eta (f : Λ.mexpr × (Post) → IProp GF) :
      Function.curry f = fun x y => f (x,y) := rfl
  simp only [SimGenExpr.functional,Function.uncurry,eta]
  iapply hpre $$ %b %Ψ h

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_ind]
theorem sim_gen_expr_ind (π : Handler) (R : Λ.mexpr → (Post) → IProp GF)
    (hne : NonExpansive₂ R) :
    ⊢ (□ ∀ a Φ, sim_gen_expr_pre π R a Φ -∗ R a Φ) -∗
      ∀ a Φ, WP a @ π {{ Φ }} -∗ R a Φ := by
  iintro #hpre
  iapply sim_gen_expr_strong_ind π R hne
  iintro !> %a %Φ h
  iapply hpre $$ %a %Φ
  iapply sim_gen_expr_pre_mono $$ [] %a %Φ h
  iintro !> %b %Ψ ⟨h,-⟩
  iexact h

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_wand_strong]
theorem sim_gen_expr_wand_strong (a : Λ.mexpr) (π : Handler) (Φ Ψ : Post) :
    ⊢ WP a @ π {{ Ψ }} -∗ (∀ b, Ψ b ={∅}=∗ Φ b) -∗ WP a @ π {{ Φ }} := by
  let F (x : Λ.mexpr) (p : Post) :=
    iprop(∀ q : (Post), (∀ b, p b ={∅}=∗ q b) -∗ WP x @ π {{ q }})
  have hn : NonExpansive₂ F := by
    constructor
    intro n x y e p p' hp
    obtain rfl := show x = y from e
    exact BI.forall_ne fun _ => BI.wand_ne.ne
      (BI.forall_ne fun b => BI.wand_ne.ne (hp b) .rfl) .rfl
  iintro h hw
  ihave hgen : (∀ p, WP a @ π {{ p }} -∗ F a p) $$ []
  · iintro %p h
    iapply sim_gen_expr_ind π F hn $$ [] %a %p h
    iintro !> %x %p' h
    unfold F
    iintro %q hc
    iapply (sim_gen_expr_unfold x π q).mpr
    unfold sim_gen_expr_pre
    iintro %σ %K %hf hs
    ihave h := h $$ %σ %K %hf hs
    iapply sim_gen_wand_strong $$ h
    simp only [ds_handler_lift]
    iintro %κ %z (⟨%b,%hk,%hb,hs,hp⟩|h)
    · imod hc $$ %b hp with hq
      imodintro
      ileft
      iexists b
      iframe
      isplit
      · ipureintro
        exact hk
      · ipureintro
        exact hb
    · imodintro
      iright
      iintro hz
      imod h $$ hz with ⟨%y,%b,%hb,hs,hy,h⟩
      iexists y,b
      iframe
      isplit
      · ipureintro
        exact hb
      iapply h $$ %q hc
  unfold F
  iapply hgen $$ %Ψ h %Φ hw

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_wand]
theorem sim_gen_expr_wand (a : Λ.mexpr) (π : Handler) (Φ Ψ : Post) :
    ⊢ WP a @ π {{ Ψ }} -∗ (∀ b, Ψ b -∗ Φ b) -∗ WP a @ π {{ Φ }} := by
  iintro h hw
  iapply sim_gen_expr_wand_strong $$ h
  iintro %b h
  imodintro
  iapply hw $$ %b h

private theorem lift_apply (f : Option EV → Λ.mtrans.m_state → IProp GF) :
    (ds_handler_lift (m := Λ.mtrans) ts f).ds_handle = f := rfl

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_bind]
theorem sim_gen_expr_bind (K : Λ.mectx) (a : Λ.mexpr) (π : Handler) (Φ : Post) :
    ⊢ WP a @ π {{ b, WP (Λ.mfill K b) @ π {{ Φ }} }} -∗ WP (Λ.mfill K a) @ π {{ Φ }} := by
  let F (x : Λ.mexpr) (p : Post) :=
    iprop(∀ q : (Post), (∀ b, p b -∗ WP (Λ.mfill K b) @ π {{ q }}) -∗ WP (Λ.mfill K x) @ π {{ q }})
  have hn : NonExpansive₂ F := by
    constructor
    intro n x y e p p' hp
    obtain rfl := show x = y from e
    exact BI.forall_ne fun _ => BI.wand_ne.ne
      (BI.forall_ne fun b => BI.wand_ne.ne (hp b) .rfl) .rfl
  iintro h
  ihave hgen : (∀ p, WP a @ π {{ p }} -∗ F a p) $$ []
  · iintro %p h
    iapply sim_gen_expr_ind π F hn $$ [] %a %p h
    iintro !> %x %p' h
    unfold F
    iintro %q hc
    iapply (sim_gen_expr_unfold (Λ.mfill K x) π q).mpr
    unfold sim_gen_expr_pre
    iintro %σ %L %hf hs
    rw [Λ.mfill_comp] at hf
    iapply sim_gen_bind
    ihave h := h $$ %σ %(Λ.mcomp_ectx L K) %hf hs
    iapply sim_gen_wand $$ h
    simp only [lift_apply]
    iintro %κ %z (⟨%b,%hk,%hb,hs,hp⟩|h)
    · iright
      ihave hc := hc $$ %b hp
      ihave hc := (sim_gen_expr_unfold (Λ.mfill K b) π q).mp $$ hc
      unfold sim_gen_expr_pre
      isplit
      · ipureintro
        exact hk
      iapply hc $$ %z %L %((Λ.mfill_comp z L K b).mpr hb) hs
    · ileft
      iright
      iintro hz
      imod h $$ hz with ⟨%y,%b,%hb,hs,hy,h⟩
      iexists y,(Λ.mfill K b)
      iframe
      isplit
      · ipureintro
        exact (Λ.mfill_comp y L K b).mpr hb
      iapply h $$ %q hc
  unfold F
  iapply hgen $$ %_ h %Φ
  iintro %b h
  iexact h

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_bind0]
theorem sim_gen_expr_bind0 (a : Λ.mexpr) (π : Handler) (Φ : Post) :
    ⊢ WP a @ π {{ b, WP b @ π {{ Φ }} }} -∗ WP a @ π {{ Φ }} := by
  let F (x : Λ.mexpr) (p : Post) :=
    iprop(∀ q : (Post), (∀ b, p b -∗ WP b @ π {{ q }}) -∗ WP x @ π {{ q }})
  have hn : NonExpansive₂ F := by
    constructor
    intro n x y e p p' hp
    obtain rfl := show x = y from e
    exact BI.forall_ne fun _ => BI.wand_ne.ne
      (BI.forall_ne fun b => BI.wand_ne.ne (hp b) .rfl) .rfl
  iintro h
  ihave hgen : (∀ p, WP a @ π {{ p }} -∗ F a p) $$ []
  · iintro %p h
    iapply sim_gen_expr_ind π F hn $$ [] %a %p h
    iintro !> %x %p' h
    unfold F
    iintro %q hc
    iapply (sim_gen_expr_unfold x π q).mpr
    unfold sim_gen_expr_pre
    iintro %σ %L %hf hs
    iapply sim_gen_bind
    ihave h := h $$ %σ %L %hf hs
    iapply sim_gen_wand $$ h
    simp only [lift_apply]
    iintro %κ %z (⟨%b,%hk,%hb,hs,hp⟩|h)
    · iright
      ihave hc := hc $$ %b hp
      ihave hc := (sim_gen_expr_unfold b π q).mp $$ hc
      unfold sim_gen_expr_pre
      isplit
      · ipureintro
        exact hk
      iapply hc $$ %z %L %hb hs
    · ileft
      iright
      iintro hz
      imod h $$ hz with ⟨%y,%b,%hb,hs,hy,h⟩
      iexists y,b
      iframe
      isplit
      · ipureintro
        exact hb
      iapply h $$ %q hc
  unfold F
  iapply hgen $$ %_ h %Φ
  iintro %b h
  iexact h

@[rocq_alias dimsum.core.iris.expr.sim_post]
def sim_post (K : Λ.mectx) (π : Handler) (a : Λ.mexpr) : IProp GF :=
  iprop(∀ σ, ⌜Λ.mexpr_rel σ a K⌝ -∗ π.ds_handler_name ⤳ - -∗ Λ.mstate_interp σ -∗ σ ≈≈> π)

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_elim]
theorem sim_gen_expr_elim (K : Λ.mectx) (a : Λ.mexpr) (π : Handler) (σ : Λ.mtrans.m_state)
    (hf : Λ.mexpr_rel σ a K) :
    ⊢ π.ds_handler_name ⤳ - -∗ Λ.mstate_interp σ -∗
      WP a @ π {{ sim_post K π }} -∗ σ ≈≈> π := by
  let F (x : Λ.mexpr) (p : Post) :=
    iprop(∀ z, ⌜Λ.mexpr_rel z x K⌝ -∗ π.ds_handler_name ⤳ - -∗ Λ.mstate_interp z -∗
      (∀ y, p y -∗ sim_post K π y) -∗ z ≈≈> π)
  have hn : NonExpansive₂ F := by
    constructor
    intro n x y e p p' hp
    obtain rfl := show x = y from e
    exact BI.forall_ne fun _ => BI.wand_ne.ne .rfl (BI.wand_ne.ne .rfl
      (BI.wand_ne.ne .rfl (BI.wand_ne.ne
        (BI.forall_ne fun b => BI.wand_ne.ne (hp b) .rfl) .rfl)))
  iintro hv hs h
  ihave hgen : (∀ x p, WP x @ π {{ p }} -∗ F x p) $$ []
  · iintro %x %p h
    iapply sim_gen_expr_ind π F hn $$ [] %x %p h
    iintro !> %b %q h
    unfold F
    iintro %z %hb hv hs hc
    unfold sim_gen_expr_pre
    ihave h := h $$ %z %K %hb hs
    iapply sim_gen_bind
    iapply sim_gen_wand_strong $$ h
    simp only [lift_apply]
    iintro %κ %z' (⟨%b',%hk,%hb',hs,hp⟩|h)
    · imodintro
      iright
      isplit
      · ipureintro
        exact hk
      unfold sim_post
      iapply hc $$ %b' hp %z' %hb' hv hs
    · imod mstate_var_split π.ds_handler_name z' $$ hv with ⟨hv,hv'⟩
      imodintro
      ileft
      ihave h := h $$ hv
      iapply switch_mod_elim $$ hv' h
      iintro %w hw ⟨%y,%b',%hb',hs,hy,h⟩
      icases mstate_var_merge $$ hw hy with ⟨%he,hv⟩
      subst w
      iapply h $$ %y %hb' hv hs hc
  unfold F
  iapply hgen $$ %a %_ h %σ %hf hv hs
  iintro %b h
  iexact h

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_ctx]
theorem sim_gen_expr_ctx (a : Λ.mexpr) (π : Handler) (Φ : Post) :
    ⊢ (ord_later_ctx -∗ WP a @ π {{ Φ }}) -∗ WP a @ π {{ Φ }} := by
  rw [(sim_gen_expr_unfold a π Φ).to_eq]
  unfold sim_gen_expr_pre
  iintro h %σ %K %he hs
  iapply sim_gen_ctx
  iintro hc
  iapply h $$ hc %σ %K %he hs

@[rocq_alias dimsum.core.iris.expr.fupd_sim_gen_expr]
theorem fupd_sim_gen_expr (a : Λ.mexpr) (π : Handler) (Φ : Post) :
    ⊢ (|={∅}=> WP a @ π {{ Φ }}) -∗ WP a @ π {{ Φ }} := by
  rw [(sim_gen_expr_unfold a π Φ).to_eq]
  unfold sim_gen_expr_pre
  iintro h %σ %K %he hs
  iapply fupd_sim_gen
  imod h with h
  imodintro
  iapply h $$ %σ %K %he hs

@[rocq_alias dimsum.core.iris.expr.bupd_sim_gen_expr]
theorem bupd_sim_gen_expr (a : Λ.mexpr) (π : Handler) (Φ : Post) :
    ⊢ (|==> WP a @ π {{ Φ }}) -∗ WP a @ π {{ Φ }} := by
  iintro h
  iapply fupd_sim_gen_expr
  imod h with h
  imodintro
  iexact h

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_bupd]
theorem sim_gen_expr_bupd (a : Λ.mexpr) (π : Handler) (Φ : Post) :
    ⊢ WP a @ π {{ b, |==> Φ b }} -∗ WP a @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_expr_wand_strong $$ h
  iintro %b h
  imod h with h
  imodintro
  iexact h

@[rocq_alias dimsum.core.iris.expr.elim_modal_fupd_sim_gen_expr]
instance elim_modal_fupd_sim_gen_expr p io (P : IProp GF) (a : Λ.mexpr) (π : Handler) (Φ : Post) :
    ElimModal True p io false iprop(|={∅}=> P) P (WP a @ π {{ Φ }}) (WP a @ π {{ Φ }}) where
  elim_modal _ := by
    refine (sep_mono_left intuitionisticallyIf_elim).trans ?_
    iintro ⟨hp,ht⟩
    iapply fupd_sim_gen_expr
    imod hp with hp
    imodintro
    iapply ht $$ hp

@[rocq_alias dimsum.core.iris.expr.elim_modal_bupd_sim_gen_expr]
instance elim_modal_bupd_sim_gen_expr p io (P : IProp GF) (a : Λ.mexpr) (π : Handler) (Φ : Post) :
    ElimModal True p io false iprop(|==> P) P (WP a @ π {{ Φ }}) (WP a @ π {{ Φ }}) where
  elim_modal _ := by
    refine (sep_mono_left intuitionisticallyIf_elim).trans ?_
    iintro ⟨hp,ht⟩
    iapply fupd_sim_gen_expr
    imod hp with hp
    imodintro
    iapply ht $$ hp

@[rocq_alias dimsum.core.iris.expr.is_except_0_fupd_sim_gen_expr]
instance is_except_0_fupd_sim_gen_expr (a : Λ.mexpr) (π : Handler) (Φ : Post) :
    IsExcept0 (WP a @ π {{ Φ }}) where
  is_except0 := by
    iintro h
    iapply fupd_sim_gen_expr
    iapply BIFUpdate.except0
    iapply except0_mono fupd_intro $$ h

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_stop]
theorem sim_gen_expr_stop (a : Λ.mexpr) (π : Handler) (Φ : Post) :
    ⊢ Φ a -∗ WP a @ π {{ Φ }} := by
  iintro h
  iapply (sim_gen_expr_unfold a π Φ).mpr
  unfold sim_gen_expr_pre
  iintro %σ %K %he hs
  iapply sim_gen_stop
  simp only [lift_apply]
  ileft
  iexists a
  iframe
  ipureintro
  exact he

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_steps_None]
theorem sim_gen_expr_steps_None (a : Λ.mexpr) (π : Handler) (Φ : Post) :
    ⊢ (∀ σ K, ⌜Λ.mexpr_rel σ a K⌝ -∗ Λ.mstate_interp σ -∗
      σ ≈≈> ⇑{ts,Λ.mtrans} (fun κ x => iprop(∃ b, ⌜κ = none⌝ ∗ ⌜Λ.mexpr_rel x b K⌝ ∗
        Λ.mstate_interp x ∗ WP b @ π {{ Φ }}))) -∗ WP a @ π {{ Φ }} := by
  iintro h
  iapply (sim_gen_expr_unfold a π Φ).mpr
  unfold sim_gen_expr_pre
  iintro %σ %K %he hs
  iapply sim_gen_bind
  ihave h := h $$ %σ %K %he hs
  iapply sim_gen_wand $$ h
  simp only [lift_apply]
  iintro %κ %x ⟨%b,%hk,%hb,hs,h⟩
  iright
  isplit
  · ipureintro
    exact hk
  ihave h := (sim_gen_expr_unfold b π Φ).mp $$ h
  unfold sim_gen_expr_pre
  iapply h $$ %x %K %hb hs

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_steps]
theorem sim_gen_expr_steps (a : Λ.mexpr) (π : Handler) (Φ : Post) :
    ⊢ (∀ σ K, ⌜Λ.mexpr_rel σ a K⌝ -∗ Λ.mstate_interp σ -∗
      σ ≈≈> ⇑{ts,Λ.mtrans} (fun κ x => iprop(π.ds_handler_name ⤳ x ~[κ @ π]~>
        (∃ y b, ⌜Λ.mexpr_rel y b K⌝ ∗ Λ.mstate_interp y ∗ π.ds_handler_name ⤳ y ∗
          WP b @ π {{ Φ }})))) -∗ WP a @ π {{ Φ }} := by
  iintro h
  iapply (sim_gen_expr_unfold a π Φ).mpr
  unfold sim_gen_expr_pre
  iintro %σ %K %he hs
  ihave h := h $$ %σ %K %he hs
  iapply sim_gen_wand $$ h
  simp only [lift_apply]
  iintro %κ %x h
  iright
  iexact h

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_None_strong]
theorem sim_gen_expr_None_strong (a : Λ.mexpr) (π : Handler) (Φ : Post) :
    ⊢ (∀ σ K, ⌜Λ.mexpr_rel σ a K⌝ -∗ Λ.mstate_interp σ -∗
      π.ds_handler_name ⤳ σ ~[- @ π]~>
        (∃ y b, ⌜Λ.mexpr_rel y b K⌝ ∗ Λ.mstate_interp y ∗ π.ds_handler_name ⤳ y ∗
          WP b @ π {{ Φ }})) -∗ WP a @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_expr_steps
  iintro %σ %K %he hs
  iapply sim_gen_stop
  simp only [lift_apply]
  iintro hv
  iapply h $$ %σ %K %he hs hv

@[rocq_alias dimsum.core.iris.expr.sim_gen_expr_None]
theorem sim_gen_expr_None (a : Λ.mexpr) (π : Handler) (Φ : Post) :
    ⊢ (|~[- @ π]~> WP a @ π {{ Φ }}) -∗ WP a @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_expr_None_strong
  iintro %σ %K %he hs hv
  imod h with h
  iexists σ,a
  iframe
  ipureintro
  exact he

@[rocq_alias dimsum.core.iris.expr.elim_modal_switch_mod_all_None_sim_gen_expr]
instance elim_modal_switch_mod_all_None_sim_gen_expr (a : Λ.mexpr) (π : Handler) (Φ : Post) io
    (P : IProp GF) :
    ElimModal True false io false (|~[- @ π]~> P) P (WP a @ π {{ Φ }}) (WP a @ π {{ Φ }}) where
  elim_modal _ := by
    simp only [intuitionisticallyIf_false']
    iintro ⟨hp,ht⟩
    iapply sim_gen_expr_None
    imod hp with hp
    iapply ht $$ hp

end expr

attribute [irreducible] sim_gen_expr

end DimSum
