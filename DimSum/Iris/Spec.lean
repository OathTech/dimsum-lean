/-
DimSum, dimsum/iris/spec.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.SpecMod
public import DimSum.Iris.Sim
public import DimSum.Iris.Expr

/-! Hotpot expression rules for the specification language. -/

@[expose] public section

namespace DimSum

noncomputable section HotpotSpec

open Iris Iris.BI Iris.OFE Iris.ProofMode IrisAdapter
open scoped Hotpot
local stepindex Nat
universe b e r u

namespace Hotpot

@[rocq_alias dimsum.core.iris.spec.spec_inhabited]
instance spec_inhabited (EV : Type e) (S : Type b) (R : Type r) :
    Inhabited (spec EV S R) := ⟨TUb⟩

scoped instance spec_trans_inhabited (EV : Type e) (S : Type b) [Inhabited S] :
    Inhabited (spec_trans EV S).m_state := inferInstanceAs (Inhabited (SpecState EV S))

end Hotpot

@[rocq_alias dimsum.core.iris.spec.specGS]
class SpecGS (S : Type b) where
  spec_state_name : MName S

attribute [rocq_alias dimsum.core.iris.spec.SpecGS] SpecGS.mk
attribute [rocq_alias dimsum.core.iris.spec.spec_state_name] SpecGS.spec_state_name
export SpecGS (spec_state_name)

def MName.up {S : Type b} (γ : MName S) : MName (ULift.{u} S) := ⟨γ.mname_gname⟩

@[rocq_alias dimsum.core.iris.spec.spec_state]
def spec_state {GF : BundledGFunctors.{(max b u)+1,(max b u)+1,(max b u)+1}}
    {S : Type b} [SpecGS S] [MStateG GF] (s : S) : IProp GF :=
  mstate_var (MName.up (spec_state_name (S := S))) (ULift.up s : ULift.{u} S)

variable {GF : BundledGFunctors.{(max (b+1) e)+1,(max (b+1) e)+1,(max (b+1) e)+1}}

@[instance_reducible, rocq_alias dimsum.core.iris.spec.spec_mod_lang]
def spec_mod_lang (EV : Type e) (S : Type b) [MStateG GF] [SpecGS S] : ModLang EV GF where
  mexpr := spec EV S void
  mectx := Unit
  mfill _ := id
  mcomp_ectx _ _ := ()
  mtrans := spec_trans EV S
  mexpr_rel σ t _ := σ.1 ≈ t
  mstate_interp σ := spec_state.{b,max (b+1) e} σ.2
  mfill_comp _ _ _ _ := Iff.rfl

variable [DimsumGS GF] {EV : Type e} {S : Type b} [SpecGS S] {ts : TgtSrc} {R : Type r}
local bi (IProp GF)
local notation "SpecLang" => spec_mod_lang (GF := GF) EV S
local notation "Handler" => DSHandler (GF := GF) true ts (mtrans SpecLang)
local notation "Post" => spec EV S void → IProp GF

@[rocq_alias dimsum.core.iris.spec.sim_gen_expr_spec_proper]
theorem sim_gen_expr_spec_proper (π : Handler) {x y : spec EV S void} (he : x ≈ y)
    {Φ Ψ : Post} (hp : Φ = Ψ) : WP x @ π {{ Φ }} ⊣⊢ WP y @ π {{ Ψ }} := by
  subst Ψ
  rw [(sim_gen_expr_unfold x π Φ).to_eq,(sim_gen_expr_unfold y π Φ).to_eq]
  unfold sim_gen_expr_pre
  have h : ∀ σ K, (SpecLang).mexpr_rel σ x K = (SpecLang).mexpr_rel σ y K := by
    intro σ _
    exact propext (spec_equiv_rewrite (P := fun z => σ.1 ≈ z) he
      fun _ _ hab => ⟨fun h => spec_equiv_equiv.trans h hab,
        fun h => spec_equiv_equiv.trans h (spec_equiv_equiv.symm hab)⟩)
  simp only [h]
  exact .rfl

/-- Reassociate a specification under a fixed Hotpot handler. -/
theorem sim_gen_spec_bind_bind {T : Type u} (π : Handler) {x : spec EV S R}
    {f : R → spec EV S T} {k : T → spec EV S void} {Φ : Post} :
    WP (Spec.bind x (fun a => Spec.bind (f a) k)) @ π {{ Φ }} ⊢
      WP (Spec.bind (Spec.bind x f) k) @ π {{ Φ }} :=
  (sim_gen_expr_spec_proper π (bind_bind x f k) rfl).mpr

theorem sim_gen_spec_bind_ret (π : Handler) {a : R} {k : R → spec EV S void} {Φ : Post} :
    WP (k a) @ π {{ Φ }} ⊢ WP (Spec.bind (TRet a) k) @ π {{ Φ }} :=
  (sim_gen_expr_spec_proper π (bind_ret_l a k) rfl).mpr

@[rocq_alias dimsum.core.iris.spec.sim_gen_TVis_strong]
theorem sim_gen_TVis_strong (k : Unit → spec EV S void) (π : Handler) (Φ : Post) (e : EV) :
    ⊢ (∀ σ : SpecState EV S, ⌜σ.1 ≈ k ()⌝ -∗ spec_state.{b,max (b+1) e} σ.2 -∗
      ▷ₒ? ts (π.ds_handler_name ⤳ σ ~[(some e) @ π]~> (∃ σ' : SpecState EV S, ∃ t : spec EV S void,
        ⌜σ'.1 ≈ t⌝ ∗ spec_state.{b,max (b+1) e} σ'.2 ∗ π.ds_handler_name ⤳ σ' ∗ WP t @ π {{ Φ }}))) -∗
    WP (Spec.bind (TVis e) k) @ π {{ Φ }} := by
  rw [(sim_gen_expr_spec_proper π (spec_bind_vis e k) (Φ := Φ) rfl).to_eq]
  iintro h
  iapply sim_gen_expr_steps
  iintro %σ %K %he hs
  rcases σ with ⟨t,s⟩
  change t ≈ SVis e (k ()) at he
  iapply sim_gen_step_end
  iapply ts_step_dem (m := spec_trans EV S) (fun σ => σ.1 ≈ k () ∧ σ.2 = s) ts
    (t,s) (some e) _ _ (SVisS t (k ()) s e he)
    (by rintro _ rfl; exact ⟨spec_equiv_equiv.refl _,rfl⟩)
    (by
      intro κ P h'
      have hv := spec_step_mono _ (SVis e (k ()),s) _ _ h' he rfl
      obtain ⟨u,rfl,hu,hp⟩ := spec_step_inv_Vis hv
      exact ⟨_,rfl,⟨spec_equiv_equiv.symm hu,rfl⟩,hp⟩)
  iintro %σ' %hp
  rcases σ' with ⟨u,s'⟩
  obtain ⟨hu,hs'⟩ := hp
  change s' = s at hs'
  subst s'
  imod h $$ %(u,s) %hu hs with h
  imodintro
  simp only [ds_handler_lift]
  iexact h

@[rocq_alias dimsum.core.iris.spec.sim_gen_TVis]
theorem sim_gen_TVis (k : Unit → spec EV S void) (π : Handler) (Φ : Post) (e : EV) :
    ⊢ (▷ₒ? ts (|~[(some e) @ π]~> WP (k ()) @ π {{ Φ }})) -∗
    WP (Spec.bind (TVis e) k) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_TVis_strong
  iintro %σ %he hs
  imod h with h
  iintro hv
  imod h with h
  iexists σ,k ()
  iframe
  ipureintro
  exact he

@[rocq_alias dimsum.core.iris.spec.sim_gen_TGet]
theorem sim_gen_TGet (k : S → spec EV S void) (π : Handler) (Φ : Post) (s : S) :
    ⊢ (spec_state.{b,max (b+1) e} s ∧ ▷ₒ? ts WP (k s) @ π {{ Φ }}) -∗ WP (Spec.bind TGet k) @ π {{ Φ }} := by
  rw [(sim_gen_expr_spec_proper π (spec_bind_get k) (Φ := Φ) rfl).to_eq]
  iintro h
  iapply sim_gen_expr_steps_None
  iintro %σ %K %ht hs
  rcases σ with ⟨t,s'⟩
  change t ≈ SGet k at ht
  ihave %he : ⌜s' = s⌝ $$ [h hs]
  · icases h with ⟨h,-⟩
    simp only [spec_mod_lang,spec_state]
    icases mstate_var_merge $$ hs h with ⟨%he,-⟩
    ipureintro
    exact congrArg ULift.down he
  subst s'
  iapply sim_gen_step
  iapply ts_step_dem (m := spec_trans EV S) (fun σ => σ.1 ≈ k s ∧ σ.2 = s) ts
    (t,s) none _ _ (SGetS t k s ht)
    (by rintro _ rfl; exact ⟨spec_equiv_equiv.refl _,rfl⟩)
    (by
      intro κ P h'
      have hv := spec_step_mono _ (SGet k,s) _ _ h' ht rfl
      obtain ⟨rfl,u,hu,hp⟩ := spec_step_inv_Get hv
      exact ⟨_,rfl,⟨spec_equiv_equiv.symm hu,rfl⟩,hp⟩)
  iintro %σ' %hp
  rcases σ' with ⟨u,s'⟩
  obtain ⟨hu,hs'⟩ := hp
  change s' = s at hs'
  subst s'
  icases h with ⟨-,h⟩
  imod h with h
  imodintro
  iright
  isplit
  · ipureintro; rfl
  iapply sim_gen_stop
  simp only [ds_handler_lift]
  iexists u
  iframe
  isplit
  · ipureintro; exact spec_equiv_equiv.refl _
  iapply (sim_gen_expr_spec_proper π hu rfl).mpr $$ h

@[rocq_alias dimsum.core.iris.spec.sim_gen_TPut]
theorem sim_gen_TPut (k : Unit → spec EV S void) (π : Handler) (Φ : Post) (s s' : S) :
    ⊢ spec_state.{b,max (b+1) e} s -∗ (spec_state.{b,max (b+1) e} s' -∗ ▷ₒ? ts WP (k ()) @ π {{ Φ }}) -∗
      WP (Spec.bind (TPut s') k) @ π {{ Φ }} := by
  rw [(sim_gen_expr_spec_proper π (spec_bind_put s' k) (Φ := Φ) rfl).to_eq]
  iintro hv h
  iapply sim_gen_expr_steps_None
  iintro %σ %K %ht hs
  rcases σ with ⟨t,z⟩
  change t ≈ SPut s' (k ()) at ht
  have hi : ∀ σ, (SpecLang).mstate_interp σ = spec_state.{b,max (b+1) e} σ.2 := fun _ => rfl
  simp only [hi,spec_state]
  icases mstate_var_merge $$ hs hv with ⟨%he,hs⟩
  have hz : z = s := congrArg ULift.down he
  subst z
  imod mstate_var_split _ (ULift.up s' : ULift.{max (b+1) e} S) $$ hs with ⟨hs,hv⟩
  iapply sim_gen_step
  iapply ts_step_dem (m := spec_trans EV S) (fun σ => σ.1 ≈ k () ∧ σ.2 = s') ts
    (t,s) none _ _ (SPutS t (k ()) s s' ht)
    (by rintro _ rfl; exact ⟨spec_equiv_equiv.refl _,rfl⟩)
    (by
      intro κ P h'
      have hp := spec_step_mono _ (SPut s' (k ()),s) _ _ h' ht rfl
      obtain ⟨rfl,u,hu,hq⟩ := spec_step_inv_Put hp
      exact ⟨_,rfl,⟨spec_equiv_equiv.symm hu,rfl⟩,hq⟩)
  iintro %σ' %hp
  rcases σ' with ⟨u,z⟩
  obtain ⟨hu,hz⟩ := hp
  change z = s' at hz
  subst z
  imod h $$ hv with h
  imodintro
  iright
  isplit
  · ipureintro; rfl
  iapply sim_gen_stop
  simp only [ds_handler_lift]
  iexists u
  iframe
  isplit
  · ipureintro; exact spec_equiv_equiv.refl _
  iapply (sim_gen_expr_spec_proper π hu rfl).mpr $$ h

local notation "Target" => DSHandler (GF := GF) true Tgt (mtrans SpecLang)
local notation "Source" => DSHandler (GF := GF) true Src (mtrans SpecLang)

@[rocq_alias dimsum.core.iris.spec.sim_tgt_SAll]
theorem sim_tgt_SAll {X : Type} (x : X) (k : X → spec EV S void) (π : Target) (Φ : Post) :
    ⊢ (▷ₒ TGT (k x) @ π {{ Φ }}) -∗ TGT (SAll k) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_expr_steps_None
  iintro %σ %K %ht hs
  rcases σ with ⟨t,s⟩
  change t ≈ SAll k at ht
  iapply sim_gen_step
  simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  iintro %κ %Q %hq
  have hv := spec_step_mono _ (SAll k,s) _ _ hq ht rfl
  obtain ⟨rfl,hq'⟩ := spec_step_inv_All hv
  obtain ⟨u,hu,hy⟩ := hq' x
  imodintro
  iexists (u,s)
  isplit
  · ipureintro; exact hy
  imod h with h
  imodintro
  iright
  isplit
  · ipureintro; rfl
  iapply sim_gen_stop
  simp only [ds_handler_lift]
  iexists u
  iframe
  isplit
  · ipureintro; exact spec_equiv_equiv.refl _
  iapply (sim_gen_expr_spec_proper π hu rfl).mp $$ h

@[rocq_alias dimsum.core.iris.spec.sim_src_SAll]
theorem sim_src_SAll {X : Type} (k : X → spec EV S void) (π : Source) (Φ : Post) :
    ⊢ (∀ x, SRC (k x) @ π {{ Φ }}) -∗ SRC (SAll k) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_expr_steps_None
  iintro %σ %K %ht hs
  rcases σ with ⟨t,s⟩
  change t ≈ SAll k at ht
  iapply sim_gen_step
  simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  iexists none,(fun σ : SpecState EV S => ∃ x, σ = (k x,s))
  isplit
  · ipureintro; exact SAllS t k s ht
  imodintro
  iintro %y %hy
  obtain ⟨x,rfl⟩ := hy
  imodintro
  iright
  isplit
  · ipureintro; rfl
  iapply sim_gen_stop
  simp only [ds_handler_lift]
  iexists k x
  iframe
  isplit
  · ipureintro; exact spec_equiv_equiv.refl _
  iapply h $$ %x

@[rocq_alias dimsum.core.iris.spec.sim_tgt_SExist]
theorem sim_tgt_SExist {X : Type} (k : X → spec EV S void) (π : Target) (Φ : Post) :
    ⊢ (∀ x, ▷ₒ TGT (k x) @ π {{ Φ }}) -∗ TGT (SExist k) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_expr_steps_None
  iintro %σ %K %ht hs
  rcases σ with ⟨t,s⟩
  change t ≈ SExist k at ht
  iapply sim_gen_step
  simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  iintro %κ %Q %hq
  have hv := spec_step_mono _ (SExist k,s) _ _ hq ht rfl
  obtain ⟨rfl,x,u,hu,hy⟩ := spec_step_inv_Exist hv
  imodintro
  iexists (u,s)
  isplit
  · ipureintro; exact hy
  imod h $$ %x with h
  imodintro
  iright
  isplit
  · ipureintro; rfl
  iapply sim_gen_stop
  simp only [ds_handler_lift]
  iexists u
  iframe
  isplit
  · ipureintro; exact spec_equiv_equiv.refl _
  iapply (sim_gen_expr_spec_proper π hu rfl).mp $$ h

@[rocq_alias dimsum.core.iris.spec.sim_src_SExist]
theorem sim_src_SExist {X : Type} (x : X) (k : X → spec EV S void) (π : Source) (Φ : Post) :
    ⊢ SRC (k x) @ π {{ Φ }} -∗ SRC (SExist k) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_expr_steps_None
  iintro %σ %K %ht hs
  rcases σ with ⟨t,s⟩
  change t ≈ SExist k at ht
  iapply sim_gen_step
  simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  iexists none,(fun σ : SpecState EV S => σ = (k x,s))
  isplit
  · ipureintro; exact SExS t k s x ht
  imodintro
  iintro %y %hy
  subst y
  imodintro
  iright
  isplit
  · ipureintro; rfl
  iapply sim_gen_stop
  simp only [ds_handler_lift]
  iexists k x
  iframe
  ipureintro
  exact spec_equiv_equiv.refl _

@[rocq_alias dimsum.core.iris.spec.sim_tgt_TAll]
theorem sim_tgt_TAll {X : Type} (x : X) (k : X → spec EV S void) (π : Target) (Φ : Post) :
    ⊢ (▷ₒ TGT (k x) @ π {{ Φ }}) -∗ TGT (Spec.bind (TAll X) k) @ π {{ Φ }} := by
  rw [(sim_gen_expr_spec_proper π (spec_bind_all k) (Φ := Φ) rfl).to_eq]
  exact sim_tgt_SAll x k π Φ

@[rocq_alias dimsum.core.iris.spec.sim_src_TAll]
theorem sim_src_TAll {X : Type} (k : X → spec EV S void) (π : Source) (Φ : Post) :
    ⊢ (∀ x, SRC (k x) @ π {{ Φ }}) -∗ SRC (Spec.bind (TAll X) k) @ π {{ Φ }} := by
  rw [(sim_gen_expr_spec_proper π (spec_bind_all k) (Φ := Φ) rfl).to_eq]
  exact sim_src_SAll k π Φ

@[rocq_alias dimsum.core.iris.spec.sim_tgt_TExist]
theorem sim_tgt_TExist {X : Type} (k : X → spec EV S void) (π : Target) (Φ : Post) :
    ⊢ (∀ x, ▷ₒ TGT (k x) @ π {{ Φ }}) -∗ TGT (Spec.bind (TExist X) k) @ π {{ Φ }} := by
  rw [(sim_gen_expr_spec_proper π (spec_bind_exist k) (Φ := Φ) rfl).to_eq]
  exact sim_tgt_SExist k π Φ

@[rocq_alias dimsum.core.iris.spec.sim_src_TExist]
theorem sim_src_TExist {X : Type} (x : X) (k : X → spec EV S void) (π : Source) (Φ : Post) :
    ⊢ SRC (k x) @ π {{ Φ }} -∗ SRC (Spec.bind (TExist X) k) @ π {{ Φ }} := by
  rw [(sim_gen_expr_spec_proper π (spec_bind_exist k) (Φ := Φ) rfl).to_eq]
  exact sim_src_SExist x k π Φ

@[rocq_alias dimsum.core.iris.spec.sim_tgt_TNb]
theorem sim_tgt_TNb (T : Type r) (k : T → spec EV S void) (π : Target) (Φ : Post) :
    ⊢ TGT (Spec.bind TNb k) @ π {{ Φ }} := by
  rw [(sim_gen_expr_spec_proper π (spec_bind_nb k) (Φ := Φ) rfl).to_eq,TNb]
  iapply sim_tgt_SExist
  iintro %x
  nomatch x

@[rocq_alias dimsum.core.iris.spec.sim_tgt_TNb_end]
theorem sim_tgt_TNb_end (π : Target) (Φ : Post) : ⊢ TGT TNb @ π {{ Φ }} := by
  rw [TNb]
  iapply sim_tgt_SExist
  iintro %x
  nomatch x

@[rocq_alias dimsum.core.iris.spec.sim_src_TUb]
theorem sim_src_TUb (T : Type r) (k : T → spec EV S void) (π : Source) (Φ : Post) :
    ⊢ SRC (Spec.bind TUb k) @ π {{ Φ }} := by
  rw [(sim_gen_expr_spec_proper π (spec_bind_ub k) (Φ := Φ) rfl).to_eq,TUb]
  iapply sim_src_SAll
  iintro %x
  nomatch x

@[rocq_alias dimsum.core.iris.spec.sim_src_TUb_end]
theorem sim_src_TUb_end (π : Source) (Φ : Post) : ⊢ SRC TUb @ π {{ Φ }} := by
  rw [TUb]
  iapply sim_src_SAll
  iintro %x
  nomatch x

@[rocq_alias dimsum.core.iris.spec.sim_tgt_TAssume]
theorem sim_tgt_TAssume (k : Unit → spec EV S void) (π : Target) (Φ : Post) (P : Prop)
    (hp : P) :
    ⊢ (▷ₒ TGT (k ()) @ π {{ Φ }}) -∗ TGT (Spec.bind (TAssume P) k) @ π {{ Φ }} := by
  rw [(sim_gen_expr_spec_proper π (spec_bind_assume P k) (Φ := Φ) rfl).to_eq]
  exact sim_tgt_SAll (PLift.up hp) (fun _ => k ()) π Φ

@[rocq_alias dimsum.core.iris.spec.sim_src_TAssume]
theorem sim_src_TAssume (k : Unit → spec EV S void) (π : Source) (Φ : Post) (P : Prop) :
    ⊢ (⌜P⌝ -∗ SRC (k ()) @ π {{ Φ }}) -∗ SRC (Spec.bind (TAssume P) k) @ π {{ Φ }} := by
  rw [(sim_gen_expr_spec_proper π (spec_bind_assume P k) (Φ := Φ) rfl).to_eq]
  iintro h
  iapply sim_src_SAll
  iintro %x
  iapply h $$ %x.down

@[rocq_alias dimsum.core.iris.spec.sim_tgt_TAssert]
theorem sim_tgt_TAssert (k : Unit → spec EV S void) (π : Target) (Φ : Post) (P : Prop) :
    ⊢ (⌜P⌝ -∗ ▷ₒ TGT (k ()) @ π {{ Φ }}) -∗ TGT (Spec.bind (TAssert P) k) @ π {{ Φ }} := by
  rw [(sim_gen_expr_spec_proper π (spec_bind_assert P k) (Φ := Φ) rfl).to_eq]
  iintro h
  iapply sim_tgt_SExist
  iintro %x
  iapply h $$ %x.down

@[rocq_alias dimsum.core.iris.spec.sim_src_TAssert]
theorem sim_src_TAssert (k : Unit → spec EV S void) (π : Source) (Φ : Post) (P : Prop)
    (hp : P) : ⊢ SRC (k ()) @ π {{ Φ }} -∗ SRC (Spec.bind (TAssert P) k) @ π {{ Φ }} := by
  rw [(sim_gen_expr_spec_proper π (spec_bind_assert P k) (Φ := Φ) rfl).to_eq]
  exact sim_src_SExist (PLift.up hp) (fun _ => k ()) π Φ

@[rocq_alias dimsum.core.iris.spec.sim_tgt_TAssumeOpt]
theorem sim_tgt_TAssumeOpt (o : Option R) (x : R) (k : R → spec EV S void) (π : Target)
    (Φ : Post) (he : o = some x) :
    ⊢ TGT (k x) @ π {{ Φ }} -∗ TGT (Spec.bind (TAssumeOpt o) k) @ π {{ Φ }} := by
  rw [he,TAssumeOpt,(sim_gen_expr_spec_proper π (spec_bind_sgo (SRetF x) k) (Φ := Φ) rfl).to_eq,
    Spec.bindBody]
  iintro h
  iexact h

@[rocq_alias dimsum.core.iris.spec.sim_src_TAssumeOpt]
theorem sim_src_TAssumeOpt (k : R → spec EV S void) (o : Option R) (π : Source) (Φ : Post) :
    ⊢ (∀ x, ⌜o = some x⌝ -∗ SRC (k x) @ π {{ Φ }}) -∗
      SRC (Spec.bind (TAssumeOpt o) k) @ π {{ Φ }} := by
  iintro h
  cases o with
  | some x =>
    rw [TAssumeOpt,(sim_gen_expr_spec_proper π (spec_bind_sgo (SRetF x) k) (Φ := Φ) rfl).to_eq,
      Spec.bindBody]
    iapply h $$ %x %rfl
  | none => rw [TAssumeOpt]; iapply sim_src_TUb R k π Φ

@[rocq_alias dimsum.core.iris.spec.sim_tgt_TAssertOpt]
theorem sim_tgt_TAssertOpt (o : Option R) (k : R → spec EV S void) (π : Target) (Φ : Post) :
    ⊢ (∀ x, ⌜o = some x⌝ -∗ TGT (k x) @ π {{ Φ }}) -∗
      TGT (Spec.bind (TAssertOpt o) k) @ π {{ Φ }} := by
  iintro h
  cases o with
  | some x =>
    rw [TAssertOpt,(sim_gen_expr_spec_proper π (spec_bind_sgo (SRetF x) k) (Φ := Φ) rfl).to_eq,
      Spec.bindBody]
    iapply h $$ %x %rfl
  | none => rw [TAssertOpt]; iapply sim_tgt_TNb R k π Φ

@[rocq_alias dimsum.core.iris.spec.sim_src_TAssertOpt]
theorem sim_src_TAssertOpt (o : Option R) (x : R) (k : R → spec EV S void) (π : Source)
    (Φ : Post) (he : o = some x) :
    ⊢ SRC (k x) @ π {{ Φ }} -∗ SRC (Spec.bind (TAssertOpt o) k) @ π {{ Φ }} := by
  rw [he,TAssertOpt,(sim_gen_expr_spec_proper π (spec_bind_sgo (SRetF x) k) (Φ := Φ) rfl).to_eq,
    Spec.bindBody]
  iintro h
  iexact h

end HotpotSpec

end DimSum
