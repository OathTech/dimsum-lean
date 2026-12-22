/-
DimSum, dimsum/iris/itree.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ITreeMod
public import DimSum.Iris.Sim
public import DimSum.Iris.Expr

/-! Hotpot expression rules for interpreted interaction trees. -/

@[expose] public section

namespace DimSum

noncomputable section HotpotITree

open Iris Iris.BI Iris.OFE Iris.ProofMode IrisAdapter ITree
open scoped Hotpot
local stepindex Nat
universe b e u v r w

namespace Hotpot

scoped instance itree_trans_inhabited (EV : Type e) (S : Type b) [Inhabited S] :
    Inhabited (itree_trans EV S).m_state := inferInstanceAs (Inhabited (ITreeState EV S))

end Hotpot

@[rocq_alias dimsum.core.iris.itree.itreeGS]
class ITreeGS (GF : BundledGFunctors.{u,u,u}) (EV : Type e) (S : Type b) (E : Type b → Type v) where
  itreegs_interp : E ~>₁ itree (moduleE EV S)
  itreegs_visibleE : visibleE EV -< E
  itreegs_choiceE : choiceE -< E
  itreegs_stateE : stateE S -< E
  itreegs_visible_interp (e : EV) :
    itreegs_interp _ (itreegs_visibleE.resum _ (EVisible e)) = visible e
  itreegs_demonic_interp (X : Type b) :
    itreegs_interp _ (itreegs_choiceE.resum _ (EDemonic X)) = demonic X
  itreegs_angelic_interp (X : Type b) :
    itreegs_interp _ (itreegs_choiceE.resum _ (EAngelic X)) = angelic X
  itreegs_get_state_interp :
    itreegs_interp _ (itreegs_stateE.resum _ EGetState) = get_state (S := S)
  itreegs_set_state_interp (s : S) :
    itreegs_interp _ (itreegs_stateE.resum _ (ESetState s)) = set_state s
  itree_state_interp : S → IProp GF

attribute [rocq_alias dimsum.core.iris.itree.ITreeGS] ITreeGS.mk
attribute [rocq_alias dimsum.core.iris.itree.itreegs_interp] ITreeGS.itreegs_interp
attribute [rocq_alias dimsum.core.iris.itree.itreegs_visibleE] ITreeGS.itreegs_visibleE
attribute [rocq_alias dimsum.core.iris.itree.itreegs_choiceE] ITreeGS.itreegs_choiceE
attribute [rocq_alias dimsum.core.iris.itree.itreegs_stateE] ITreeGS.itreegs_stateE
attribute [rocq_alias dimsum.core.iris.itree.itreegs_visible_interp] ITreeGS.itreegs_visible_interp
attribute [rocq_alias dimsum.core.iris.itree.itreegs_demonic_interp] ITreeGS.itreegs_demonic_interp
attribute [rocq_alias dimsum.core.iris.itree.itreegs_angelic_interp] ITreeGS.itreegs_angelic_interp
attribute [rocq_alias dimsum.core.iris.itree.itreegs_get_state_interp] ITreeGS.itreegs_get_state_interp
attribute [rocq_alias dimsum.core.iris.itree.itreegs_set_state_interp] ITreeGS.itreegs_set_state_interp
attribute [rocq_alias dimsum.core.iris.itree.itree_state_interp] ITreeGS.itree_state_interp
-- Use these projections after the structural injections from ReSum.
attribute [instance_reducible, instance 800] ITreeGS.itreegs_visibleE ITreeGS.itreegs_choiceE
  ITreeGS.itreegs_stateE
export ITreeGS (itreegs_interp itreegs_visibleE itreegs_choiceE itreegs_stateE itreegs_visible_interp
  itreegs_demonic_interp itreegs_angelic_interp itreegs_get_state_interp
  itreegs_set_state_interp itree_state_interp)

variable {GF : BundledGFunctors.{(max (b+1) e)+1,(max (b+1) e)+1,(max (b+1) e)+1}}

@[instance_reducible, rocq_alias dimsum.core.iris.itree.itree_mod_lang]
def itree_mod_lang {EV : Type e} {S : Type b} {E : Type b → Type v}
    (R : Type r) [gs : ITreeGS GF EV S E] : ModLang EV GF where
  mexpr := itree E R
  mectx := R → itree (moduleE EV S) void
  mfill _ := id
  mcomp_ectx t _ := t
  mtrans := itree_trans EV S
  mexpr_rel σ t K := σ.1 ≈ ↓ᵢ(ITree.bind (interp gs.itreegs_interp t) K)
  mstate_interp σ := gs.itree_state_interp σ.2
  mfill_comp _ _ _ _ := Iff.rfl

variable [DimsumGS GF] {EV : Type e} {S : Type b} {E : Type b → Type v}
  [gs : ITreeGS GF EV S E] {ts : TgtSrc} {R : Type r} {U : Type w}
local bi (IProp GF)
local notation "Lang" => itree_mod_lang (GF := GF) (EV := EV) (S := S) (E := E)
local notation "Handle" R:max => DSHandler (GF := GF) true ts (mtrans (Lang R))
local notation "Post" R:max => itree E R → IProp GF
local notation "Tree" => itree (moduleE EV S) void
local notation "Interp" => interp gs.itreegs_interp

namespace Hotpot

-- After sim_bind the expression and the handler may display different
-- return types. Match the handler on their common transition system so
-- ElimModal can infer the return type from the expression.
scoped instance (priority := low) elim_modal_switch_None_itree
    (π : DSHandler (GF := GF) true ts (itree_trans EV S))
    (a : itree E R) (Φ : Post R) io (P : IProp GF) :
    ElimModal True false io false (|~[- @ π]~> P) P
      (sim_gen_expr (Λ := Lang R) π a Φ) (sim_gen_expr (Λ := Lang R) π a Φ) :=
  elim_modal_switch_mod_all_None_sim_gen_expr (Λ := Lang R) a π Φ io P

end Hotpot

variable (ts R) in
@[rocq_alias dimsum.core.iris.itree.sim_gen_expr_itree_proper]
theorem sim_gen_expr_itree_proper (π : Handle R) {t t' : itree E R} (he : t ≅ t')
    {Φ Ψ : Post R} (hp : Φ = Ψ) : WP t @ π {{ Φ }} ⊣⊢ WP t' @ π {{ Ψ }} := by
  subst Ψ
  rw [(sim_gen_expr_unfold t π Φ).to_eq,(sim_gen_expr_unfold t' π Φ).to_eq]
  unfold sim_gen_expr_pre
  have hr : ∀ σ K, (Lang R).mexpr_rel σ t K = (Lang R).mexpr_rel σ t' K := by
    intro σ K
    rw [eq_itree_eq he]
  simp only [hr]
  exact .rfl

variable (ts R) in
@[rocq_alias dimsum.core.iris.itree.sim_gen_itree_norm]
theorem sim_gen_itree_norm (π : Handle R) (Φ : Post R) (t t' : itree E R)
    (ht : ITreeTStepEq true t t') : WP t' @ π {{ Φ }} ⊢ WP t @ π {{ Φ }} :=
  (sim_gen_expr_itree_proper ts R π ht.itree_tstep_eq_proof rfl).mpr

omit [DimsumGS GF] in
private theorem bind_rel (σ : ITreeState EV S) (t : itree E R) (K : R → itree E U)
    (L : U → Tree) :
    (Lang U).mexpr_rel σ (ITree.bind t K) L ↔
      (Lang R).mexpr_rel σ t (fun r => ITree.bind (Interp (K r)) L) := by
  change σ.1 ≈ ↓ᵢ(ITree.bind (Interp (ITree.bind t K)) L) ↔
    σ.1 ≈ ↓ᵢ(ITree.bind (Interp t) (fun r => ITree.bind (Interp (K r)) L))
  rw [interp_bind,ITree.bind_bind]

local instance : OFE (itree E R) := OFE.ofDiscrete _

variable (ts) in
@[rocq_alias dimsum.core.iris.itree.sim_gen_itree_bind]
theorem sim_gen_itree_bind (π : DSHandler (GF := GF) true ts (itree_trans EV S))
    (R : Type r) (U : Type w) (Φ : Post U) (t : itree E R) (K : R → itree E U) :
    ⊢ sim_gen_expr (Λ := Lang R) π t (fun t' =>
        sim_gen_expr (Λ := Lang U) π (ITree.bind t' K) Φ) -∗
      sim_gen_expr (Λ := Lang U) π (ITree.bind t K) Φ := by
  let F (x : itree E R) (p : Post R) :=
    iprop(∀ q : Post U,
      (∀ b, p b -∗ sim_gen_expr (Λ := Lang U) π (ITree.bind b K) q) -∗
      sim_gen_expr (Λ := Lang U) π (ITree.bind x K) q)
  have hn : NonExpansive₂ F := by
    constructor
    intro n x y e p p' hp
    obtain rfl := show x = y from e
    exact BI.forall_ne fun _ => BI.wand_ne.ne
      (BI.forall_ne fun b => BI.wand_ne.ne (hp b) .rfl) .rfl
  iintro h
  ihave hgen : (∀ p, sim_gen_expr (Λ := Lang R) π t p -∗ F t p) $$ []
  · iintro %p h
    iapply sim_gen_expr_ind (Λ := Lang R) π F hn $$ [] %t %p h
    iintro !> %x %p' h
    unfold F
    iintro %q hc
    iapply (sim_gen_expr_unfold (Λ := Lang U) (ITree.bind x K) π q).mpr
    unfold sim_gen_expr_pre
    iintro %σ %L %hf hs
    rw [bind_rel] at hf
    iapply sim_gen_bind
    ihave h := h $$ %σ %(fun r => ITree.bind (Interp (K r)) L) %hf hs
    iapply sim_gen_wand $$ h
    simp only [ds_handler_lift]
    iintro %κ %z (⟨%b,%hk,%hb,hs,hp⟩|h)
    · iright
      ihave hc := hc $$ %b hp
      ihave hc := (sim_gen_expr_unfold (Λ := Lang U) (ITree.bind b K) π q).mp $$ hc
      unfold sim_gen_expr_pre
      isplit
      · ipureintro
        exact hk
      ihave hc := hc $$ %z %L %((bind_rel z b K L).mpr hb) hs
      simp only [ds_handler_lift]
      iexact hc
    · ileft
      iright
      iintro hz
      imod h $$ hz with ⟨%y,%b,%hb,hs,hy,h⟩
      iexists y,(ITree.bind b K)
      iframe
      isplit
      · ipureintro
        exact (bind_rel y b K L).mpr hb
      iapply h $$ %q hc
  unfold F
  iapply hgen $$ %_ h %Φ
  iintro %b h
  iexact h

meta section
open Lean Meta Elab Tactic

/-- Preserve the interpreter and both return types, even under nested binds. -/
def applyITreeRule (norm : Bool) : TacticM Unit := withMainContext do
  evalTactic (← `(tactic| istart))
  let some ctx := parseIrisGoal? (← instantiateMVars (← getMainTarget))
    | throwError "expected a proof-mode goal"
  let some wp ← whnfUntil ctx.goal.consumeMData ``sim_gen_expr
    | throwError "expected an expression judgment"
  let a := wp.getAppArgs
  let some lang ← whnfUntil a[2]! ``itree_mod_lang
    | throwError "expected the interaction-tree language"
  let l := lang.getAppArgs
  let x := a[6]!.consumeMData.headBeta
  let pf ← if norm then do
    let y ← mkFreshExprMVar (← inferType x)
    let cls ← mkAppOptM ``ITreeTStepEq #[l[3]!,l[4]!,mkConst ``Bool.true,x,y]
    let ht ← synthInstance cls
    mkAppOptM ``sim_gen_itree_norm #[l[0]!,a[3]!,l[1]!,l[2]!,l[3]!,l[5]!,a[4]!,l[4]!,
      a[5]!,a[7]!,x,← instantiateMVars y,ht]
  else do
    let some t ← whnfUntil x ``ITree.bind | throwError "expected an interaction-tree bind"
    let b := t.getAppArgs
    mkAppOptM ``sim_gen_itree_bind #[l[0]!,a[3]!,l[1]!,l[2]!,l[3]!,l[5]!,a[4]!,a[5]!,
      b[1]!,l[4]!,a[7]!,b[3]!,b[4]!]
  let proof ← Term.exprToSyntax pf
  evalTactic (← `(tactic| iapply ($proof)))

scoped elab "sim_norm" : tactic => applyITreeRule true
scoped elab "sim_bind" : tactic => applyITreeRule false

end

local notation "M" => itree_trans EV S
local notation "St" => ITreeState EV S
local notation "Small" => SmallITree.itree (moduleE EV S) void
local notation "StateI" => gs.itree_state_interp

omit [ITreeGS GF EV S E] in
private theorem ts_itree_Tau {t : Small} {s : S} {u : Tree} (ht : t ≈ ↓ᵢ(Tau u))
    (ts : TgtSrc) (Φ : Option EV → St → IProp GF) :
    ⊢ (∀ σ : St, ⌜σ.1 ≈ ↓ᵢu ∧ σ.2 = s⌝ -∗ Φ none σ) -∗ ts_step ts M (t,s) Φ :=
  ts_step_dem (m := M) (fun σ => σ.1 ≈ ↓ᵢu ∧ σ.2 = s) ts (t,s) none _ _ (ITauS t u s ht)
    (by rintro _ rfl; exact ⟨Std.Refl.refl _,rfl⟩)
    (by
      intro κ P hp
      obtain ⟨hκ,hq⟩ := itree_step_inv_Tau ht hp
      exact ⟨(↓ᵢu,s),hκ,⟨Std.Refl.refl _,rfl⟩,hq⟩)

variable (ts R) in
@[rocq_alias dimsum.core.iris.itree.sim_gen_Tau]
theorem sim_gen_Tau (π : Handle R) (Φ : Post R) (t : itree E R) :
    ⊢ (▷ₒ? ts WP t @ π {{ Φ }}) -∗ WP (Tau t) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_expr_steps_None
  iintro %σ %K %ht hs
  rcases σ with ⟨u,s⟩
  change u ≈ ↓ᵢ(ITree.bind (Interp (Tau t)) K) at ht
  rw [interp_tau,ITree.bind_tau] at ht
  iapply sim_gen_step_end
  iapply ts_itree_Tau ht
  iintro %σ' %hp
  rcases σ' with ⟨v,s'⟩
  obtain ⟨hv,hs'⟩ := hp
  change s' = s at hs'
  subst s'
  imod h with h
  imodintro
  simp only [ds_handler_lift]
  iexists t
  iframe
  ipureintro
  exact hv

omit [DimsumGS GF] in
private theorem interp_effect {X : Type b} (a : E X) (v : itree (moduleE EV S) X)
    (hv : gs.itreegs_interp X a = v) (K : X → Tree) :
    ITree.bind (Interp (trigger a)) K =
      ITree.bind v (fun x => ITree.bind (Interp (Tau (Ret x))) K) := by
  rw [eq_itree_eq (interp_trigger_eq _ _),hv,ITree.bind_bind]
  simp only [interp_tau,interp_ret]

variable (ts) in
@[rocq_alias dimsum.core.iris.itree.sim_gen_visible_strong]
theorem sim_gen_visible_strong (π : Handle PUnit.{b+1}) (Φ : Post PUnit.{b+1}) (e : EV) :
    ⊢ (∀ (σ : St) (K : PUnit.{b+1} → Tree),
      ⌜σ.1 ≈ ↓ᵢ(ITree.bind (Interp (Tau (Ret .unit))) K)⌝ -∗ StateI σ.2 -∗
      ▷ₒ? ts (π.ds_handler_name ⤳ σ ~[(some e) @ π]~> (∃ σ' : St, ∃ t : itree E PUnit.{b+1},
        ⌜σ'.1 ≈ ↓ᵢ(ITree.bind (Interp t) K)⌝ ∗ StateI σ'.2 ∗ π.ds_handler_name ⤳ σ' ∗
          WP t @ π {{ Φ }}))) -∗
    WP (visible e) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_expr_steps
  iintro %σ %K %ht hs
  rcases σ with ⟨t,s⟩
  let k (x : PUnit.{b+1}) := ITree.bind (Interp (Tau (Ret x))) K
  change t ≈ ↓ᵢ(ITree.bind (Interp (visible e)) K) at ht
  unfold visible send subevent at ht
  rw [interp_effect _ _ (gs.itreegs_visible_interp e)] at ht
  change t ≈ ↓ᵢ(ITree.bind (visible e) k) at ht
  iapply sim_gen_step_end
  iapply ts_step_dem (m := M) (fun σ => σ.1 ≈ ↓ᵢ(k .unit) ∧ σ.2 = s) ts
    (t,s) (some e) _ _ (IVisS t k s e (by unfold visible send at ht; rw [bind_trigger] at ht; exact ht))
    (by rintro _ rfl; exact ⟨Std.Refl.refl _,rfl⟩)
    (by
      intro κ P hp
      obtain ⟨he,hq⟩ := itree_step_inv_visible (itree_step_mono _ (_,s) _ _ hp ht rfl)
      exact ⟨(↓ᵢ(k .unit),s),he,⟨Std.Refl.refl _,rfl⟩,hq⟩)
  iintro %σ' %hp
  rcases σ' with ⟨u,s'⟩
  obtain ⟨hu,hs'⟩ := hp
  change s' = s at hs'
  subst s'
  imod h $$ %(u,s) %K %hu hs with h
  imodintro
  simp only [ds_handler_lift]
  iexact h

variable (ts) in
@[rocq_alias dimsum.core.iris.itree.sim_gen_visible]
theorem sim_gen_visible (π : Handle PUnit.{b+1}) (Φ : Post PUnit.{b+1}) (e : EV) :
    ⊢ (▷ₒ? ts (|~[(some e) @ π]~> Φ (Ret .unit))) -∗
      WP (visible e) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_visible_strong
  iintro %σ %K %he hs
  imod h with h
  iintro hv
  imod h with h
  iexists σ,Tau (Ret .unit)
  iframe
  isplit
  · ipureintro; exact he
  iapply sim_gen_Tau
  imodintro
  iapply sim_gen_expr_stop
  iexact h

omit [ITreeGS GF EV S E] in
private theorem ts_itree_get_state {t : Small} {s : S} {k : S → Tree}
    (ht : t ≈ ↓ᵢ(ITree.bind (get_state (S := S)) k)) (ts : TgtSrc) (Φ : Option EV → St → IProp GF) :
    ⊢ (∀ σ : St, ⌜σ.1 ≈ ↓ᵢ(k s) ∧ σ.2 = s⌝ -∗ Φ none σ) -∗ ts_step ts M (t,s) Φ :=
  ts_step_dem (m := M) (fun σ => σ.1 ≈ ↓ᵢ(k s) ∧ σ.2 = s) ts
    (t,s) none _ _ (IGetS t k s
      (by unfold get_state send at ht; rw [bind_trigger] at ht; exact ht))
    (by rintro _ rfl; exact ⟨Std.Refl.refl _,rfl⟩)
    (by
      intro κ P hp
      obtain ⟨he,hq⟩ := itree_step_inv_get_state (itree_step_mono _ (_,s) _ _ hp ht rfl)
      exact ⟨(↓ᵢ(k s),s),he,⟨Std.Refl.refl _,rfl⟩,hq⟩)

variable (ts) in
@[rocq_alias dimsum.core.iris.itree.sim_gen_get_state]
theorem sim_gen_get_state (π : Handle S) (Φ : Post S) :
    ⊢ (∀ s, StateI s ==∗ (StateI s ∗ ▷ₒ? ts Φ (Ret s))) -∗
      WP (get_state (S := S)) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_expr_steps
  iintro %σ %K %ht hs
  rcases σ with ⟨t,s⟩
  change t ≈ ↓ᵢ(ITree.bind (Interp (get_state (S := S))) K) at ht
  unfold get_state send subevent at ht
  rw [interp_effect _ _ gs.itreegs_get_state_interp] at ht
  imod h $$ %s hs with ⟨hs,h⟩
  iapply sim_gen_step_end
  iapply ts_itree_get_state ht
  iintro %σ' %hp
  rcases σ' with ⟨v,z⟩
  obtain ⟨hv,hz⟩ := hp
  change z = s at hz
  subst z
  imod h with h
  imodintro
  simp only [ds_handler_lift]
  iintro hy
  imodintro
  iexists (v,s),Tau (Ret s)
  iframe
  isplit
  · ipureintro; exact hv
  iapply sim_gen_Tau
  imodintro
  iapply sim_gen_expr_stop
  iexact h

omit [ITreeGS GF EV S E] in
private theorem ts_itree_set_state {t : Small} {s s' : S} {k : PUnit.{b+1} → Tree}
    (ht : t ≈ ↓ᵢ(ITree.bind (set_state s') k)) (ts : TgtSrc) (Φ : Option EV → St → IProp GF) :
    ⊢ (∀ σ : St, ⌜σ.1 ≈ ↓ᵢ(k .unit) ∧ σ.2 = s'⌝ -∗ Φ none σ) -∗ ts_step ts M (t,s) Φ :=
  ts_step_dem (m := M) (fun σ => σ.1 ≈ ↓ᵢ(k .unit) ∧ σ.2 = s') ts
    (t,s) none _ _ (ISetS t k s s'
      (by unfold set_state send at ht; rw [bind_trigger] at ht; exact ht))
    (by rintro _ rfl; exact ⟨Std.Refl.refl _,rfl⟩)
    (by
      intro κ P hp
      obtain ⟨he,hq⟩ := itree_step_inv_set_state (itree_step_mono _ (_,s) _ _ hp ht rfl)
      exact ⟨(↓ᵢ(k .unit),s'),he,⟨Std.Refl.refl _,rfl⟩,hq⟩)

variable (ts) in
@[rocq_alias dimsum.core.iris.itree.sim_gen_set_state]
theorem sim_gen_set_state (π : Handle PUnit.{b+1}) (Φ : Post PUnit.{b+1}) (s' : S) :
    ⊢ (∀ s, StateI s ==∗ (StateI s' ∗ ▷ₒ? ts Φ (Ret .unit))) -∗
      WP (set_state s') @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_expr_steps
  iintro %σ %K %ht hs
  rcases σ with ⟨t,s⟩
  change t ≈ ↓ᵢ(ITree.bind (Interp (set_state s')) K) at ht
  unfold set_state send subevent at ht
  rw [interp_effect _ _ (gs.itreegs_set_state_interp s')] at ht
  imod h $$ %s hs with ⟨hs,h⟩
  iapply sim_gen_step_end
  iapply ts_itree_set_state ht
  iintro %σ' %hp
  rcases σ' with ⟨v,z⟩
  obtain ⟨hv,hz⟩ := hp
  change z = s' at hz
  subst z
  imod h with h
  imodintro
  simp only [ds_handler_lift]
  iintro hy
  imodintro
  iexists (v,s'),Tau (Ret .unit)
  iframe
  isplit
  · ipureintro; exact hv
  iapply sim_gen_Tau
  imodintro
  iapply sim_gen_expr_stop
  iexact h

variable (ts) in
@[rocq_alias dimsum.core.iris.itree.sim_gen_modify_state]
theorem sim_gen_modify_state (π : Handle PUnit.{b+1}) (Φ : Post PUnit.{b+1}) (f : S → S) :
    ⊢ (∀ s, StateI s ==∗ (StateI (f s) ∗ ▷ₒ? ts Φ (Ret .unit))) -∗
      WP (modify_state f) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_expr_steps
  iintro %σ %K %ht hs
  rcases σ with ⟨t,s⟩
  change t ≈ ↓ᵢ(ITree.bind (Interp (modify_state f)) K) at ht
  unfold modify_state get_state send subevent at ht
  rw [interp_bind,ITree.bind_bind,interp_effect _ _ gs.itreegs_get_state_interp] at ht
  simp only [interp_tau,interp_ret,ITree.bind_tau,ITree.bind_ret_l] at ht
  iapply sim_gen_step
  iapply ts_itree_get_state ht
  iintro %σ₁ %hp
  rcases σ₁ with ⟨t₁,s₁⟩
  obtain ⟨ht₁,hs₁⟩ := hp
  change s₁ = s at hs₁
  subst s₁
  imodintro
  imodintro
  iright
  isplit
  · ipureintro; rfl
  iapply sim_gen_step
  iapply ts_itree_Tau ht₁
  iintro %σ₂ %hp
  rcases σ₂ with ⟨t₂,s₂⟩
  obtain ⟨ht₂,hs₂⟩ := hp
  change s₂ = s at hs₂
  subst s₂
  change t₂ ≈ ↓ᵢ(ITree.bind (Interp (set_state (f s))) K) at ht₂
  unfold set_state send subevent at ht₂
  rw [interp_effect _ _ (gs.itreegs_set_state_interp (f s))] at ht₂
  imodintro
  imodintro
  iright
  isplit
  · ipureintro; rfl
  imod h $$ %s hs with ⟨hs,h⟩
  iapply sim_gen_step_end
  iapply ts_itree_set_state ht₂
  iintro %σ₃ %hp
  rcases σ₃ with ⟨t₃,s₃⟩
  obtain ⟨ht₃,hs₃⟩ := hp
  change s₃ = f s at hs₃
  subst s₃
  imod h with h
  imodintro
  simp only [ds_handler_lift]
  iintro hy
  imodintro
  iexists (t₃,f s),Tau (Ret .unit)
  iframe
  isplit
  · ipureintro; exact ht₃
  iapply sim_gen_Tau
  imodintro
  iapply sim_gen_expr_stop
  iexact h

local notation "Target" R:max => DSHandler (GF := GF) true Tgt (mtrans (Lang R))
local notation "Source" R:max => DSHandler (GF := GF) true Src (mtrans (Lang R))

variable (ts) in
@[rocq_alias dimsum.core.iris.itree.sim_gen_angelic]
theorem sim_gen_angelic (X : Type b) (π : Handle X) (Φ : Post X) :
    ⊢ (∃/∀{ts} x : X, ▷ₒ? ts Φ (Ret x)) -∗ WP (angelic X) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_expr_steps
  iintro %σ %K %ht hs
  rcases σ with ⟨t,s⟩
  let k (x : X) := ITree.bind (Interp (Tau (Ret x))) K
  change t ≈ ↓ᵢ(ITree.bind (Interp (angelic X)) K) at ht
  unfold angelic send subevent at ht
  rw [interp_effect _ _ (gs.itreegs_angelic_interp X)] at ht
  change t ≈ ↓ᵢ(ITree.bind (angelic X) k) at ht
  iapply sim_gen_step_end
  cases ts <;> simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later,ds_handler_lift]
  · icases h with ⟨%x,h⟩
    iintro %κ %Q %hq
    obtain ⟨rfl,hy⟩ := itree_step_inv_angelic (itree_step_mono _ (_,s) _ _ hq ht rfl)
    imodintro
    iexists (↓ᵢ(k x),s)
    isplit
    · ipureintro; exact hy x
    imod h with h
    imodintro
    iintro hy'
    imodintro
    iexists (↓ᵢ(k x),s),Tau (Ret x)
    iframe
    isplit
    · ipureintro; exact Std.Refl.refl _
    iapply sim_gen_Tau
    imodintro
    iapply sim_gen_expr_stop
    iexact h
  · iexists none,(fun σ : St => ∃ x, σ = (↓ᵢ(k x),s))
    isplit
    · ipureintro
      unfold angelic send at ht
      rw [bind_trigger] at ht
      exact IAngelicS X t k s ht
    imodintro
    iintro %y %hy
    obtain ⟨x,rfl⟩ := hy
    imodintro
    iintro hz
    imodintro
    iexists (↓ᵢ(k x),s),Tau (Ret x)
    iframe
    isplit
    · ipureintro; exact Std.Refl.refl _
    iapply sim_gen_Tau
    iapply sim_gen_expr_stop
    iapply h $$ %x

@[rocq_alias dimsum.core.iris.itree.sim_tgt_angelic]
theorem sim_tgt_angelic (X : Type b) (π : Target X) (Φ : Post X) (x : X) :
    ⊢ (▷ₒ Φ (Ret x)) -∗ TGT (angelic X) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_angelic
  simp only [ts_ex_all,ts_ord_later]
  iexists x
  iexact h

@[rocq_alias dimsum.core.iris.itree.sim_src_angelic]
theorem sim_src_angelic (X : Type b) (π : Source X) (Φ : Post X) :
    ⊢ (∀ x, Φ (Ret x)) -∗ SRC (angelic X) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_angelic
  simp only [ts_ex_all,ts_ord_later]
  iexact h

variable (ts) in
@[rocq_alias dimsum.core.iris.itree.sim_gen_demonic]
theorem sim_gen_demonic (X : Type b) (π : Handle X) (Φ : Post X) :
    ⊢ (∀/∃{ts} x : X, ▷ₒ? ts Φ (Ret x)) -∗ WP (demonic X) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_expr_steps
  iintro %σ %K %ht hs
  rcases σ with ⟨t,s⟩
  let k (x : X) := ITree.bind (Interp (Tau (Ret x))) K
  change t ≈ ↓ᵢ(ITree.bind (Interp (demonic X)) K) at ht
  unfold demonic send subevent at ht
  rw [interp_effect _ _ (gs.itreegs_demonic_interp X)] at ht
  change t ≈ ↓ᵢ(ITree.bind (demonic X) k) at ht
  iapply sim_gen_step_end
  cases ts <;> simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later,ds_handler_lift]
  · iintro %κ %Q %hq
    obtain ⟨rfl,x,hy⟩ := itree_step_inv_demonic (itree_step_mono _ (_,s) _ _ hq ht rfl)
    imodintro
    iexists (↓ᵢ(k x),s)
    isplit
    · ipureintro; exact hy
    imod h $$ %x with h
    imodintro
    iintro hy'
    imodintro
    iexists (↓ᵢ(k x),s),Tau (Ret x)
    iframe
    isplit
    · ipureintro; exact Std.Refl.refl _
    iapply sim_gen_Tau
    imodintro
    iapply sim_gen_expr_stop
    iexact h
  · icases h with ⟨%x,h⟩
    iexists none,(fun σ : St => σ = (↓ᵢ(k x),s))
    isplit
    · ipureintro
      unfold demonic send at ht
      rw [bind_trigger] at ht
      exact IDemonicS X x t k s ht
    imodintro
    iintro %y %hy
    obtain rfl := hy
    imodintro
    iintro hz
    imodintro
    iexists (↓ᵢ(k x),s),Tau (Ret x)
    iframe
    isplit
    · ipureintro; exact Std.Refl.refl _
    iapply sim_gen_Tau
    iapply sim_gen_expr_stop
    iexact h

@[rocq_alias dimsum.core.iris.itree.sim_tgt_demonic]
theorem sim_tgt_demonic (X : Type b) (π : Target X) (Φ : Post X) :
    ⊢ (∀ x, ▷ₒ Φ (Ret x)) -∗ TGT (demonic X) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_demonic
  simp only [ts_all_ex,ts_ord_later]
  iexact h

@[rocq_alias dimsum.core.iris.itree.sim_src_demonic]
theorem sim_src_demonic (X : Type b) (π : Source X) (Φ : Post X) (x : X) :
    ⊢ Φ (Ret x) -∗ SRC (demonic X) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_demonic
  simp only [ts_all_ex,ts_ord_later]
  iexists x
  iexact h

@[rocq_alias dimsum.core.iris.itree.sim_tgt_nb]
theorem sim_tgt_nb (R : Type r) (π : Target R) (Φ : Post R) :
    ⊢ TGT (NB (R := R)) @ π {{ Φ }} := by
  unfold NB
  sim_bind
  iapply sim_tgt_demonic
  iintro %x
  nomatch x

@[rocq_alias dimsum.core.iris.itree.sim_src_ub]
theorem sim_src_ub (R : Type r) (π : Source R) (Φ : Post R) :
    ⊢ SRC (UB (R := R)) @ π {{ Φ }} := by
  unfold UB
  sim_bind
  iapply sim_src_angelic
  iintro %x
  nomatch x

@[rocq_alias dimsum.core.iris.itree.sim_tgt_assume]
theorem sim_tgt_assume (P : Prop) (π : Target PUnit.{b+1}) (Φ : Post PUnit.{b+1}) (hp : P) :
    ⊢ (▷ₒ Φ (Ret .unit)) -∗ TGT (assume P) @ π {{ Φ }} := by
  iintro h
  unfold assume
  sim_bind
  iapply sim_tgt_angelic (gs := gs) (ULift.{b} (PLift P)) π _ ⟨⟨hp⟩⟩
  imodintro
  sim_norm
  iapply sim_gen_expr_stop
  iexact h

@[rocq_alias dimsum.core.iris.itree.sim_src_assume]
theorem sim_src_assume (P : Prop) (π : Source PUnit.{b+1}) (Φ : Post PUnit.{b+1}) :
    ⊢ (⌜P⌝ -∗ Φ (Ret .unit)) -∗ SRC (assume P) @ π {{ Φ }} := by
  iintro h
  unfold assume
  sim_bind
  iapply sim_src_angelic (gs := gs) (ULift.{b} (PLift P)) π
  iintro %x
  sim_norm
  iapply sim_gen_expr_stop
  iapply h $$ %x.down.down

variable (ts) in
@[rocq_alias dimsum.core.iris.itree.sim_gen_assume]
theorem sim_gen_assume (P : Prop) (π : Handle PUnit.{b+1}) (Φ : Post PUnit.{b+1}) :
    ⊢ (⌜P⌝ ∗/-∗{ts} ▷ₒ? ts Φ (Ret .unit)) -∗ WP (assume P) @ π {{ Φ }} := by
  iintro h
  cases ts <;> simp only [ts_star_wand,ts_ord_later]
  · icases h with ⟨%hp,h⟩
    iapply sim_tgt_assume _ π _ hp $$ h
  iapply sim_src_assume $$ h

@[rocq_alias dimsum.core.iris.itree.sim_tgt_assert]
theorem sim_tgt_assert (P : Prop) (π : Target PUnit.{b+1}) (Φ : Post PUnit.{b+1}) :
    ⊢ (⌜P⌝ -∗ ▷ₒ Φ (Ret .unit)) -∗ TGT (assert P) @ π {{ Φ }} := by
  iintro h
  unfold assert
  sim_bind
  iapply sim_tgt_demonic (gs := gs) (ULift.{b} (PLift P)) π
  iintro %x
  ihave h := h $$ %x.down.down
  imodintro
  sim_norm
  iapply sim_gen_expr_stop
  iexact h

@[rocq_alias dimsum.core.iris.itree.sim_src_assert]
theorem sim_src_assert (P : Prop) (π : Source PUnit.{b+1}) (Φ : Post PUnit.{b+1}) (hp : P) :
    ⊢ Φ (Ret .unit) -∗ SRC (assert P) @ π {{ Φ }} := by
  iintro h
  unfold assert
  sim_bind
  iapply sim_src_demonic (gs := gs) (ULift.{b} (PLift P)) π _ ⟨⟨hp⟩⟩
  sim_norm
  iapply sim_gen_expr_stop
  iexact h

variable (ts) in
@[rocq_alias dimsum.core.iris.itree.sim_gen_assert]
theorem sim_gen_assert (P : Prop) (π : Handle PUnit.{b+1}) (Φ : Post PUnit.{b+1}) :
    ⊢ (⌜P⌝ -∗/∗{ts} ▷ₒ? ts Φ (Ret .unit)) -∗ WP (assert P) @ π {{ Φ }} := by
  iintro h
  cases ts <;> simp only [ts_wand_star,ts_ord_later]
  · iapply sim_tgt_assert $$ h
  icases h with ⟨%hp,h⟩
  iapply sim_src_assert _ π _ hp $$ h

end HotpotITree

end DimSum
