module

public import DimSum.Iris.Spec
public import DimSum.Examples.Iris.Rec

/-! Lean proof helpers for Hotpot clients and the echo examples. -/

@[expose] public section

noncomputable section
namespace DimSum.Examples.EchoProofs

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS DimSum.IrisAdapter
open scoped DimSum.Hotpot
local stepindex Nat
attribute [local instance] default_rec_label_params
local prefix:max "ι" => Ident.ofString

section SpecClient
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF]
local bi (IProp GF)

theorem alloc_spec {S : Type} [Inhabited S] (s : S) :
    ⊢ |==> ∃ g : SpecGS S, @spec_state.{0,1} GF S g _ s ∗ @spec_state.{0,1} GF S g _ s := by
  imod mstate_var_alloc (ULift.{1} S) with ⟨%γ,h⟩
  imod mstate_var_split γ (.up s) $$ h with ⟨hl,hr⟩
  imodintro
  iexists (⟨⟨γ.mname_gname⟩⟩ : SpecGS S)
  simp only [spec_state,MName.up]
  iframe

theorem unfold_suspended {m : ModTrans.{1,0} rec_event} (π : DSHandler (GF := GF) true Src m)
    {A : Type} (body : (A → IProp GF) → A → IProp GF) (a : A) :
    (π ⤆ bi_loop body a) ⊢ π ⤆ body (bi_loop body) a := by
  iintro hs
  iapply sim_suspended_mono $$ hs
  iapply bi_loop_unfold

theorem echo_coind {m : ModTrans.{1,0} rec_event} (π : DSHandler (GF := GF) true Src m)
    {A : Type} (a : A) (P : IProp GF) (body : (A → IProp GF) → A → IProp GF)
    (target : (Unit → IProp GF) → Unit → IProp GF) :
    ⊢ ord_later_ctx -∗
      (□ ∀ u Φ, ▷ₒ (∀ x, (P ∗ (π ⤆ bi_loop body a)) -∗ Φ x) -∗
        (P ∗ (π ⤆ bi_loop body a)) -∗ target Φ u) -∗
      (π ⤆ bi_loop body a) -∗ P -∗ bi_loop target () := by
  iintro #hc #h hs hp
  iapply bi_loop_coind (fun _ => iprop(P ∗ (π ⤆ bi_loop body a))) target $$ hc h %()
  iframe

end SpecClient

universe s
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] [RecGS GF]
local bi (IProp GF)
local notation "RecLang" => rec_mod_lang (GF := GF)

theorem invoke {A : Type} (π : DSHandler (GF := GF) true Tgt (mtrans RecLang))
    (f : Ident) (P : List RecExpr → (A → IProp GF) → IProp GF) (Q : A → RecVal → IProp GF)
    (es : List RecExpr) (Φ : RecExpr → IProp GF) :
    ⊢ rec_hoare π f P Q -∗
      P es (fun a => iprop(∀ v, Q a v -∗ Φ (Val v))) -∗
      TGT (Call (Val (ValFn f)) es) @ π {{ Φ }} := by
  unfold rec_hoare
  iintro h
  iapply h

omit [DimsumGS GF] in
theorem single_cell (l : Loc) (v : RecVal) :
    ([∗map] k ↦ w ∈ array l [v], k ↦ w) ⊣⊢ l ↦ v := by
  rw [array,(big_sepM_kmap_intro _ _ _).to_eq,map_seqZ_cons,map_seqZ_nil]
  refine bigSepM_singleton.trans ?_
  rw [offset_loc_0]
  exact .rfl

theorem bind_let (π : DSHandler (GF := GF) true Tgt (mtrans RecLang)) (s : Ident) (a e : RecExpr) (Φ : RecExpr → IProp GF) :
    ⊢ TGT a @ π {{ x, TGT (LetE s x e) @ π {{ Φ }} }} -∗ TGT (LetE s a e) @ π {{ Φ }} :=
  sim_gen_expr_bind (Λ := RecLang) [LetECtx s e] a π Φ

omit [DimsumGS GF] in
theorem open_cell (l : Loc) (hl : l.2 = 0) :
    l.1 ↦∗ zero_block 1 ⊢ l.1 ⤚ FiniteMap.dom_set (zero_block 1) ∗ l ↦ ValNum 0 := by
  iintro hb
  icases zero_block_array l 1 hl $$ hb with ⟨hd,hl⟩
  rw [show List.replicate (Int.toNat 1) (ValNum 0) = [ValNum 0] from rfl]
  iframe hd
  icases (big_sepM_array_cons l (ValNum 0) [] _).mp $$ hl with ⟨hv,-⟩
  iexact hv

omit [DimsumGS GF] in
theorem close_cell (l : Loc) (v : RecVal) (hl : l.2 = 0) :
    ⊢ l.1 ⤚ FiniteMap.dom_set (zero_block 1) -∗ l ↦ v -∗ l.1 ↦? FiniteMap.dom_set (zero_block 1) := by
  iintro hd hv
  iapply heapUR_ptsto_uninit_block rec_heap_own l 1 hl $$ hd
  rw [show seqZ 0 1 = [0] from rfl,bigSepL_singleton.to_eq,offset_loc_0]
  iexists v
  iexact hv

theorem ready_rec {fns : GMap Ident FnDef} (π : DSHandler (GF := GF) true Tgt (mtrans RecLang)) :
    ⊢ rec_fn_auth fns -∗ π.ds_handler_name ⤳ rec_init fns -∗
      π ⤆ (∀ f vs h fn ς, f ↪ some fn ~[(¿ERCall f vs h ς) @ π]~> rec_inv h ∗
        WP (Call (Val (ValFn f)) (vs.map Val)) @ π {{ e', ∃ v, ⌜e' = Val v⌝ ∗
          ∀ h' ς', rec_inv h' ~[(¡ERReturn v h' ς') @ π]~>
            π.ds_handler_name ⤳ - -∗ Rec (Waiting false) h' ς' fns ≈≈> π }}) := by
  iintro #hf hl
  iapply sim_suspended_intro
  iintro %σ hv hk
  ihave ⟨%he,hl⟩ := mstate_var_merge _ _ _ $$ hl hv
  subst σ
  ihave hs := sim_tgt_rec_init π [] ∅ initial_label_state fns $$ hl hf
  simp only [expr_fill_nil,rec_init]
  iapply hs $$ hk

end DimSum.Examples.EchoProofs
