/-
DimSum, dimsum_examples/iris/echo/echo_asm_speclang.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Examples.Iris.Asm
public import DimSum.Examples.Iris.Rec
public import DimSum.Examples.RecToAsm2
public import DimSum.Examples.Iris.RecToAsm
public import DimSum.Examples.Iris.Echo.EchoProgs
import DimSum.Examples.Iris.Echo.Proofs

/-! Link wrapped Rec against assembly functions and prove both syscall trace refinements. -/

@[expose] public section

namespace DimSum.Examples

noncomputable section
namespace EchoAsmSpeclang

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS DimSum.IrisAdapter
open scoped DimSum.Hotpot
local stepindex Nat
attribute [local instance] default_rec_label_params
local prefix:max "ι" => Ident.ofString

open EchoProofs

@[rocq_alias dimsum.examples.iris.echo.echo_asm_speclang.echo_f2i]
def echo_f2i : GMap Ident Int :=
  <[ι"echo" := echo_wrapped_addr]> (<[ι"getc" := getc_addr]> (<[ι"putc" := putc_addr]>∅))

section Refinements
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF] [SatG GF rec_to_asmUR]
local bi (IProp GF)
local notation "Mem" => GMap Int (Option Int)
local notation "PC" => ι"PC"
local notation "LR" => ι"R30"
local notation "SP" => ι"SP"
local notation "RZero" => ι"R0"
local notation "Tmp" => [ι"R1",ι"R2",ι"R8",ι"R9"]
local notation "SS" => spec_trans asm_event Unit
local notation "SrcMod" A:max => spec_mod (echo_syscall_spec_prog A) ()
local notation "SpecLang" => spec_mod_lang (GF := GF) asm_event Unit
local notation "SPi" γ:max => sim_src_handler (GF := GF) γ
local notation "TPi" γ:max => sim_tgt_handler (GF := GF) γ

private abbrev wrapped (A : GSet Int) :=
  prepost_trans (rec_to_asm_pre A) (rec_to_asm_post A) rec_trans.{1}

private abbrev simNames (A B : GSet Int) :=
  SimMNames (asm_link_trans A B (wrapped A) asm_trans.{1}) SS

private abbrev linkNames (A : GSet Int) := LinkingMNames (wrapped A) asm_trans.{1}

local instance : Inhabited rec_trans.{1}.m_state := ⟨rec_init ∅⟩
local instance : Inhabited asm_trans.{1}.m_state := ⟨asm_init ∅⟩
@[instance_reducible, local instance]
private def wrapInhabited (A : GSet Int) : Inhabited (wrapped A).m_state :=
  ⟨(rec_to_asm A ∅ ∅ ∅ (rec_mod.{1} ∅)).m_init⟩

local notation "LPi" γ:max δ:max => link_left_handler (TPi γ) δ
local notation "RPi" γ:max δ:max => link_right_handler (TPi γ) δ
local notation "EPi" γ:max δ:max ρ:max ω:max => prepost_handler (LPi γ δ) ρ ω
local notation "Sys" γ:max => bi_loop (echo_syscall_body asm_mem_own (SPi γ)) ()
local notation "Write" γ:max z:max => echo_syscall_write asm_mem_own (SPi γ) 1 [z] (Sys γ)
local notation "PP" => PrepostMNames
local notation "SN" => SatName rec_to_asmUR

variable {A B : GSet Int}

private def control [AsmGS GF] (γ : simNames A B) (δ : linkNames A) (ω : SN) : IProp GF :=
  let πr := RPi γ δ
  iprop(∃ x regs rs,
    Γ_tgt γ none ∗ Γ_link_in (TPi γ) none ∗
    Γ_prepost_in (LPi γ δ) (R2A [R2AI false (rs !!! LR) rs] regs) x ∗
    r2a_closed ω x regs ∗ (πr ⤆ asm_waiting πr))

private def invariant [AsmGS GF] (γ : simNames A B) (δ : linkNames A) (ω : SN) (_ : Unit) : IProp GF :=
  iprop(control γ δ ω ∗ (SPi γ ⤆ Sys γ))

private def echo_step [RecGS GF] (π : DSHandler GF true Tgt (mtrans (rec_mod_lang (GF := GF))))
    (loop : Unit → IProp GF) : IProp GF :=
  {{[es ret, ⌜es = []⌝ ∗ ret ()]}} ι"getc" @ π
  {{[_ v, {{[es ret, ⌜es = [Val v]⌝ ∗ ret ()]}} ι"putc" @ π {{[_ _, loop ()]}}]}}

private def wrapClaim (A : GSet Int) (fns : GMap Ident Int) : UPred rec_to_asmUR :=
  iprop(r2a_mem_map ∅ ∗ ([∗map] p ↦ b ∈ (∅ : GMap Prov (GMap Int RecVal)), p ↦∗h b) ∗
    r2a_f2i_incl fns A)

private abbrev leftMod (A : GSet Int) (fns : GMap Ident Int) (prog : GMap Ident FnDef) :=
  rec_to_asm A fns ∅ ∅ (rec_mod.{1} prog)

private abbrev linked (A B : GSet Int) (fns : GMap Ident Int) (prog : GMap Ident FnDef)
    (code : GMap Int asm_instr) :=
  asm_link A B (leftMod A fns prog) (asm_mod.{1} code)

private theorem ready_wrap (π : DSHandler GF true Tgt (wrapped A)) (ρ : PP rec_trans.{1})
    (fns : GMap Ident Int) (prog : GMap Ident FnDef) :
    ⊢ π.ds_handler_name ⤳ (leftMod A fns prog).m_init -∗ ρ.mnPPσ ⤳ rec_init prog -∗
      π ⤆ (|==> prepost_waiting π ρ (R2A [] ∅) (wrapClaim A fns)) := by
  iintro hl hp
  iapply sim_suspended_bupd
  iapply sim_suspended_intro
  iintro %σ hv h
  ihave ⟨%he,hl⟩ := mstate_var_merge _ _ _ $$ hl hv
  subst σ
  simp only [rec_mod,wrapClaim]
  iapply sim_prepost_init (γ := ρ) (π := π) (R2A [] ∅) _ (rec_init prog) $$ hp hl h

omit [SatG GF rec_to_asmUR] in
private theorem ready_asm [AsmGS GF] (π : DSHandler GF true Tgt asm_trans.{1})
    (code : GMap Int asm_instr) :
    ⊢ asm_instrs_auth code -∗ π.ds_handler_name ⤳ asm_init code -∗ π ⤆ asm_waiting π := by
  iintro #hcode hr
  iapply sim_suspended_intro
  iintro %σ hv h
  ihave ⟨%he,hr⟩ := mstate_var_merge _ _ _ $$ hr hv
  subst σ
  unfold asm_init
  iapply sim_gen_asm_init_waiting π code ∅ ∅ $$ hcode hr h

private theorem initial_registers :
    ([RZero,LR,PC] ++ (r2a_tmp_registers ++ saved_registers)).Nodup := by decide

private theorem enter [AsmPreGS GF] [RecGS GF]
    (A B : GSet Int) (fns full : GMap Ident Int) (prog : GMap Ident FnDef) (code : GMap Int asm_instr)
    (hecho : prog !! ι"echo" = some echo_rec)
    (hpc : echo_wrapped_addr ∈ A) (haddr : full !! ι"echo" = some echo_wrapped_addr)
    (hsub : PartialMap.submap fns full)
    (hfull : ∀ f i, i ∈ A → full !! f = some i → fns !! f = some i)
    (step : ∀ [AsmGS GF] (γ : simNames A B) (δ : linkNames A) (ρ : PP rec_trans.{1}) (ω : SN),
      let πe := EPi γ δ ρ ω;
      ⊢ rec_fn_auth prog -∗ asm_instrs_auth code -∗ ⌈r2a_f2i_full full @ᵂ sat ω⌉ -∗
        ord_later_ctx -∗ ∀ Φ, ▷ₒ (∀ x, invariant γ δ ω x -∗ Φ x) -∗
          invariant γ δ ω () -∗ echo_step πe Φ) :
    ⊢ rec_state_interp (rec_init.{1} prog) none -∗ linked A B fns prog code ⪯¿¡ SrcMod A := by
  simp only [rec_state_interp,rec_init]
  iintro ⟨#hf,hh⟩
  letI : Inhabited (SrcMod A).m_trans.m_state := ⟨(SrcMod A).m_init⟩
  letI : Inhabited (linked A B fns prog code).m_trans.m_state :=
    ⟨(linked A B fns prog code).m_init⟩
  iapply sim_io_intro
  simp only [linked,asm_link,asm_link_trans,asm_mod,spec_mod]
  iintro %γ hs ht %e hγ
  imod alloc_spec () with ⟨%g,hσ,hσ'⟩
  letI : SpecGS Unit := g
  imod sim_gen_link_alloc_state (wrapped A) asm_trans with ⟨%δ,hl,hr⟩
  let πl := LPi γ δ
  let πr := RPi γ δ
  imod sim_gen_prepost_alloc_state rec_trans with ⟨%ρ,hp⟩
  imod mstate_var_split δ.mnLσl (leftMod A fns prog).m_init $$ hl with ⟨hl,hl'⟩
  imod mstate_var_split δ.mnLσr (asm_init code) $$ hr with ⟨hr,hr'⟩
  imod mstate_var_split ρ.mnPPσ (rec_init prog) $$ hp with ⟨hp,hp'⟩
  rw [← show (LPi γ δ).ds_handler_name = δ.mnLσl from by unfold link_left_handler; rfl,
    ← show (RPi γ δ).ds_handler_name = δ.mnLσr from by unfold link_right_handler; rfl]
  iapply sim_gen_asm_link_init (π := TPi γ) (γ := δ) _ _ none $$ hl hr ht
  iapply asm_link_waiting_intro_Jump
  simp only [ts_all_ex,ts_wand_star]
  iintro %regs %mem -
  imod asmgs_alloc _ regs code initial_registers with ⟨%ag,hm,hra,#hcode,hregs⟩
  letI : AsmGS GF := ag
  icases (reg_col_app _ _ _).mp $$ hregs with ⟨hregs,hrest⟩
  ieval (simp only [(reg_col_cons _ _ _).to_eq]) at hregs
  icases hregs with ⟨hr0,hlr,hpc',-⟩
  icases (reg_col_app _ _ _).mp $$ hrest with ⟨htmp,hsaved⟩
  imodintro
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in_continue γ $$ hγ
  iintro %he hγ hst
  subst e
  iapply sim_gen_expr_elim (Λ := SpecLang) () (echo_syscall_spec_prog A) (SPi γ)
    (echo_syscall_spec_prog A,()) (spec_equiv_equiv.refl _) $$ hst [hσ]
  · simp only [spec_mod_lang]
    iexact hσ
  iapply sim_echo_syscall_spec_prog asm_mem_own A (SPi γ) $$ hσ'
  iexists regs,mem
  imod hγ with hγ
  iintro %ssz %he %hlret %hst
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ !>
  ihave hl := ready_wrap πl ρ fns prog $$ hl' hp
  iapply asm_link_recv_intro_Jump_left (π := TPi γ) (γ := δ) _ _ _ (by rw [he]; exact hpc) $$ hl
  iintro hL
  imod sat_alloc_open _ (r2a_res_init mem ∅ full) with ⟨%ω,hω,hres⟩
  let πe := EPi γ δ ρ ω
  iapply r2a_waiting_tgt_intro_Call (γs := ω)
  iintro !> !> %a
  iapply switch_mod_bupd
  imod hL with hL
  iintro %hea
  subst a
  ieval (unfold r2a_heap_inv) at hres
  icases hres with ⟨hmw,hmm,⟨hhw,hinj⟩,-,#hfull⟩
  imod r2a_exchange_init ω mem $$ hh hm hω hinj hhw hmw with ⟨hm,hx⟩
  imodintro
  iexists regs,mem,ssz,ι"echo",[],[],(regs !!! PC),(regs !!! LR)
  isplit
  · ipureintro; rfl
  isplit
  · ipureintro; simp [r2a_args_pure]
  isplit
  · ipureintro; rw [he]; exact hpc
  isplit
  · ipureintro; exact hlret
  iframe hpc' hr0 hlr hm hra htmp hsaved hx
  isplitl [hmm]
  · iapply r2a_mem_stack_init
    iapply weak_embed_mono (sat ω) (bigSepM_subseteq (PROP := UPred rec_to_asmUR) hst) $$ hmm
  isplit
  · rw [bigSepL2_nil.to_eq,(weak_embed_emp (sat ω)).to_eq]
    itrivial
  isplit
  · rw [he]
    iapply r2a_f2i_full_to_singleton full _ _ haddr $$ hfull
  imodintro
  isplitl []
  · unfold wrapClaim r2a_mem_map
    rw [bigSepM_empty.to_eq,bigSepM_empty.to_eq,emp_sep.to_eq,emp_sep.to_eq]
    iapply r2a_f2i_incl_from_full full fns A hsub hfull $$ hfull
  iintro %x %h %s hclosed hi
  cases s
  imodintro
  rw [← show πe.ds_handler_name = ρ.mnPPσ from by unfold πe prepost_handler; rfl]
  ihave hp := ready_rec πe $$ hf hp'
  iapply prepost_recv_switch_intro (π := πl) $$ hp
  iintro hP %f %vs %h' %fn %s -
  cases s
  imod hP with hP
  iintro %he'
  cases he'
  iframe hi
  iapply sim_gen_expr_ctx
  iintro #hc
  ihave he := sim_echo πe $$ []
  · iapply rec_fn_intro _ _ _ hecho $$ hf
  ieval (unfold echo_hoare) at he
  iapply invoke $$ he
  isplit
  · ipureintro; rfl
  iapply bi_loop_coind (invariant γ δ ω) _ $$ hc [] %() [hr' hγ hL hP hclosed hs]
  · iintro !> %u %Φ hloop hinv
    ihave hstep := step γ δ ρ ω $$ hf hcode hfull hc %Φ hloop hinv
    ieval (unfold echo_step) at hstep
    iexact hstep
  unfold invariant control
  ihave hr := ready_asm πr code $$ hcode hr'
  isplitr [hs]
  · iexists x,regs,regs
    iframe
  iexact hs

section syscalls
variable [AsmGS GF]

omit [DimsumGS GF] [SatG GF rec_to_asmUR] in
private theorem sys_cell (a z : Int) :
    ([∗map] k ↦ v ∈ (FiniteMap.map_seqZ a [some z] : Mem), k ↦ₐ? v) ⊣⊢ a ↦ₐ z := by
  rw [map_seqZ_cons,map_seqZ_nil,(bigSepM_insert (get?_empty a)).to_eq,
    bigSepM_empty.to_eq,sep_emp.to_eq]
  exact .of_eq rfl

omit [DimsumGS GF] [SatG GF rec_to_asmUR] in
private theorem read_cell (a z : Int) :
    ([∗map] k ↦ v ∈ (FiniteMap.map_seqZ a [z] : GMap Int Int), k ↦ₐ v) ⊣⊢ a ↦ₐ z := by
  rw [map_seqZ_cons,map_seqZ_nil,(bigSepM_insert (get?_empty a)).to_eq,
    bigSepM_empty.to_eq,sep_emp.to_eq]
  exact .of_eq rfl

omit [SatG GF rec_to_asmUR] in
private theorem read_syscall (γ : simNames A B) (δ : linkNames A)
    (args : List Int) (mem : Mem) (a z : Int) (P : Int → Mem → IProp GF)
    (ha : read_args args) (h₁ : args[1]? = some a) (h₂ : args[2]? = some 1) :
    ⊢ Γ_tgt γ none -∗ Γ_link_in (TPi γ) none -∗
      (SPi γ ⤆ Sys γ) -∗ asm_mem_inv mem -∗ a ↦ₐ z -∗
      (∀ r mem' v, Γ_tgt γ none -∗ Γ_link_in (TPi γ) none -∗
        (SPi γ ⤆ Write γ v) -∗ asm_mem_inv mem' -∗ a ↦ₐ v -∗ P r mem') -∗
      |~[(¡ EASyscallCall args mem) @ RPi γ δ]~>
        ∀ r mem', |~[(¿ EASyscallRet r mem') @ RPi γ δ]~> P r mem' := by
  iintro hγ hL hs hm hv hk hr
  iapply asm_link_right_handler_Syscall (π := TPi γ) (γ := δ) $$ hL
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ
  iapply bi_loop_unfold
  ieval (unfold echo_syscall_body)
  iexists args,mem,a,(1 : Int),[z]
  isplit
  · ipureintro; exact ha
  isplit
  · ipureintro; exact ⟨h₁,h₂⟩
  isplit
  · ipureintro; rfl
  ieval (simp only [List.map_cons,List.map_nil,(sys_cell _ _).to_eq])
  iframe hm hv
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_out γ $$ hγ
  iintro %e hγ
  iapply asm_link_waiting_intro_SyscallRet
  simp only [ts_all_ex]
  iintro %r %mem'
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in_continue γ $$ hγ
  iintro %he hγ
  subst e
  iexists r,mem'
  imod hγ with hγ
  iintro %zs %hz hm hv
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (show zs.length = 1 by omega)
  ieval (simp only [List.map_cons,List.map_nil,(sys_cell _ _).to_eq]) at hv
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ !>
  iapply asm_link_recv_intro_SyscallRet_right (π := TPi γ) (γ := δ) $$ hr
  iintro hL %ret %m
  imod hL with hL
  iintro %he
  cases he
  iapply hk $$ %r %mem' %v hγ hL hs hm hv

omit [SatG GF rec_to_asmUR] in
private theorem write_syscall (γ : simNames A B) (δ : linkNames A)
    (args : List Int) (mem : Mem) (a z : Int) (P : Int → Mem → IProp GF)
    (ha : write_args args) (h₁ : args[1]? = some a) (h₂ : args[2]? = some 1) :
    ⊢ Γ_tgt γ none -∗ Γ_link_in (TPi γ) none -∗
      (SPi γ ⤆ Write γ z) -∗ asm_mem_inv mem -∗ a ↦ₐ z -∗
      (∀ r mem', Γ_tgt γ none -∗ Γ_link_in (TPi γ) none -∗
        (SPi γ ⤆ Sys γ) -∗ asm_mem_inv mem' -∗ a ↦ₐ z -∗ P r mem') -∗
      |~[(¡ EASyscallCall args mem) @ RPi γ δ]~>
        ∀ r mem', |~[(¿ EASyscallRet r mem') @ RPi γ δ]~> P r mem' := by
  iintro hγ hL hs hm hv hk hr
  iapply asm_link_right_handler_Syscall (π := TPi γ) (γ := δ) $$ hL
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ
  ieval (unfold echo_syscall_write)
  iexists args,mem,a
  isplit
  · ipureintro; exact ha
  isplit
  · ipureintro; exact ⟨h₁,h₂⟩
  ieval (simp only [List.map_cons,List.map_nil,(sys_cell _ _).to_eq])
  iframe hm hv
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_out γ $$ hγ
  iintro %e hγ
  iapply asm_link_waiting_intro_SyscallRet
  simp only [ts_all_ex]
  iintro %r %mem'
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in_continue γ $$ hγ
  iintro %he hγ
  subst e
  iexists r,mem'
  imod hγ with hγ
  iintro hm hv
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ !>
  iapply asm_link_recv_intro_SyscallRet_right (π := TPi γ) (γ := δ) $$ hr
  iintro hL %ret %m
  imod hL with hL
  iintro %he
  cases he
  iapply hk $$ %r %mem' hγ hL hs hm hv

end syscalls

private theorem seq_one (a : Int) : seqZ a (1 : Nat) = [a] := by
  change [0 + a] = [a]
  rw [Int.zero_add]

private theorem tmp_sub : Tmp ⊆+ r2a_tmp_registers :=
  Submseteq.iff_subperm.mpr (List.Sublist.subperm (by decide))

private theorem saved_sub : [SP] ⊆+ saved_registers :=
  Submseteq.iff_subperm.mpr (List.Sublist.subperm (by decide))

section calls
variable [RecGS GF] [AsmGS GF]
local notation "Regs" => GMap Ident Int

private abbrev caller (π : DSHandler GF true Tgt (mtrans (rec_mod_lang (GF := GF))))
    (Φ : RecExpr → IProp GF) :=
  rec_waiting π (iprop(∀ e, rec_ev_sel true e -∗
    |~[(¿ e) @ π]~> |~[- @ π]~> ∃ v h' ς', ⌜e = ERReturn v h' ς'⌝ ∗ rec_inv h' ∗ Φ (Val v)))

private abbrev stack (rs : Regs) := [R2AI false (rs !!! LR) rs]

private theorem jump_back (γ : simNames A B) (δ : linkNames A) (ρ : PP rec_trans.{1}) (ω : SN)
    (regs rs rs' : Regs) (x : UPred rec_to_asmUR) (ssz : Nat) (z : Int)
    (Φ : RecExpr → IProp GF) (ls : List Loc) (P : IProp GF)
    (hlr : regs !!! LR ∈ A) :
    let πl := LPi γ δ
    let πr := RPi γ δ
    let πe := prepost_handler πl ρ ω;
    ⊢ Γ_tgt γ none -∗ Γ_link_in (TPi γ) none -∗
      (πl ⤆ prepost_waiting πl ρ (R2A (R2AI true (regs !!! LR) regs :: stack rs') rs) x) -∗
      (πe ⤆ caller πe Φ) -∗ ⌈x @ᵂ sat ω⌉ -∗
      PC ↦ᵣ (regs !!! LR) -∗ (regs !!! LR) ↪ₐ none -∗
      LR ↦ᵣ (regs !!! LR) -∗ SP ↦ᵣ (regs !!! SP) -∗ RZero ↦ᵣ z -∗
      (∀ regs', asm_reg_auth regs' -∗ reg_col r2a_tmp_registers regs' ∗ asm_reg_auth regs') -∗
      (([∗list] r ∈ [SP], r ↦ᵣ (regs !!! r)) -∗ reg_col saved_registers regs) -∗
      ⌈r2a_mem_stack (regs !!! SP) ssz @ᵂ sat ω⌉ -∗ r2a_exchange ω ls -∗
      (∀ m, r2a_exchange ω ls -∗ asm_mem_inv m ==∗ r2a_exchange ω [] ∗ P ∗ asm_mem_inv m) -∗
      (P -∗ control γ δ ω -∗ Φ (Val (ValNum z))) -∗
      sim_gen_expr (Λ := asm_mod_lang (GF := GF)) πr [] (fun _ => iprop(False)) := by
  intro πl πr πe
  iintro hγ hL hl he hx hpc hnone h30 hsp h0 htmp hsaved hstack hex hsync hk
  iapply sim_gen_asm_Jump_external πr _ $$ hpc hnone
  iintro %mem %new hm hra hpc !>
  iapply switch_mod_redirect $$ hl
  iintro hr
  ihave %hpc' := asm_reg_mapsto_lookup _ _ _ $$ hra hpc
  ihave %hsp' := asm_reg_mapsto_lookup _ _ _ $$ hra hsp
  iapply asm_link_right_handler_Jump_left (π := TPi γ) (γ := δ) _ _ _ (hpc'.symm ▸ hlr) $$ hL
  iintro hL
  iapply r2a_waiting_tgt_intro_Return
  iintro %e
  iapply switch_mod_bupd
  imod hL with hL
  iintro %heq
  subst e
  imod hsync $$ %mem hex hm with ⟨hex,hp,hm⟩
  imodintro
  ihave ⟨htmp,hra⟩ := htmp $$ %new hra
  ihave hsaved := hsaved $$ [hsp]
  · rw [bigSepL_singleton.to_eq]
    iexact hsp
  iexists new,mem,ssz,ValNum z,z
  iframe h0 hpc h30 htmp hsaved hm hra hstack hex
  isplit
  · ipureintro; rfl
  isplit
  · simp only [r2a_val_rel]
    itrivial
  imodintro
  iframe hx
  iintro %x' %h' %s hc hi
  cases s
  imodintro
  iapply prepost_recv_switch_intro (π := πl) $$ he
  iintro hP
  unfold caller
  iapply rec_gen_waiting_mod_intro_Return
  iintro %e -
  imod hP with hP
  iintro %heq !>
  subst e
  iexists ValNum z,h',()
  iframe hi
  isplit
  · ipureintro; rfl
  iapply hk $$ hp
  unfold control
  iexists x',new,rs'
  iframe

omit [DimsumGS GF] [RecGS GF] [SatG GF rec_to_asmUR] in
private theorem restore_tmp (v₁ v₂ v₈ v₉ : Int) (K : Regs → IProp GF) :
    ⊢ (∀ rs, asm_reg_auth rs -∗ ([∗list] r ∈ Tmp, r ↦ᵣ?) -∗ K rs) -∗
      ι"R1" ↦ᵣ v₁ -∗ ι"R2" ↦ᵣ v₂ -∗ ι"R8" ↦ᵣ v₈ -∗ ι"R9" ↦ᵣ v₉ -∗
      ∀ rs, asm_reg_auth rs -∗ K rs := by
  iintro h h1 h2 h8 h9 %rs ha
  iapply h $$ %rs ha
  simp only [bigSepL_cons.to_eq,bigSepL_nil.to_eq]
  iframe

private theorem run_getc (γ : simNames A B) (δ : linkNames A) (ρ : PP rec_trans.{1}) (ω : SN)
    (full : GMap Ident Int) (code : GMap Int asm_instr) (Φ : RecExpr → IProp GF)
    (hf : full !! ι"getc" = some getc_addr) (hB : getc_addr ∈ B) (hcode : getc_asm ⊆ code)
    (hout : ∀ a, a ∈ A → code !! a = none) :
    let πe := EPi γ δ ρ ω;
    ⊢ ι"getc" ↪ none -∗ asm_instrs_auth code -∗ ⌈r2a_f2i_full full @ᵂ sat ω⌉ -∗
      invariant γ δ ω () -∗
      (∀ z, control γ δ ω -∗ (SPi γ ⤆ Write γ z) -∗ Φ (Val (ValNum z))) -∗
      sim_gen_expr (Λ := rec_mod_lang (GF := GF)) πe (Call (Val (ValFn ι"getc")) []) Φ := by
  intro πe
  let πl := LPi γ δ
  let πr := RPi γ δ
  iintro #hf #hcode #hfull hinv hk
  ieval (unfold invariant control) at hinv
  icases hinv with ⟨⟨%x,%rs,%rs',hγ,hL,hP,hc,hr⟩,hs⟩
  iapply sim_gen_rec_Call_external πe _ _ _ [] $$ hf
  iintro %h %s hi !> he
  cases s
  iapply r2a_tgt_out_Call (π := πl) (γ := ρ) (γs := ω) $$ hP hc hi
  iintro %regs %mem %ssz %x' %hpc %hlr hpc h0 h30 hm hra htmp hsaved hstack hex - #hf2i hx
  iapply switch_mod_redirect $$ hr
  iintro hl
  ihave %hget := r2a_f2i_full_singleton _ _ _ _ $$ hfull hf2i
  rw [hf] at hget
  have hpc' := (Option.some.inj hget).symm
  iapply asm_link_left_handler_Jump_right (π := TPi γ) (γ := δ) _ _ _ (hpc'.symm ▸ hB) hpc $$ hL
  iintro hL
  iapply sim_gen_asm_waiting_intro_Jump
  simp only [ts_all_ex,ts_wand_star]
  iintro %regs' %mem' %instr -
  imod hL with hL
  iintro %heq
  cases heq
  ihave ⟨htmp,ht⟩ := reg_col_acc_sublist_tmp _ _ _ tmp_sub $$ htmp
  ihave ⟨hsaved,hsp⟩ := reg_col_acc_sublist _ _ _ saved_sub $$ hsaved
  ieval (simp only [bigSepL_cons.to_eq,bigSepL_nil.to_eq]) at ht
  icases ht with ⟨h1,h2,h8,h9,-⟩
  ieval (simp only [bigSepL_singleton.to_eq]) at hsp
  ihave ⟨#hpro,#hbody,#hepi⟩ :=
    asm_fn_asm_instrs_auth 1 getc_addr getc_body_instrs code hcode $$ hcode
  ieval (simp only [hpc']) at hpc
  imodintro
  iframe hm hra
  iapply tgt_asm_fn_prologue πr ω _ _ _ _ _ _ (by decide) $$ hpro hex hstack h9 hsp hpc
  iintro %c %hsize hex hstack h9 hsp hpc hcell
  ieval (simp only [seq_one,
    bigSepL_singleton.to_eq]) at hcell
  icases hcell with ⟨%v,hcell⟩
  ihave hget := sim_getc_asm πr $$ [hbody]
  · unfold getc_body_asm
    rw [show getc_body_addr = getc_addr + 2 from rfl]
    iexact hbody
  ieval (unfold asm_spec) at hget
  iapply hget
  iexists regs !!! RZero,regs !!! ι"R1",regs !!! ι"R2",regs !!! ι"R8",v,regs !!! SP - (1 : Nat)
  rw [show getc_body_addr = getc_addr + 2 from rfl]
  iframe hpc h0 h1 h2 h8 hsp hcell
  iintro %args %mem %ha %h₁ %h₂ hm hv
  iapply read_syscall γ δ _ _ _ _ _ ha h₁ h₂ $$ hγ hL hs hm hv
  iintro %r %mem' %z hγ hL hs hm hv
  iexists z
  iframe hm hv
  iintro ⟨%a,%b,%d,hpc,hcell,h0,h1,h2,h8,hsp⟩
  ieval (simp only [show (getc_body_instrs.length : Int) = 6 from rfl]) at hepi
  iapply tgt_asm_fn_epilogue πr ω 1 _ _ _ _ _ (by decide) $$ hepi hex hstack [hcell] hpc hsp h30
  · rw [seq_one,
      bigSepL_singleton.to_eq]
    iexists z
    iexact hcell
  iintro hex hstack hpc h30 hsp
  simp only [Int.sub_add_cancel,Nat.sub_add_cancel hsize]
  ihave htmp := restore_tmp $$ htmp h1 h2 h8 h9
  ihave hnone := asm_instrs_intro _ _ code (hout _ hlr) $$ hcode
  iapply jump_back γ δ ρ ω regs rs rs' x' ssz z Φ [] iprop(emp) hlr
    $$ hγ hL hl he hx hpc hnone h30 hsp h0 htmp hsaved hstack hex []
  · iintro %m hex hm !>
    iframe
  iintro - hctrl
  iapply hk $$ %z hctrl hs

private theorem run_putc (γ : simNames A B) (δ : linkNames A) (ρ : PP rec_trans.{1}) (ω : SN)
    (full : GMap Ident Int) (code : GMap Int asm_instr) (z : Int) (Φ : RecExpr → IProp GF)
    (hf : full !! ι"putc" = some putc_addr) (hB : putc_addr ∈ B) (hcode : putc_asm ⊆ code)
    (hout : ∀ a, a ∈ A → code !! a = none) :
    let πe := EPi γ δ ρ ω;
    ⊢ ι"putc" ↪ none -∗ asm_instrs_auth code -∗ ⌈r2a_f2i_full full @ᵂ sat ω⌉ -∗
      control γ δ ω -∗ (SPi γ ⤆ Write γ z) -∗
      ▷ₒ (∀ v, invariant γ δ ω () -∗ Φ (Val (ValNum v))) -∗
      sim_gen_expr (Λ := rec_mod_lang (GF := GF)) πe
        (Call (Val (ValFn ι"putc")) [Val (ValNum z)]) Φ := by
  intro πe
  let πl := LPi γ δ
  let πr := RPi γ δ
  iintro #hf #hcode #hfull hctrl hs hk
  ieval (unfold control) at hctrl
  icases hctrl with ⟨%x,%rs,%rs',hγ,hL,hP,hc,hr⟩
  iapply sim_gen_rec_Call_external πe _ _ _ [ValNum z] $$ hf
  iintro %h %s hi !> he
  cases s
  iapply r2a_tgt_out_Call (π := πl) (γ := ρ) (γs := ω) $$ hP hc hi
  iintro %regs %mem %ssz %x' %hpc %hlr hpc h0 h30 hm hra htmp hsaved hstack hex hargs #hf2i hx
  iapply switch_mod_redirect $$ hr
  iintro hl
  ieval (simp only [bigSepL_singleton.to_eq,r2a_val_rel]) at hargs
  icases hargs with %hz
  change regs !!! RZero = z at hz
  subst z
  ihave %hput := r2a_f2i_full_singleton _ _ _ _ $$ hfull hf2i
  rw [hf] at hput
  have hpc' := (Option.some.inj hput).symm
  iapply asm_link_left_handler_Jump_right (π := TPi γ) (γ := δ) _ _ _ (hpc'.symm ▸ hB) hpc $$ hL
  iintro hL
  iapply sim_gen_asm_waiting_intro_Jump
  simp only [ts_all_ex,ts_wand_star]
  iintro %regs' %mem' %instr -
  imod hL with hL
  iintro %heq
  cases heq
  ihave ⟨htmp,ht⟩ := reg_col_acc_sublist_tmp _ _ _ tmp_sub $$ htmp
  ihave ⟨hsaved,hsp⟩ := reg_col_acc_sublist _ _ _ saved_sub $$ hsaved
  ieval (simp only [bigSepL_cons.to_eq,bigSepL_nil.to_eq]) at ht
  icases ht with ⟨h1,h2,h8,h9,-⟩
  ieval (simp only [bigSepL_singleton.to_eq]) at hsp
  ihave ⟨#hpro,#hbody,#hepi⟩ :=
    asm_fn_asm_instrs_auth 1 putc_addr putc_body_instrs code hcode $$ hcode
  ieval (simp only [hpc']) at hpc
  imodintro
  iframe hm hra
  iapply tgt_asm_fn_prologue πr ω _ _ _ _ _ _ (by decide) $$ hpro hex hstack h9 hsp hpc
  iintro %c %hsize hex hstack h9 hsp hpc hcell
  ieval (simp only [seq_one,
    bigSepL_singleton.to_eq]) at hcell
  icases hcell with ⟨%v,hcell⟩
  ihave hput := sim_putc_asm πr $$ [hbody]
  · unfold putc_body_asm
    rw [show putc_body_addr = putc_addr + 2 from rfl]
    iexact hbody
  ieval (unfold asm_spec) at hput
  iapply hput
  iexists regs !!! RZero,regs !!! ι"R1",regs !!! ι"R2",regs !!! ι"R8",v,regs !!! SP - (1 : Nat)
  rw [show putc_body_addr = putc_addr + 2 from rfl]
  iframe hpc h0 h1 h2 h8 hsp hcell
  iintro %args %mem %ha %h₁ %h₂ hm hv
  iapply write_syscall γ δ _ _ _ _ _ ha h₁ h₂ $$ hγ hL hs hm hv
  iintro %r %mem' hγ hL hs hm hcell
  iframe hm
  iintro ⟨%z,%a,%b,%d,hpc,h0,h1,h2,h8,hsp⟩
  ieval (simp only [show (putc_body_instrs.length : Int) = 6 from rfl]) at hepi
  iapply tgt_asm_fn_epilogue πr ω 1 _ _ _ _ _ (by decide) $$ hepi hex hstack [hcell] hpc hsp h30
  · rw [seq_one,
      bigSepL_singleton.to_eq]
    iexists regs !!! RZero
    iexact hcell
  iintro hex hstack hpc h30 hsp
  simp only [Int.sub_add_cancel,Nat.sub_add_cancel hsize]
  ihave htmp := restore_tmp $$ htmp h1 h2 h8 h9
  ihave hnone := asm_instrs_intro _ _ code (hout _ hlr) $$ hcode
  iapply jump_back γ δ ρ ω regs rs rs' x' ssz z Φ [] iprop(emp) hlr
    $$ hγ hL hl he hx hpc hnone h30 hsp h0 htmp hsaved hstack hex []
  · iintro %m hex hm !>
    iframe
  iintro - hctrl
  iapply hk $$ %z
  unfold invariant
  iframe

end calls

local notation "Echo" => ({(echo_wrapped_addr)} : GSet Int)
local notation "Right" m:max => ((FiniteMap.dom_set m ∪ FiniteMap.dom_set putc_asm) : GSet Int)

private theorem putc_entry (m : GMap Int asm_instr) : putc_addr ∈ Right m := by
  apply mem_union.mpr
  right
  rw [putc_asm,in_dom_asm_fn]
  decide

private theorem getc_entry : getc_addr ∈ Right getc_asm := by
  apply mem_union.mpr
  left
  rw [getc_asm,in_dom_asm_fn]
  decide

private theorem getc_putc_disjoint : getc_asm ##ₘ putc_asm := by
  rintro a ⟨hg,hp⟩
  rw [getc_asm,asm_fn_lookup_is_Some] at hg
  rw [putc_asm,asm_fn_lookup_is_Some] at hp
  have he : (getc_body_instrs.length : Int) = 6 := rfl
  unfold getc_addr at hg
  unfold putc_addr at hp
  omega

private theorem getc_putc_outside (a : Int) (ha : a ∈ Echo) :
    (getc_asm ∪ₘ putc_asm) !! a = none := by
  obtain rfl := mem_singleton.mp ha
  rw [lookup_union_None,getc_asm,putc_asm,asm_fn_lookup_None,asm_fn_lookup_None]
  decide

@[rocq_alias dimsum.examples.iris.echo.echo_asm_speclang.echo_linked_getc_putc_refines_echo_syscall]
theorem echo_linked_getc_putc_refines_echo_syscall [AsmPreGS GF] (rGS : RecGS GF) :
    ⊢ rec_state_interp (gs := rGS) (rec_init.{1} echo_prog) none -∗
      asm_link Echo (Right getc_asm) echo_wrapped_mod.{1} (asm_mod.{1} (getc_asm ∪ₘ putc_asm)) ⪯¿¡
        SrcMod Echo := by
  letI : RecGS GF := rGS
  refine enter (GF := GF) Echo (Right getc_asm) (<[ι"echo" := echo_wrapped_addr]>∅)
    echo_f2i echo_prog (getc_asm ∪ₘ putc_asm) ?_ (mem_singleton.mpr rfl) ?_ ?_ ?_ ?_
  · exact get?_insert_eq rfl
  · exact get?_insert_eq rfl
  · exact (map_singleton_subseteq_l _ _ _).mpr (get?_insert_eq rfl)
  · intro f i hi he
    obtain rfl := mem_singleton.mp hi
    simp only [echo_f2i,get?_insert_some_iff,get?_empty] at he
    rcases he with ⟨rfl,_⟩ | ⟨_,⟨_,h⟩ | ⟨_,⟨_,h⟩ | ⟨_,h⟩⟩⟩
    · exact get?_insert_eq rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · contradiction
  intro ag γ δ ρ ω πe
  iintro #hf #hcode #hfull - %Φ hloop hinv
  unfold echo_step rec_hoare
  iintro %es %Φ₁ ⟨%he,hret⟩
  subst es
  iapply run_getc γ δ ρ ω echo_f2i _ Φ₁
    (by rw [echo_f2i,get?_insert_ne (by decide),get?_insert_eq rfl])
    getc_entry (map_union_subseteq_l _ putc_asm) getc_putc_outside $$ [] hcode hfull hinv
  · iapply rec_fn_intro _ _ echo_prog _ $$ hf
    rw [echo_prog,get?_insert_ne (by decide),get?_empty]
  iintro %z hctrl hs
  iapply hret
  iintro %es %Φ₂ ⟨%he,hret⟩
  subst es
  iapply run_putc γ δ ρ ω echo_f2i _ z Φ₂
    (by rw [echo_f2i,get?_insert_ne (by decide),get?_insert_ne (by decide),get?_insert_eq rfl])
    (putc_entry getc_asm) (map_union_subseteq_r _ _ getc_putc_disjoint) getc_putc_outside
    $$ [] hcode hfull hctrl hs
  · iapply rec_fn_intro _ _ echo_prog _ $$ hf
    rw [echo_prog,get?_insert_ne (by decide),get?_empty]
  iintro !> %v hi
  iapply hret
  iapply hloop $$ %() hi

section readCall
variable [RecGS GF] [AsmGS GF]

private theorem run_read (γ : simNames A B) (δ : linkNames A) (ρ : PP rec_trans.{1}) (ω : SN)
    (full : GMap Ident Int) (code : GMap Int asm_instr) (l : Loc) (v : RecVal) (Φ : RecExpr → IProp GF)
    (hf : full !! ι"read" = some read_addr) (hB : read_addr ∈ B) (hcode : read_asm ⊆ code)
    (hout : ∀ a, a ∈ A → code !! a = none) :
    let πe := EPi γ δ ρ ω;
    ⊢ ι"read" ↪ none -∗ asm_instrs_auth code -∗ ⌈r2a_f2i_full full @ᵂ sat ω⌉ -∗
      invariant γ δ ω () -∗ l ↦ v -∗
      (∀ r z, l ↦ ValNum z -∗ control γ δ ω -∗ (SPi γ ⤆ Write γ z) -∗ Φ (Val (ValNum r))) -∗
      sim_gen_expr (Λ := rec_mod_lang (GF := GF)) πe (Call (Val (ValFn ι"read"))
        [Val (ValNum 0),Val (ValLoc l ()),Val (ValNum 1)]) Φ := by
  intro πe
  let πl := LPi γ δ
  let πr := RPi γ δ
  iintro #hf #hcode #hfull hinv hv hk
  ieval (unfold invariant control) at hinv
  icases hinv with ⟨⟨%x,%rs,%rs',hγ,hL,hP,hc,hr⟩,hs⟩
  iapply sim_gen_rec_Call_external πe _ _ _ [ValNum 0,ValLoc l (),ValNum 1] $$ hf
  iintro %h %s hi !> he
  cases s
  iapply r2a_tgt_out_Call (π := πl) (γ := ρ) (γs := ω) $$ hP hc hi
  iintro %regs %mem %ssz %x' %hpc %hlr hpc h0 h30 hm hra htmp hsaved hstack hex hargs #hf2i hx
  iapply switch_mod_redirect $$ hr
  iintro hl
  ihave %hread := r2a_f2i_full_singleton _ _ _ _ $$ hfull hf2i
  rw [hf] at hread
  have hpc' := (Option.some.inj hread).symm
  iapply asm_link_left_handler_Jump_right (π := TPi γ) (γ := δ) _ _ _ (hpc'.symm ▸ hB) hpc $$ hL
  iintro hL
  iapply sim_gen_asm_waiting_intro_Jump
  simp only [ts_all_ex,ts_wand_star]
  iintro %regs' %mem' %instr -
  imod hL with hL
  iintro %heq
  cases heq
  ihave ⟨htmp,ht⟩ := reg_col_acc_sublist_tmp _ _ _ tmp_sub $$ htmp
  ihave ⟨hsaved,hsp⟩ := reg_col_acc_sublist _ _ _ saved_sub $$ hsaved
  ieval (simp only [bigSepL_cons.to_eq,bigSepL_nil.to_eq]) at ht
  icases ht with ⟨h1,h2,h8,h9,-⟩
  ieval (simp only [bigSepL_singleton.to_eq]) at hsp
  ihave #hbody := asm_subseteq_instrs_big_intro read_asm code hcode $$ hcode
  ieval (simp only [bigSepL_cons.to_eq,r2a_val_rel]) at hargs
  icases hargs with ⟨%hz,⟨%base,%hb,#hshared⟩,%hlen,-⟩
  change regs !!! RZero = 0 at hz
  change regs !!! ι"R1" = base + l.2 at hb
  change regs !!! ι"R2" = 1 at hlen
  imod r2a_exchange_heap_ptsto l [] base v mem (by simp)
    $$ hshared hex hm hv with ⟨%u,hex,hcell,-,hm⟩
  imodintro
  iframe hm hra
  ihave hread := sim_read_asm πr $$ hbody
  ieval (unfold asm_spec) at hread
  iapply hread
  iexists regs !!! PC,regs !!! RZero,regs !!! ι"R8",regs !!! ι"R1",
    regs !!! ι"R2",regs !!! LR,[u]
  isplit
  · ipureintro; exact hpc'
  isplit
  · ipureintro; exact hz
  isplit
  · ipureintro; exact hlen
  iframe hpc h0 h1 h2 h8 h30
  rw [hb,hlen,(read_cell _ _).to_eq]
  iframe hcell
  iintro %args %mem %ha %h₁ %h₂ hm hv
  iapply read_syscall γ δ _ _ _ _ _ ha h₁ h₂ $$ hγ hL hs hm hv
  iintro %r %mem' %z hγ hL hs hm hv
  iexists [z]
  rw [(read_cell _ _).to_eq]
  iframe hm hv
  isplit
  · ipureintro; rfl
  iintro ⟨%a,%b,%d,hpc,h0,h1,h2,h8,h30,hcell⟩
  ieval (simp only [(read_cell _ _).to_eq]) at hcell
  ihave htmp := restore_tmp $$ htmp h1 h2 h8 h9
  ihave hnone := asm_instrs_intro _ _ code (hout _ hlr) $$ hcode
  iapply jump_back γ δ ρ ω regs rs rs' x' ssz r Φ [l] iprop(l ↦ ValNum z) hlr
    $$ hγ hL hl he hx hpc hnone h30 hsp h0 htmp hsaved hstack hex [hcell]
  · iintro %m hex hm
    iapply r2a_exchange_mem_ptsto base (ValNum z) l [] z m $$ hshared [] hex hm hcell
    simp only [r2a_val_rel]
    itrivial
  iintro hv hctrl
  iapply hk $$ %r %z hv hctrl hs

end readCall

@[rocq_alias dimsum.examples.iris.echo.echo_asm_speclang.echo_getc_f2i]
def echo_getc_f2i : GMap Ident Int :=
  <[ι"echo" := echo_wrapped_addr]> (<[ι"getc" := getc_wrapped_addr]>
    (<[ι"read" := read_addr]> (<[ι"putc" := putc_addr]>∅)))

local notation "Both" => (Echo ∪ ({(getc_wrapped_addr)} : GSet Int))
local notation "Small" => (echo_prog ∪ₘ getc_prog)
local notation "Entries" =>
  (<[ι"echo" := echo_wrapped_addr]> (<[ι"getc" := getc_wrapped_addr]>∅) : GMap Ident Int)

@[rocq_alias dimsum.examples.iris.echo.echo_asm_speclang.small_linked_wrapped_mod]
def small_linked_wrapped_mod.{s} : Module.{s,0} asm_event :=
  rec_to_asm Both Entries ∅ ∅ (rec_mod Small)

private theorem read_entry : read_addr ∈ Right read_asm := by
  apply mem_union.mpr
  left
  rw [mem_dom_set,read_asm,deep_to_asm_instrs_is_Some]
  decide

private theorem read_putc_disjoint : read_asm ##ₘ putc_asm := by
  rintro a ⟨hr,hp⟩
  rw [read_asm,deep_to_asm_instrs_is_Some] at hr
  rw [putc_asm,asm_fn_lookup_is_Some] at hp
  simp only [read_addr,List.length_cons,List.length_nil] at hr
  unfold putc_addr at hp
  omega

private theorem read_putc_outside (a : Int) (ha : a ∈ Both) :
    (read_asm ∪ₘ putc_asm) !! a = none := by
  simp only [mem_union,mem_singleton] at ha
  rcases ha with rfl | rfl <;>
    rw [lookup_union_None,read_asm,deep_to_asm_instrs,lookup_map_seqZ_None,putc_asm,asm_fn_lookup_None] <;>
    decide

private theorem entries_sub : PartialMap.submap Entries echo_getc_f2i := by
  intro f i h
  simp only [get?_insert_some_iff,get?_empty] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨hne,⟨rfl,rfl⟩ | ⟨_,h⟩⟩
  · exact get?_insert_eq rfl
  · rw [echo_getc_f2i,get?_insert_ne hne,get?_insert_eq rfl]
  · contradiction

private theorem entries_full (f : Ident) (i : Int) (hi : i ∈ Both)
    (hf : echo_getc_f2i !! f = some i) : Entries !! f = some i := by
  simp only [echo_getc_f2i,get?_insert_some_iff,get?_empty] at hf
  rcases hf with ⟨rfl,rfl⟩ | ⟨hne,⟨rfl,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨_,h⟩⟩⟩⟩
  · exact get?_insert_eq rfl
  · rw [get?_insert_ne hne,get?_insert_eq rfl]
  · exact absurd hi (by rw [mem_union,mem_singleton,mem_singleton]; decide)
  · exact absurd hi (by rw [mem_union,mem_singleton,mem_singleton]; decide)
  · contradiction

@[rocq_alias dimsum.examples.iris.echo.echo_asm_speclang.echo_getc_linked_read_putc_refines_echo_syscall]
theorem echo_getc_linked_read_putc_refines_echo_syscall [AsmPreGS GF] (rGS : RecGS GF) :
    ⊢ rec_state_interp (gs := rGS) (rec_init.{1} Small) none -∗
      asm_link Both (Right read_asm) small_linked_wrapped_mod.{1} (asm_mod.{1} (read_asm ∪ₘ putc_asm)) ⪯¿¡
        SrcMod Both := by
  letI : RecGS GF := rGS
  refine enter (GF := GF) Both (Right read_asm) Entries echo_getc_f2i Small (read_asm ∪ₘ putc_asm)
    ?_ (mem_union.mpr (.inl (mem_singleton.mpr rfl))) (get?_insert_eq rfl) entries_sub entries_full ?_
  · rw [echo_prog,lookup_union,get?_insert_eq rfl]
    rfl
  intro ag γ δ ρ ω πe
  iintro #hf #hcode #hfull - %Φ hloop hinv
  unfold echo_step
  ihave hg := sim_getc πe $$ []
  · iapply rec_fn_intro _ _ Small _ $$ hf
    simp only [echo_prog,getc_prog,lookup_union,get?_insert,ite_true]
    rfl
  ieval (unfold getc_hoare) at hg
  iapply rec_hoare_wand $$ hg
  iintro %Φ₁ %es ⟨%he,hret⟩
  subst es
  isplit
  · ipureintro; rfl
  unfold read_hoare rec_hoare
  iintro %es %Φr ⟨%l,%vs,%he,hvs,%hl,hΦr⟩
  subst es
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (show vs.length = 1 by omega)
  rw [(single_cell _ _).to_eq]
  iapply run_read γ δ ρ ω echo_getc_f2i _ l v Φr
    (by rw [echo_getc_f2i,get?_insert_ne (by decide),get?_insert_ne (by decide),get?_insert_eq rfl])
    read_entry (map_union_subseteq_l _ putc_asm) read_putc_outside $$ [] hcode hfull hinv hvs
  · iapply rec_fn_intro _ _ Small _ $$ hf
    simp only [echo_prog,getc_prog,lookup_union,get?_insert]
    rfl
  iintro %r %z hv hctrl hs
  iapply hΦr
  iexists [z]
  ieval (simp only [List.map_cons,List.map_nil,(single_cell _ _).to_eq])
  iframe hv
  isplit
  · ipureintro; rfl
  iintro %v %hev
  have hv : ValNum z = v := List.cons.inj hev |>.1
  subst v
  iapply hret
  iintro %es %Φ₂ ⟨%he,hret⟩
  subst es
  iapply run_putc γ δ ρ ω echo_getc_f2i _ z Φ₂
    (by rw [echo_getc_f2i,get?_insert_ne (by decide),get?_insert_ne (by decide),
          get?_insert_ne (by decide),get?_insert_eq rfl])
    (putc_entry read_asm) (map_union_subseteq_r _ _ read_putc_disjoint) read_putc_outside
    $$ [] hcode hfull hctrl hs
  · iapply rec_fn_intro _ _ Small _ $$ hf
    simp only [echo_prog,getc_prog,lookup_union,get?_insert]
    rfl
  iintro !> %v hi
  iapply hret
  iapply hloop $$ %() hi

@[rocq_alias dimsum.examples.iris.echo.echo_asm_speclang.echo_linked_getc_putc_trefines_echo_syscall]
theorem echo_linked_getc_putc_trefines_echo_syscall :
    trefines (asm_link Echo (Right getc_asm) echo_wrapped_mod.{1}
      (asm_mod.{1} (getc_asm ∪ₘ putc_asm))) (SrcMod Echo) := by
  let G := toBundled («dimsumΣ».{1} ++
    («recΣ».{2} ++ («asmΣ».{2} ++ «satLiftΣ».{0,2} rec_to_asmUR)))
  letI : VisNoAng (SrcMod Echo).m_trans := spec_vis_no_all asm_event Unit
  apply sim_io_adequacy G AsmEvent
  intro inv ord
  letI : DimsumGS G := ⟨inv,ord,inferInstance⟩
  imod recgs_alloc echo_prog with ⟨%g,hi,hf⟩
  imodintro
  iapply echo_linked_getc_putc_refines_echo_syscall g
  simp only [rec_state_interp,rec_init]
  iframe

@[rocq_alias dimsum.examples.iris.echo.echo_asm_speclang.echo_getc_linked_read_putc_trefines_echo_syscall]
theorem echo_getc_linked_read_putc_trefines_echo_syscall :
    trefines (asm_link Both (Right read_asm) small_linked_wrapped_mod.{1}
      (asm_mod.{1} (read_asm ∪ₘ putc_asm))) (SrcMod Both) := by
  let G := toBundled («dimsumΣ».{1} ++
    («recΣ».{2} ++ («asmΣ».{2} ++ «satLiftΣ».{0,2} rec_to_asmUR)))
  letI : VisNoAng (SrcMod Both).m_trans := spec_vis_no_all asm_event Unit
  apply sim_io_adequacy G AsmEvent
  intro inv ord
  letI : DimsumGS G := ⟨inv,ord,inferInstance⟩
  imod recgs_alloc Small with ⟨%g,hi,hf⟩
  imodintro
  iapply echo_getc_linked_read_putc_refines_echo_syscall g
  simp only [rec_state_interp,rec_init]
  iframe

end Refinements

end EchoAsmSpeclang

end

end DimSum.Examples
