/-
DimSum, dimsum_examples/iris/buffer.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

import DimSum.Examples.Iris.Asm
import DimSum.Examples.Iris.Rec
import DimSum.Examples.Iris.RecToAsm
import DimSum.Examples.RecToAsm2
public import DimSum.Examples.Iris.Echo.EchoProgs
public import DimSum.Examples.Compiler.Compiler
import DimSum.Examples.Iris.Echo.Proofs
import DimSum.Examples.Iris.WrapperProofs
import DimSum.Iris.Adapter.BigOp

/-! Read a zero-terminated buffer in assembly, sum it in Rec and verify the compiled link. -/

@[expose] public section

namespace DimSum.Examples

noncomputable section
namespace Buffer

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS DimSum.IrisAdapter
open scoped DimSum.Hotpot
local stepindex Nat
attribute [local instance] default_rec_label_params
local prefix:max "ι" => Ident.ofString

open EchoProofs WrapperProofs
local notation "PC" => Ident.ofString "PC"
local notation "SP" => Ident.ofString "SP"
local notation "RZero" => Ident.ofString "R0"
local notation "ROne" => Ident.ofString "R1"
local notation "RTwo" => Ident.ofString "R2"
local notation "REight" => Ident.ofString "R8"
local notation "LR" => Ident.ofString "R30"
local notation "R3" => ι"R3"
local notation "R4" => ι"R4"
local notation "Mem" => GMap Int (Option Int)
local notation "Regs" => GMap Ident Int
universe s

@[rocq_alias dimsum.examples.iris.buffer.buffer_base_addr]
def buffer_base_addr : Int := 1000
@[rocq_alias dimsum.examples.iris.buffer.main_base_addr]
def main_base_addr : Int := 2000
@[rocq_alias dimsum.examples.iris.buffer.hash_base_addr]
def hash_base_addr : Int := 3000

@[rocq_alias dimsum.examples.iris.buffer.buffer_asm_instrs]
def buffer_asm_instrs : List DeepAsmInstr :=
  [Astore LR SP (-1), Aadd SP SP (ImmediateOp (-1)),
   Amov R4 RZero, Amov R3 (ImmediateOp 0),
   Astore RZero SP (-1), Aadd SP SP (ImmediateOp (-1)), Aadd R3 R3 (ImmediateOp 1),
   Amov RZero (ImmediateOp 0), Amov ROne SP, Amov RTwo (ImmediateOp 1), Amov REight NR_READ, Asyscall, Aload RZero SP 0,
   Abranch_eq false (ImmediateOp 2) RZero (ImmediateOp 0), Abranch false (ImmediateOp (-10)),
   Amov RZero SP, Aadd RZero RZero R3, Aadd RZero RZero (ImmediateOp (-1)),
   Astore R3 SP (-1), Aadd SP SP (ImmediateOp (-1)), Abranch_link true R4,
   Aload R3 SP 0, Aadd SP SP (ImmediateOp 1), Aadd SP SP R3,
   Aload LR SP 0, Aadd SP SP (ImmediateOp 1), Aret]

@[rocq_alias dimsum.examples.iris.buffer.buffer_asm]
def buffer_asm := deep_to_asm_instrs buffer_base_addr buffer_asm_instrs
@[rocq_alias dimsum.examples.iris.buffer.dom_buffer_asm]
def dom_buffer_asm : GSet Int := FiniteMap.dom_set buffer_asm

local notation "Entries" => (({(main_base_addr)} ∪ {(hash_base_addr)}) : GSet Int)

@[rocq_alias dimsum.examples.iris.buffer.dom_buffer_asm_disjoint]
theorem dom_buffer_asm_disjoint : Entries ## dom_buffer_asm := by
  rintro a ⟨ha,hb⟩
  rw [dom_buffer_asm,mem_dom_set,buffer_asm,deep_to_asm_instrs_is_Some] at hb
  simp only [mem_union,mem_singleton] at ha
  rcases ha with rfl | rfl <;> exact absurd hb (by decide)

@[rocq_alias dimsum.examples.iris.buffer.dom_buffer_asm_def]
theorem dom_buffer_asm_def : dom_buffer_asm = FiniteMap.dom_set buffer_asm := rfl

attribute [irreducible] dom_buffer_asm

@[rocq_alias dimsum.examples.iris.buffer.main_rec]
def main_rec : FnDef :=
  ⟨[],[],[],Call (Val (ValFn ι"read_buffer")) [Val (ValFn ι"hash_buffer")],rfl⟩

@[rocq_alias dimsum.examples.iris.buffer.hash_rec]
def hash_rec : FnDef :=
  ⟨[ι"b"],[],[],
    LetE ι"c" (Load (Var ι"b"))
      (If (BinOp (Var ι"c") EqOp (Val (ValNum 0))) (Var ι"c")
        (BinOp (Var ι"c") AddOp
          (Call (Val (ValFn ι"hash_buffer")) [BinOp (Var ι"b") OffsetOp (Val (ValNum (-1)))]))),rfl⟩

@[rocq_alias dimsum.examples.iris.buffer.main_hash_f2i]
def main_hash_f2i : GMap Ident Int :=
  <[ι"main" := main_base_addr]> (<[ι"hash_buffer" := hash_base_addr]>
    (<[ι"read_buffer" := buffer_base_addr]>∅))

@[rocq_alias dimsum.examples.iris.buffer.main_hash_prog]
def main_hash_prog : GMap Ident FnDef :=
  <[ι"main" := main_rec]> (<[ι"hash_buffer" := hash_rec]>∅)

@[rocq_alias dimsum.examples.iris.buffer.main_hash_wrapped_mod]
def main_hash_wrapped_mod : Module.{s,0} asm_event :=
  rec_to_asm Entries main_hash_f2i ∅ ∅ (rec_mod main_hash_prog)

@[rocq_alias dimsum.examples.iris.buffer.buffer_read_step]
def buffer_read_step (bs : List Int) : spec asm_event Unit (List Int ⊕ List Int) :=
  Spec.bind (TExist (List Int × Mem)) fun x =>
  Spec.bind (TAssert (read_args x.1)) fun _ =>
  Spec.bind (TExist Int) fun a =>
  Spec.bind (TAssert (x.1[1]? = some a ∧ x.1[2]? = some 1)) fun _ =>
  Spec.bind (TVis (Outgoing,EASyscallCall x.1 x.2)) fun _ =>
  Spec.bind (TReceive (fun y : Int × Mem => (Incoming,EASyscallRet y.1 y.2))) fun y =>
  Spec.bind (TAll Int) fun b =>
  Spec.bind (TAssume (y.2 = <[a := some b]>x.2)) fun _ =>
  if b = 0 then TRet (.inr (bs ++ [b])) else TRet (.inl (bs ++ [b]))

abbrev buffer_jump (rs : Regs) (bs : List Int) : spec asm_event Unit void :=
  Spec.bind (TReceive (fun x : Regs × Mem => (Outgoing,EAJump x.1 x.2))) fun y =>
  Spec.bind (TAssert (y.1 !!! PC = rs !!! LR)) fun _ =>
  Spec.bind (TAssert (y.1 !!! RZero = sum_listZ bs)) fun _ =>
  TUb

@[rocq_alias dimsum.examples.iris.buffer.buffer_main_asm_pseudo]
def buffer_main_asm_pseudo (addrs : GSet Int) : spec asm_event Unit void :=
  Spec.bind (TReceive (fun x : Regs × Mem => (Incoming,EAJump x.1 x.2))) fun x =>
  Spec.bind (TAssume (x.1 !!! PC = main_base_addr)) fun _ =>
  Spec.bind (TAssume (x.1 !!! LR ∉ addrs)) fun _ =>
  Spec.bind (TAssume (∃ ssz : Nat, r2a_mem_stack_mem (x.1 !!! SP) ssz ⊆ x.2)) fun _ =>
  Spec.bind (Spec.iter buffer_read_step []) (buffer_jump x.1)

@[rocq_alias dimsum.examples.iris.buffer.zero_terminated]
def zero_terminated (bs : List Int) : Prop := ∃ bs', bs = bs' ++ [0] ∧ 0 ∉ bs'

section Specification
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF] [AsmGS GF]
local bi (IProp GF)
local notation "Lang" => spec_mod_lang (GF := GF) asm_event Unit

abbrev buffer_result (π : DSHandler (GF := GF) true Src (spec_trans asm_event Unit))
    (ret : Int) (bs : List Int) : IProp GF :=
  iprop(∃ rs m, |~[(¡ EAJump rs m) @ π]~> ⌜rs !!! PC = ret⌝ ∗ ⌜rs !!! RZero = sum_listZ bs⌝)

abbrev buffer_read_body (π : DSHandler (GF := GF) true Src (spec_trans asm_event Unit))
    (ret : Int) :
    (List Int → IProp GF) → List Int → IProp GF :=
  ({{ loop bs,
    iprop(∃ args mem a old, ⌜read_args args⌝ ∗ ⌜args[1]? = some a⌝ ∗ ⌜args[2]? = some 1⌝ ∗
      asm_mem_inv mem ∗ a ↦ₐ old ∗
      |~[(¡ EASyscallCall args mem) @ π]~>
      ∃ r mem', |~[(¿ EASyscallRet r mem') @ π]~>
        asm_mem_inv mem' -∗ ∀ b, a ↦ₐ b -∗ |~[- @ π]~>
          if b = 0 then buffer_result π ret (bs ++ [b]) else loop (bs ++ [b])) }})

@[rocq_alias dimsum.examples.iris.buffer.sim_buffer_main_asm_pseudo]
theorem sim_buffer_main_asm_pseudo (addrs : GSet Int) [SpecGS Unit]
    (π : DSHandler (GF := GF) true Src (mtrans Lang)) (Φ : spec asm_event Unit void → IProp GF) :
    ⊢ spec_state.{0,1} () -∗
      (∃ regs mem, |~[(¿ EAJump regs mem) @ π]~>
        ∀ ssz, ⌜regs !!! PC = main_base_addr⌝ -∗ ⌜regs !!! LR ∉ addrs⌝ -∗
        ⌜r2a_mem_stack_mem (regs !!! SP) ssz ⊆ mem⌝ -∗
        |~[- @ π]~> bi_loop (buffer_read_body π (regs !!! LR)) []) -∗
      SRC (buffer_main_asm_pseudo addrs) @ π {{ Φ }} := by
  iintro - ⟨%regs,%mem,hs⟩
  unfold buffer_main_asm_pseudo TReceive
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist (regs,mem)
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with hs
  iapply sim_gen_spec_bind_ret
  iapply sim_src_TAssume
  iintro %hpc
  iapply sim_src_TAssume
  iintro %hlr
  iapply sim_src_TAssume
  iintro %hst
  obtain ⟨ssz,hst⟩ := hst
  iapply sim_gen_expr_None
  imod hs $$ %ssz %hpc %hlr %hst with hs
  iapply bi_loop_ind_fixed (fun bs =>
    iprop(SRC (Spec.bind (Spec.iter buffer_read_step bs) (buffer_jump regs)) @ π {{ Φ }})) _ $$ [] %([]) hs
  iintro !> %loop %bs #ih ⟨%args,%mr,%a,%old,%ha,%h₁,%h₂,hm,hv,hs⟩
  iapply (sim_gen_expr_spec_proper π
    (bind_Proper (unfold_iter buffer_read_step bs) (g := buffer_jump regs)
      (fun _ => spec_equiv_equiv.refl _)) rfl).mpr
  iapply sim_gen_spec_bind_bind
  conv => rhs; arg -2; arg -2; unfold buffer_read_step
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist (args,mr)
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssert _ π _ _ ha
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist a
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssert _ π _ _ ⟨h₁,h₂⟩
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with ⟨%r,%mr',hs⟩
  iapply sim_gen_spec_bind_bind
  conv => rhs; arg -2; arg -2; unfold TReceive
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist (r,mr')
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with hs
  iapply sim_gen_spec_bind_ret
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAll
  iintro %b
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssume
  iintro %he
  dsimp only at he
  subst mr'
  iapply bupd_sim_gen_expr
  imod memUR_update asm_mem_own (some b) mr a (some old) $$ hm hv with ⟨hm,hv⟩
  imodintro
  iapply sim_gen_expr_None
  imod hs $$ hm %b hv with hs
  by_cases hb : b = 0
  · rw [ite_eq_left hb,ite_eq_left hb]
    icases hs with ⟨%rs,%m,hs⟩
    iapply sim_gen_spec_bind_ret
    iapply sim_gen_spec_bind_ret
    unfold buffer_jump TReceive
    iapply sim_gen_spec_bind_bind
    iapply sim_src_TExist (rs,m)
    iapply sim_gen_spec_bind_bind
    iapply sim_gen_TVis
    simp only [ts_ord_later]
    imod hs with ⟨%hpc,%hr⟩
    iapply sim_gen_spec_bind_ret
    iapply sim_src_TAssert _ π _ _ hpc
    iapply sim_src_TAssert _ π _ _ hr
    iapply sim_src_TUb_end
  · rw [ite_eq_right hb,ite_eq_right hb]
    iapply sim_gen_spec_bind_ret
    iapply ih $$ %(bs ++ [b]) hs

end Specification

section RecProofs
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] [RecGS GF]
local bi (IProp GF)
local notation "RecLang" => rec_mod_lang (GF := GF)
local notation "Target" => DSHandler (GF := GF) true Tgt (mtrans RecLang)

private theorem bind_if (π : Target) (a b c : RecExpr) (Φ : RecExpr → IProp GF) :
    ⊢ TGT a @ π {{ x, TGT (If x b c) @ π {{ Φ }} }} -∗ TGT (If a b c) @ π {{ Φ }} :=
  sim_gen_expr_bind (Λ := RecLang) [IfCtx b c] a π Φ

private theorem bind_add (π : Target) (v : RecVal) (a : RecExpr) (Φ : RecExpr → IProp GF) :
    ⊢ TGT a @ π {{ x, TGT (BinOp (Val v) AddOp x) @ π {{ Φ }} }} -∗
      TGT (BinOp (Val v) AddOp a) @ π {{ Φ }} :=
  sim_gen_expr_bind (Λ := RecLang) [BinOpRCtx v AddOp] a π Φ

private theorem bind_arg (π : Target) (v : RecVal) (a : RecExpr) (Φ : RecExpr → IProp GF) :
    ⊢ TGT a @ π {{ x, TGT (Call (Val v) [x]) @ π {{ Φ }} }} -∗
      TGT (Call (Val v) [a]) @ π {{ Φ }} :=
  sim_gen_expr_bind (Λ := RecLang) [CallCtx v [] []] a π Φ

private theorem offset_tail (l : Loc) (k : Nat) :
    l +ₗ (-(↑(k+1) : Int)) = l +ₗ (-1) +ₗ (-(k : Int)) := by
  refine (loc_eq _ _).mpr ⟨rfl,?_⟩
  dsimp only [offset_loc]
  omega

@[rocq_alias dimsum.examples.iris.buffer.sim_hash_buffer]
theorem sim_hash_buffer (π : Target) :
    ⊢ ι"hash_buffer" ↪ some hash_rec -∗
      {{[es ret, ∃ l bs, ⌜es = [Val (ValLoc l ())]⌝ ∗ ⌜zero_terminated bs⌝ ∗
          ([∗list] i ↦ v ∈ bs, (l +ₗ (-(i : Int))) ↦ ValNum v) ∗ ret (l,bs)]}}
        ι"hash_buffer" @ π
      {{[x v, ⌜v = ValNum (sum_listZ x.2)⌝ ∗
          ([∗list] i ↦ v ∈ x.2, (x.1 +ₗ (-(i : Int))) ↦ ValNum v)]}} := by
  iintro #hf
  iapply rec_hoare_ctx
  iintro #hc
  iapply ord_loeb _ $$ hc
  unfold rec_hoare
  iintro !> #ih %es %Φ ⟨%l,%bs,%he,%hz,hm,hΦ⟩
  subst es
  obtain ⟨bs,rfl,hn⟩ := hz
  iapply sim_tgt_rec_Call_internal π _ hash_rec _ _ [ValLoc l ()] rfl $$ hf
  iintro %s !>
  cases s
  simp only [hash_rec,subst_static,subst_l,List.map_nil]
  iapply sim_tgt_rec_AllocA π _ _ [] (by simp)
  iintro %ls - hb !>
  simp only [List.map_nil]
  ihave %hlen := bigSepL2_length $$ hb
  have hnil := List.length_eq_zero_iff.mp (show ls.length = 0 from hlen)
  subst ls
  iclear hb
  simp (config := { decide := true }) only [subst,subst_l,subst_mapArgs,List.map_nil,List.map_cons,
    ite_true,ite_false]
  iapply bind_let π
  cases bs with
  | nil =>
    simp only [List.nil_append,bigSepL_singleton.to_eq,Int.ofNat_zero,Int.neg_zero,offset_loc_0]
    iapply sim_gen_rec_Load π _ l () (ValNum 0) $$ hm
    iintro hm !>
    iapply sim_gen_rec_LetE π
    imodintro
    simp (config := { decide := true }) only [subst,subst_mapArgs,List.map_cons,List.map_nil,ite_true]
    iapply bind_if π
    iapply sim_gen_rec_BinOp π _ _ _ (ValBool true) _ rfl
    imodintro
    iapply sim_gen_rec_If π
    imodintro
    rw [ite_eq_left rfl]
    iapply sim_gen_expr_stop
    iexists ValNum 0
    isplit
    · ipureintro; rfl
    rw [bigSepL2_nil.to_eq,emp_sep.to_eq]
    iintro -
    iapply hΦ
    isplit
    · ipureintro; rfl
    iexact hm
  | cons b bs =>
    simp only [List.cons_append,bigSepL_cons.to_eq,Int.ofNat_zero,Int.neg_zero,offset_loc_0]
    icases hm with ⟨hv,ht⟩
    iapply sim_gen_rec_Load π _ l () (ValNum b) $$ hv
    iintro hv !>
    iapply sim_gen_rec_LetE π
    imodintro
    simp (config := { decide := true }) only [subst,subst_mapArgs,List.map_cons,List.map_nil,ite_true]
    iapply bind_if π
    iapply sim_gen_rec_BinOp π _ _ _ (ValBool (decide (b = 0))) _ rfl
    imodintro
    iapply sim_gen_rec_If π
    imodintro
    simp only [List.mem_cons,not_or] at hn
    rw [ite_eq_right (show decide (b = 0) ≠ true from fun h => hn.1 (of_decide_eq_true h).symm)]
    iapply bind_add π
    iapply bind_arg π
    iapply sim_gen_rec_BinOp π _ _ _ (ValLoc (l +ₗ (-1)) ()) _ rfl
    imodintro
    iapply ih
    iexists l +ₗ (-1),bs ++ [0]
    isplit
    · ipureintro; rfl
    isplit
    · ipureintro; exact ⟨bs,rfl,hn.2⟩
    isplitl [ht]
    · iapply bigSepL_impl $$ ht
      iintro !> %k %x - hx
      rw [offset_tail]
      iexact hx
    iintro %v ⟨%he,ht⟩
    subst v
    iapply sim_gen_rec_BinOp π _ _ _ (ValNum (b + sum_listZ (bs ++ [0]))) _ rfl
    imodintro
    iexists ValNum (b + sum_listZ (bs ++ [0]))
    isplit
    · ipureintro; rfl
    rw [bigSepL2_nil.to_eq,emp_sep.to_eq]
    iintro -
    iapply hΦ
    isplit
    · ipureintro; rfl
    iframe hv
    iapply bigSepL_impl $$ ht
    iintro !> %k %x - hx
    rw [offset_tail]
    iexact hx

@[rocq_alias dimsum.examples.iris.buffer.sim_main]
theorem sim_main (π : Target) :
    ⊢ ι"main" ↪ some main_rec -∗
      {{[es ret, ⌜es = []⌝ ∗
        {{[es k, ⌜es = [Val (ValFn ι"hash_buffer")]⌝ ∗ k ()]}}
          ι"read_buffer" @ π {{[_ v, ret v]}}]}}
        ι"main" @ π {{[v v', ⌜v = v'⌝]}} := by
  unfold rec_hoare
  iintro #hf %es %Φ ⟨%he,hr⟩
  subst es
  iapply sim_tgt_rec_Call_internal π _ main_rec _ _ [] rfl $$ hf
  iintro %s !>
  cases s
  simp only [main_rec,subst_static,subst_l,List.map_nil]
  iapply sim_tgt_rec_AllocA π _ _ [] (by simp)
  iintro %ls - hb !>
  simp only [List.map_nil]
  ihave %hlen := bigSepL2_length $$ hb
  have hnil := List.length_eq_zero_iff.mp (show ls.length = 0 from hlen)
  subst ls
  iclear hb
  simp only [subst_l]
  iapply hr
  isplit
  · ipureintro; rfl
  iintro %v hk
  iexists v
  isplit
  · ipureintro; rfl
  rw [bigSepL2_nil.to_eq,emp_sep.to_eq]
  iintro -
  iapply hk
  ipureintro
  rfl

end RecProofs

@[rocq_alias dimsum.examples.iris.buffer.reverse_seqZ]
theorem reverse_seqZ (z n : Int) (hn : 0 ≤ n) :
    (seqZ z n).reverse = (seqZ 0 n).map (fun i => z + n - 1 - i) := by
  obtain ⟨k,rfl⟩ := show ∃ k : Nat, n = (k : Int) from ⟨n.toNat,by omega⟩
  clear hn
  induction k generalizing z with
  | zero => simp [seqZ]
  | succ k ih =>
    rw [Int.natCast_succ,seqZ_cons _ _ (by omega),Int.add_sub_cancel,
      List.reverse_cons,ih,seqZ_app 0 _ _ (by omega) (by omega),List.map_append]
    congr 1
    · apply List.map_congr_left
      intros
      omega
    · rw [show seqZ (0 + (k : Int)) 1 = [(k : Int)] by
        rw [Int.zero_add]
        change [0 + (k : Int)] = _
        rw [Int.zero_add]]
      simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
      omega

section AsmProofs
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] [AsmGS GF]
local bi (IProp GF)
local notation "AsmLang" => asm_mod_lang (GF := GF)
local notation "Target" => DSHandler (GF := GF) true Tgt (mtrans AsmLang)
local notation "Res" => (Int × Int) × Int

abbrev buffer_call (π : Target) (sp z30 zfn : Int) (k : Res → IProp GF)
    (bs : List Int) : IProp GF :=
  iprop(∀ ret a sp' ssz', PC ↦ᵣ zfn -∗ LR ↦ᵣ ret -∗ ⌜ret ∈ dom_buffer_asm⌝ -∗ RZero ↦ᵣ a -∗
    ROne ↦ᵣ? -∗ RTwo ↦ᵣ? -∗ R3 ↦ᵣ? -∗ R4 ↦ᵣ? -∗ REight ↦ᵣ? -∗ SP ↦ᵣ sp' -∗
    ⌜zero_terminated bs⌝ -∗ ([∗list] i ↦ v ∈ bs, (a - i) ↦ₐ v) -∗ asm_mem_stack sp' ssz' -∗
    TGT [] @ π {{ e, ⌜e = []⌝ ∗ ∃ r30 r0 ssz,
      PC ↦ᵣ ret ∗ LR ↦ᵣ r30 ∗ RZero ↦ᵣ r0 ∗ ROne ↦ᵣ? ∗ RTwo ↦ᵣ? ∗ R3 ↦ᵣ? ∗ R4 ↦ᵣ? ∗ REight ↦ᵣ? ∗
      SP ↦ᵣ sp' ∗ asm_mem_stack sp' ssz ∗
      ([∗list] i ↦ v ∈ bs, (a - i) ↦ₐ v) ∗ k ((sp,z30),r0) }})

abbrev buffer_body (π : Target) (sp z30 zfn : Int) (k : Res → IProp GF) :
    (List Int → IProp GF) → List Int → IProp GF :=
  ({{ loop bs,
    iprop(∀ args mem a old, ⌜read_args args⌝ -∗ ⌜args[1]? = some a⌝ -∗ ⌜args[2]? = some 1⌝ -∗
      asm_mem_inv mem -∗ a ↦ₐ old -∗
      |~[(¡ EASyscallCall args mem) @ π]~>
      ∀ r mem', |~[(¿ EASyscallRet r mem') @ π]~>
        ∃ b, asm_mem_inv mem' ∗ a ↦ₐ b ∗
          if b = 0 then buffer_call π sp z30 zfn k (bs ++ [b]) else ▷ₒ loop (bs ++ [b])) }})

abbrev buffer_post (x : Res) : IProp GF :=
  iprop(∃ ssz, asm_mem_stack x.1.1 ssz ∗
    PC ↦ᵣ x.1.2 ∗ RZero ↦ᵣ x.2 ∗ ROne ↦ᵣ? ∗ RTwo ↦ᵣ? ∗ R3 ↦ᵣ? ∗ R4 ↦ᵣ? ∗ REight ↦ᵣ? ∗
    SP ↦ᵣ x.1.1 ∗ LR ↦ᵣ x.1.2)

private def buffer_inv (sp zfn : Int) (ssz : Nat) (bs : List Int) : IProp GF :=
  iprop(SP ↦ᵣ (sp - 1 - bs.length) ∗ R3 ↦ᵣ (bs.length : Int) ∗ R4 ↦ᵣ zfn ∗
    RZero ↦ᵣ? ∗ ROne ↦ᵣ? ∗ RTwo ↦ᵣ? ∗ REight ↦ᵣ? ∗ LR ↦ᵣ? ∗
    asm_mem_stack (sp - 1 - bs.length) (ssz - 1 - bs.length) ∗
    ⌜0 ∉ bs⌝ ∗ ([∗list] i ↦ b ∈ bs, (sp - 2 - i) ↦ₐ b))

omit [DimsumGS GF] in
private theorem buffer_cells (sp : Int) (bs : List Int) :
    ([∗list] i ↦ v ∈ bs, (sp - 2 - i) ↦ₐ v) ⊢
      [∗list] i ∈ seqZ 2 bs.length, ∃ v, (sp - i) ↦ₐ v := by
  iintro h
  iinduction bs using FromMathlib.List.reverseRec generalizing h with
  | nil =>
    rw [List.length_nil,seqZ_nil _ _ (by decide)]
    simp only [bigSepL_nil.to_eq]
    iexact h
  | append_singleton bs b ih =>
    rw [List.length_append,List.length_cons,List.length_nil,Int.natCast_add,
      Int.ofNat_one,seqZ_app _ _ _ (by omega) (by omega),bigSepL_append.to_eq,bigSepL_append.to_eq]
    have hlast : seqZ (2 + (bs.length : Int)) 1 = [2 + (bs.length : Int)] := by
      change [0 + (2 + (bs.length : Int))] = _
      rw [Int.zero_add]
    rw [hlast,bigSepL_singleton.to_eq,bigSepL_singleton.to_eq,Nat.zero_add,
      show sp - (2 + (bs.length : Int)) = sp - 2 - bs.length by omega]
    icases h with ⟨h,hb⟩
    isplitl [h]
    · iapply ih $$ h
    iexists b
    iexact hb

omit [DimsumGS GF] in
private theorem release_stack (sp z30 : Int) (bs : List Int) (b : Int) (ssz : Nat) :
    ⊢ asm_mem_stack (sp - 1 - bs.length - 1 - 1) ssz -∗
      (sp - 1) ↦ₐ z30 -∗ (sp - 1 - bs.length - 1 - 1) ↦ₐ (bs.length + 1 : Int) -∗
      ([∗list] i ↦ v ∈ bs ++ [b], (sp - 2 - i) ↦ₐ v) -∗
      asm_mem_stack sp (ssz + (1 + (bs.length : Int) + 2).toNat) := by
  iintro hstk hret hsize hbs
  ihave hm : ([∗list] a ∈ (seqZ 1 (1 + (bs.length : Int) + 2)).map (sp - ·), ∃ v, a ↦ₐ v)
      $$ [hbs hret hsize]
  · rw [bigSepL_map,seqZ_app _ _ _ (by omega) (by omega),seqZ_app _ _ _ (by omega) (by omega),
      show seqZ 1 1 = [1] from rfl,show (1 + 1 : Int) = 2 from rfl]
    have he : seqZ (1 + (1 + (bs.length : Int))) 2 =
        [1 + (1 + (bs.length : Int)), 2 + (1 + (bs.length : Int))] := by
      change [0 + (1 + (1 + (bs.length : Int))),1 + (1 + (1 + (bs.length : Int)))] = _
      rw [Int.zero_add,Int.add_assoc 1 1 (1 + (bs.length : Int)) |>.symm]
      rfl
    rw [he,bigSepL_append.to_eq,bigSepL_append.to_eq,bigSepL_append.to_eq,bigSepL_singleton.to_eq,
      bigSepL_singleton.to_eq,bigSepL_cons.to_eq,bigSepL_singleton.to_eq,Nat.zero_add]
    icases hbs with ⟨hbs,hstored⟩
    rw [show sp - (1 + (1 + (bs.length : Int))) = sp - 2 - bs.length by omega,
      show sp - (2 + (1 + (bs.length : Int))) = sp - 1 - bs.length - 1 - 1 by omega]
    isplitl [hret hbs]
    · isplitl [hret]
      · iexists z30
        iexact hret
      iapply buffer_cells $$ hbs
    iframe
  have hr : (seqZ 1 (1 + (bs.length : Int) + 2)).map (sp - ·) =
      (seqZ (sp - 1 - bs.length - 1 - 1) (1 + (bs.length : Int) + 2)).reverse := by
    rw [reverse_seqZ _ _ (by omega),← fmap_add_seqZ0 1]
    change List.map (sp - ·) (List.map (1 + ·) (seqZ 0 (1 + (bs.length : Int) + 2))) = _
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    omega
  rw [hr,(bigSepL_perm (List.reverse_perm _)).to_eq]
  ihave h := asm_mem_stack_delete (1 + (bs.length : Int) + 2) _ _ (by omega) $$ hstk hm
  rw [show sp - 1 - bs.length - 1 - 1 + (1 + (bs.length : Int) + 2) = sp by omega]
  iexact h

private theorem fetch (π : Target) (a : Int) (instr : DeepAsmInstr) :
    ⊢ PC ↦ᵣ a -∗ (↪ₐ∗ deep_to_asm_instrs buffer_base_addr buffer_asm_instrs) -∗
      ⌜buffer_base_addr ≤ a⌝ -∗ ⌜buffer_asm_instrs[(a - buffer_base_addr).toNat]? = some instr⌝ -∗
      ▷ₒ (PC ↦ᵣ a -∗ TGT (deep_to_asm_instr instr) @ π {{ - }}) -∗ TGT [] @ π {{ - }} := by
  iintro hpc hcode %ha %hl hs
  iapply sim_gen_asm_Jump_internal π a (deep_to_asm_instr instr) $$ hpc [hcode] hs
  iapply asm_instrs_big_lookup_deep' _ _ _ _ ha hl $$ hcode

private theorem add_imm (π : Target) (r : Ident) (v k : Int) (es : asm_instr) :
    ⊢ r ↦ᵣ v -∗ ▷ₒ (r ↦ᵣ (v + k) -∗ TGT es @ π {{ - }}) -∗
      TGT (WriteReg r (fun regs => regs !!! r + k) :: es) @ π {{ - }} := by
  iintro hr hs
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg r $$ hr
    iapply learn_regs_done
  iframe hr
  imod hs with hs
  iintro %regs %hp
  rw [hp.1]
  iexact hs

private theorem mov_imm (π : Target) (r : Ident) (v k : Int) (es : asm_instr) :
    ⊢ r ↦ᵣ v -∗ ▷ₒ (r ↦ᵣ k -∗ TGT es @ π {{ - }}) -∗
      TGT (WriteReg r (fun _ => k) :: es) @ π {{ - }} := by
  iintro hr hs
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_done
  iframe hr
  imod hs with hs
  iintro %_ %_
  iexact hs

private theorem mov_reg (π : Target) (r src : Ident) (v z : Int) (es : asm_instr) :
    ⊢ r ↦ᵣ v -∗ src ↦ᵣ z -∗ ▷ₒ (r ↦ᵣ z -∗ src ↦ᵣ z -∗ TGT es @ π {{ - }}) -∗
      TGT (WriteReg r (fun regs => regs !!! src) :: es) @ π {{ - }} := by
  iintro hr hx hs
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg src $$ hx
    iapply learn_regs_done
  iframe hr
  imod hs with hs
  iintro %regs %hp hr
  rw [hp.1]
  iapply hs $$ hr hx

@[rocq_alias dimsum.examples.iris.buffer.sim_buffer_asm]
theorem sim_buffer_asm (π : Target) :
    ⊢ (↪ₐ∗ buffer_asm) -∗
      {{[k, ∃ zfn z30 sp ssz, asm_mem_stack sp ssz ∗ PC ↦ᵣ buffer_base_addr ∗ RZero ↦ᵣ zfn ∗
        ROne ↦ᵣ? ∗ RTwo ↦ᵣ? ∗ R3 ↦ᵣ? ∗ R4 ↦ᵣ? ∗ REight ↦ᵣ? ∗ LR ↦ᵣ z30 ∗ SP ↦ᵣ sp ∗
        bi_loop (buffer_body π sp z30 zfn k) []]}}
        ⋅ @ π {{[x, buffer_post x]}} := by
  unfold buffer_asm asm_spec
  iintro #hcode ⟨%zfn,%z30,%sp,%ssz,hstk,hpc,h0,⟨%_,h1⟩,⟨%_,h2⟩,⟨%_,h3⟩,⟨%_,h4⟩,⟨%_,h8⟩,h30,hsp,hsys⟩
  iapply fetch $$ hpc hcode %(by decide) %rfl
  iintro !> hpc
  simp only [deep_to_asm_instr]
  iapply asm_mem_stack_store_below_sp LR π $$ hstk h30 hsp
  iintro %hsz hstk h30 hsp hret
  iapply add_imm $$ hpc
  iintro !> hpc
  iapply fetch $$ hpc hcode %(by decide) %rfl
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply add_imm $$ hsp
  iintro !> hsp
  iapply add_imm $$ hpc
  iintro !> hpc
  iapply fetch $$ hpc hcode %(by decide) %rfl
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply mov_reg $$ h4 h0
  iintro !> h4 h0
  iapply add_imm $$ hpc
  iintro !> hpc
  iapply fetch $$ hpc hcode %(by decide) %rfl
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply mov_imm $$ h3
  iintro !> h3
  iapply add_imm $$ hpc
  iintro !> hpc
  iapply bi_loop_ind_fixed (fun bs => iprop(buffer_inv sp zfn ssz bs -∗
    ((sp - 1) ↦ₐ z30 ∗ PC ↦ᵣ (buffer_base_addr + 4)) -∗ TGT [] @ π {{ - }}))
    _ $$ [] %([]) hsys [hsp hstk h3 h4 h0 h1 h2 h8 h30] [hret hpc]
  rotate_left
  · unfold buffer_inv
    simp only [List.length_nil,Int.ofNat_zero,Int.sub_zero,Nat.sub_zero,bigSepL_nil.to_eq]
    rw [show sp + -1 = sp - 1 by omega]
    iframe
    ipureintro
    simp
  · rw [show buffer_base_addr + 1 + 1 + 1 + 1 = buffer_base_addr + 4 by omega]
    iframe
  iintro !> %loop %bs #ih hsys hinv ⟨hret,hpc⟩
  ieval (unfold buffer_inv) at hinv
  icases hinv with
    ⟨hsp,h3,h4,⟨%z0,h0⟩,⟨%_,h1⟩,⟨%_,h2⟩,⟨%_,h8⟩,⟨%_,h30⟩,hstk,%hn,hbs⟩
  iapply fetch $$ hpc hcode %(by decide) %rfl
  iintro !> hpc
  simp only [deep_to_asm_instr]
  iapply asm_mem_stack_store_below_sp RZero π $$ hstk h0 hsp
  iintro %hsz' hstk h0 hsp hstored
  iapply add_imm $$ hpc
  iintro !> hpc
  iapply fetch $$ hpc hcode %(by decide) %rfl
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply add_imm $$ hsp
  iintro !> hsp
  iapply add_imm $$ hpc
  iintro !> hpc
  iapply fetch $$ hpc hcode %(by decide) %rfl
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply add_imm $$ h3
  iintro !> h3
  iapply add_imm $$ hpc
  iintro !> hpc
  iapply fetch $$ hpc hcode %(by decide) %rfl
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply mov_imm $$ h0
  iintro !> h0
  iapply add_imm $$ hpc
  iintro !> hpc
  iapply fetch $$ hpc hcode %(by decide) %rfl
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply mov_reg $$ h1 hsp
  iintro !> h1 hsp
  iapply add_imm $$ hpc
  iintro !> hpc
  iapply fetch $$ hpc hcode %(by decide) %rfl
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply mov_imm $$ h2
  iintro !> h2
  iapply add_imm $$ hpc
  iintro !> hpc
  iapply fetch $$ hpc hcode %(by decide) %rfl
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply mov_imm $$ h8
  iintro !> h8
  iapply add_imm $$ hpc
  iintro !> hpc
  rw [show sp - 1 - bs.length + -1 = sp - 1 - bs.length - 1 by omega]
  iapply fetch $$ hpc hcode %(by decide) %rfl
  iintro !> hpc
  simp only [deep_to_asm_instr]
  iapply sim_tgt_asm_Syscall
  iintro !> %regs %mem
  iexists _
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_reg RZero $$ h0
    iapply learn_regs_reg ROne $$ h1
    iapply learn_regs_reg RTwo $$ h2
    iapply learn_regs_reg REight $$ h8
    iapply learn_regs_done
  iintro %hp hm
  obtain ⟨_,hz,haddr,hlen,hread,_⟩ := hp
  have ha : read_args (extract_syscall_args regs) := ⟨rfl,congrArg some hz,congrArg some hread⟩
  have h₁ : (extract_syscall_args regs)[1]? = some (sp - 1 - bs.length - 1) := congrArg some haddr
  have h₂ : (extract_syscall_args regs)[2]? = some 1 := congrArg some hlen
  ieval (unfold buffer_body) at hsys
  imod hsys $$ %(extract_syscall_args regs) %mem %_ %z0 %ha %h₁ %h₂ hm hstored with hsys
  iexists _
  iframe h0
  iintro %r %mem' h0
  imod hsys $$ %r %mem' with ⟨%b,hm,hstored,hsys⟩
  iframe hm
  iapply add_imm $$ hpc
  iintro !> hpc
  iapply fetch $$ hpc hcode %(by decide) %rfl
  iintro !> hpc
  simp only [deep_to_asm_instr]
  iapply sim_gen_asm_ReadMem π _ _ (fun v => v + 0) _ _ b _ $$ h0 hsp [hstored]
  · rw [Int.add_zero]
    iexact hstored
  iintro !> h0 hsp hstored
  rw [Int.add_zero]
  iapply add_imm $$ hpc
  iintro !> hpc
  iapply fetch $$ hpc hcode %(by decide) %rfl
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg RZero $$ h0
    iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %_ %hp hpc
  rw [hp.1,hp.2.1]
  by_cases hb : b = 0
  rotate_left
  · simp only [hb,ite_false]
    iapply fetch $$ hpc hcode %(by decide) %rfl
    iintro !> hpc
    simp only [deep_to_asm_instr,op_lookup]
    simp only [Bool.false_eq_true,ite_false]
    iapply add_imm $$ hpc
    iintro !> hpc
    rw [show buffer_base_addr + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + -10 =
        buffer_base_addr + 4 by omega]
    iapply ih $$ %(bs ++ [b]) hsys [hsp hstk h3 h4 h0 h1 h2 h8 h30 hbs hstored]
    · unfold buffer_inv
      simp only [List.length_append,List.length_cons,List.length_nil,Int.natCast_add,
        Int.ofNat_one,bigSepL_append.to_eq,bigSepL_singleton.to_eq,Int.ofNat_zero,Int.zero_add]
      rw [show sp - 1 - (bs.length + 1 : Int) = sp - 1 - bs.length - 1 by omega,
        show ssz - 1 - (bs.length + 1) = ssz - 1 - bs.length - 1 by omega,
        show sp - 2 - bs.length = sp - 1 - bs.length - 1 by omega]
      iframe
      ipureintro
      simp [hn,Ne.symm hb]
    iframe
  · simp only [ite_eq_left hb,Bool.false_eq_true,ite_false]
    rw [show buffer_base_addr + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 =
        buffer_base_addr + 15 by omega]
    iapply fetch $$ hpc hcode %(by decide) %rfl
    iintro !> hpc
    simp only [deep_to_asm_instr,op_lookup]
    iapply mov_reg $$ h0 hsp
    iintro !> h0 hsp
    iapply add_imm $$ hpc
    iintro !> hpc
    iapply fetch $$ hpc hcode %(by decide) %rfl
    iintro !> hpc
    simp only [deep_to_asm_instr,op_lookup]
    iapply sim_gen_asm_WriteReg
    isplit
    · iapply learn_regs_reg RZero $$ h0
      iapply learn_regs_reg R3 $$ h3
      iapply learn_regs_done
    iframe h0
    iintro !> %_ %hp h0
    rw [hp.1,hp.2.1]
    iapply add_imm $$ hpc
    iintro !> hpc
    iapply fetch $$ hpc hcode %(by decide) %rfl
    iintro !> hpc
    simp only [deep_to_asm_instr,op_lookup]
    iapply add_imm $$ h0
    iintro !> h0
    iapply add_imm $$ hpc
    iintro !> hpc
    iapply fetch $$ hpc hcode %(by decide) %rfl
    iintro !> hpc
    simp only [deep_to_asm_instr]
    iapply asm_mem_stack_store_below_sp R3 π $$ hstk h3 hsp
    iintro %hsz'' hstk h3 hsp hsize
    iapply add_imm $$ hpc
    iintro !> hpc
    iapply fetch $$ hpc hcode %(by decide) %rfl
    iintro !> hpc
    simp only [deep_to_asm_instr,op_lookup]
    iapply add_imm $$ hsp
    iintro !> hsp
    iapply add_imm $$ hpc
    iintro !> hpc
    iapply fetch $$ hpc hcode %(by decide) %rfl
    iintro !> hpc
    simp only [deep_to_asm_instr,op_lookup]
    iapply sim_gen_asm_WriteReg
    isplit
    · iapply learn_regs_reg PC $$ hpc
      iapply learn_regs_done
    iframe h30
    iintro !> %_ %hp h30
    rw [hp.1]
    simp only [ite_true]
    iapply mov_reg $$ hpc h4
    iintro !> hpc h4
    rw [show sp - 1 - bs.length - 1 + ((bs.length : Int) + 1) + -1 = sp - 2 by omega,
      show sp - 1 - bs.length - 1 + -1 = sp - 1 - bs.length - 1 - 1 by omega,
      show buffer_base_addr + 15 + 1 + 1 + 1 + 1 + 1 + 1 = buffer_base_addr + 21 by omega]
    have hret : buffer_base_addr + 21 ∈ dom_buffer_asm := by
      rw [dom_buffer_asm_def,mem_dom_set,buffer_asm,deep_to_asm_instrs_is_Some]
      decide
    have hz : zero_terminated (bs ++ [b]) := ⟨bs,by rw [hb],hn⟩
    ieval (unfold buffer_call) at hsys
    ihave hcall := hsys $$ %_ %_ %_ %_ hpc h30 %hret h0 [h1] [h2] [h3] [h4] [h8] hsp %hz
      [hbs hstored] hstk
    · iframe
    · iframe
    · iframe
    · iframe
    · iframe
    · rw [bigSepL_append.to_eq,bigSepL_singleton.to_eq,Nat.zero_add,
        show sp - 2 - bs.length = sp - 1 - bs.length - 1 by omega]
      iframe
    iapply sim_gen_expr_bind0
    iapply sim_gen_expr_wand_strong $$ hcall
    iintro %e ⟨%he,%z30',%z0',%ssz',hpc,h30,h0,⟨%_,h1⟩,⟨%_,h2⟩,⟨%_,h3⟩,⟨%_,h4⟩,
      ⟨%_,h8⟩,hsp,hstk,hbs,hpost⟩
    subst e
    imodintro
    iapply fetch $$ hpc hcode %(by decide) %rfl
    iintro !> hpc
    simp only [deep_to_asm_instr]
    iapply sim_gen_asm_ReadMem π _ _ (fun v => v + 0) _ _ (bs.length + 1 : Int) _ $$ h3 hsp [hsize]
    · rw [Int.add_zero]
      iexact hsize
    iintro !> h3 hsp hsize
    rw [Int.add_zero]
    iapply add_imm $$ hpc
    iintro !> hpc
    iapply fetch $$ hpc hcode %(by decide) %rfl
    iintro !> hpc
    simp only [deep_to_asm_instr,op_lookup]
    iapply add_imm $$ hsp
    iintro !> hsp
    iapply add_imm $$ hpc
    iintro !> hpc
    iapply fetch $$ hpc hcode %(by decide) %rfl
    iintro !> hpc
    simp only [deep_to_asm_instr,op_lookup]
    iapply sim_gen_asm_WriteReg
    isplit
    · iapply learn_regs_reg SP $$ hsp
      iapply learn_regs_reg R3 $$ h3
      iapply learn_regs_done
    iframe hsp
    iintro !> %_ %hp hsp
    rw [hp.1,hp.2.1]
    iapply add_imm $$ hpc
    iintro !> hpc
    rw [show sp - 1 - bs.length - 1 - 1 + 1 + ((bs.length : Int) + 1) = sp - 1 by omega]
    iapply fetch $$ hpc hcode %(by decide) %rfl
    iintro !> hpc
    simp only [deep_to_asm_instr]
    iapply sim_gen_asm_ReadMem π _ _ (fun v => v + 0) _ _ z30 _ $$ h30 hsp [hret]
    · rw [Int.add_zero]
      iexact hret
    iintro !> h30 hsp hret
    rw [Int.add_zero]
    iapply add_imm $$ hpc
    iintro !> hpc
    iapply fetch $$ hpc hcode %(by decide) %rfl
    iintro !> hpc
    simp only [deep_to_asm_instr,op_lookup]
    iapply add_imm $$ hsp
    iintro !> hsp
    iapply add_imm $$ hpc
    iintro !> hpc
    iapply fetch $$ hpc hcode %(by decide) %rfl
    iintro !> hpc
    simp only [deep_to_asm_instr]
    iapply mov_reg $$ hpc h30
    iintro !> hpc h30
    rw [Int.sub_add_cancel]
    ihave hstk := release_stack sp z30 bs b ssz' $$ hstk hret hsize hbs
    iapply sim_gen_expr_steps_None
    iintro %σ %ctx %he hi
    rcases σ with ⟨x,regs,mem,instrs⟩
    cases ctx
    simp only [asm_mod_lang] at he
    subst x
    iapply sim_gen_stop
    simp only [ds_handler_lift]
    iexists []
    iframe hi
    isplit
    · ipureintro; rfl
    iapply hpost
    unfold buffer_post
    iexists ssz' + (1 + (bs.length : Int) + 2).toNat
    iframe

end AsmProofs

section Refinements
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF] [SatG GF rec_to_asmUR]
local bi (IProp GF)
local notation "Names" D:max => simNames D dom_buffer_asm
local notation "SrcMod" D:max => spec_mod (buffer_main_asm_pseudo (D ∪ dom_buffer_asm)) ()
local notation "TargetMod" D:max => linked D dom_buffer_asm main_hash_f2i main_hash_prog buffer_asm
local notation "SpecLang" => spec_mod_lang (GF := GF) asm_event Unit
local notation "SPi" γ:max => sim_src_handler (GF := GF) γ
local notation "TPi" γ:max => sim_tgt_handler (GF := GF) γ
local notation "LPi" γ:max δ:max => link_left_handler (TPi γ) δ
local notation "RPi" γ:max δ:max => link_right_handler (TPi γ) δ
local notation "EPi" γ:max δ:max ρ:max ω:max => prepost_handler (LPi γ δ) ρ ω
local notation "PP" => PrepostMNames
local notation "SN" => SatName rec_to_asmUR
local notation "Tmp" => [ROne,RTwo,R3,R4,REight]
local notation "Saved" =>
  [ι"R19",ι"R20",ι"R21",ι"R22",ι"R23",ι"R24",ι"R25",ι"R26",ι"R27",ι"R28",ι"R29"]
local notation "Res" => (Int × Int) × Int

private theorem saved_app : saved_registers = Saved ++ [SP] := rfl

private theorem tmp_sub : Tmp ⊆+ r2a_tmp_registers :=
  Submseteq.iff_subperm.mpr (List.Sublist.subperm (by decide))

private theorem buffer_entry : buffer_base_addr ∈ dom_buffer_asm := by
  rw [dom_buffer_asm_def,mem_dom_set,buffer_asm,deep_to_asm_instrs_is_Some]
  decide

private theorem no_instr (i : Int) (hi : i ∉ dom_buffer_asm) : buffer_asm !! i = none := by
  rw [dom_buffer_asm_def,mem_dom_set] at hi
  exact Option.not_isSome_iff_eq_none.mp hi

private def neg_index (i : Nat) : Int := -(i : Int)
@[local instance] private theorem neg_index_inj : Inj Eq Eq neg_index := by
  constructor
  intro i j h
  unfold neg_index at h
  omega

private def buf (bs : List Int) : GMap Int Int :=
  FiniteMap.kmap neg_index (FiniteMap.map_seq 0 bs : GMap Nat Int)

omit [DimsumGS GF] [SatG GF rec_to_asmUR] in
private theorem buffer_asm_cells [AsmGS GF] (a : Int) (bs : List Int) :
    ([∗map] k ↦ y ∈ buf bs, (a + k) ↦ₐ y) ⊣⊢@{IProp GF}
    ([∗list] i ↦ v ∈ bs, (a - i) ↦ₐ v) := by
  rw [buf,(big_sepM_kmap_intro neg_index _ _).to_eq,(big_sepM_map_seq_0 _ _).to_eq]
  simp only [neg_index,Int.sub_eq_add_neg]
  exact .rfl

omit [DimsumGS GF] [SatG GF rec_to_asmUR] in
private theorem buffer_rec_cells [RecGS GF] (p : Prov) (bs : List Int) :
    (p ↦∗ PartialMap.map ValNum (buf bs)) ⊣⊢@{IProp GF}
    p ⤚ FiniteMap.dom_set (PartialMap.map ValNum (buf bs)) ∗
      ([∗list] i ↦ v ∈ bs, (((p,0) : Loc) +ₗ (-(i : Int))) ↦ ValNum v) := by
  rw [heapUR_block,(big_sepM_kmap_intro (Prod.mk p) _ _).to_eq,IrisAdapter.bigSepM_fmap,
    buf,(big_sepM_kmap_intro neg_index _ _).to_eq,(big_sepM_map_seq_0 _ _).to_eq]
  simp only [neg_index,offset_loc,Int.zero_add]
  exact .rfl

private theorem buf_rel (m : GMap Int Int) :
    ⊢@{UPred rec_to_asmUR} [∗map] _k ↦ av;v ∈ m;PartialMap.map ValNum m, r2a_val_rel v av := by
  iapply (bigSepM2_map_right _ _ _ _).mpr
  iapply bigSepM_bigSepM2_diag _ _
  iapply bigSepM_intro (P := iprop(emp))
  intro k v _
  exact pure_intro (show v = v from rfl)
  itrivial

private theorem buf_unique (m n : GMap Int Int) :
    ([∗map] _k ↦ av;v ∈ m;PartialMap.map ValNum n, r2a_val_rel v av) ⊢@{UPred rec_to_asmUR} ⌜m = n⌝ := by
  rw [(bigSepM2_map_right _ _ _ _).to_eq]
  simp only [r2a_val_rel]
  rw [(bigSepM2_forall _ _ _ (by intros; infer_instance)).to_eq]
  simp only [← BI.pure_imp.to_eq,← BI.pure_forall.to_eq,BI.pure_and.to_eq]
  apply BI.pure_mono
  rintro ⟨hd,h⟩
  apply equiv_iff_eq.mp
  intro k
  specialize hd k
  cases hm : m !! k <;> cases hn : n !! k <;> simp only [hm,hn] at hd ⊢
  · simp at hd
  · simp at hd
  · exact congrArg some (h k _ _ hm hn)

section Simulation
variable [RecGS GF] [AsmGS GF] {D : GSet Int}
local notation "WPAsm" π:max => sim_gen_expr (Λ := asm_mod_lang (GF := GF)) π [] (fun _ => iprop(False))
private abbrev buffer_k (π : DSHandler (GF := GF) true Tgt asm_trans.{1}) (v : Res) : IProp GF :=
  iprop(buffer_post v -∗ WPAsm π)
local notation "Calls" rs:max regs:max => (R2AI true (rs !!! LR) rs :: stack regs)
local notation "RegTmp" =>
  iprop(∀ rs, asm_reg_auth rs -∗ ([∗list] r ∈ Tmp, r ↦ᵣ?) -∗
    reg_col r2a_tmp_registers rs ∗ asm_reg_auth rs)

private abbrev read_post (π : DSHandler (GF := GF) true Tgt (mtrans (rec_mod_lang (GF := GF))))
    (Φ : RecExpr → IProp GF) : IProp GF :=
  iprop(∀ v, (∀ h s, rec_inv h -∗ |~[(¡ ERReturn v h s) @ π]) -∗ Φ (Val v))

private def suspended (γ : Names D) (δ : linkNames D) (ρ : PP rec_trans.{1}) (ω : SN)
    (regs rs old : Regs) (x : UPred rec_to_asmUR) (Φ : RecExpr → IProp GF) : IProp GF :=
  let πl := LPi γ δ
  let πe := EPi γ δ ρ ω
  iprop(Γ_tgt γ none ∗ Γ_link_in (TPi γ) none ∗ read_post πe Φ ∗
    (πe ⤆ caller πe Φ) ∗ ⌈x @ᵂ sat ω⌉ ∗
    (πl ⤆ prepost_waiting πl ρ (R2A (Calls rs regs) old) x) ∗ RegTmp ∗
    reg_col Saved rs ∗ r2a_exchange ω [])

private theorem finish_jump (γ : Names D) (δ : linkNames D) (ρ : PP rec_trans.{1}) (ω : SN)
    (regs old : Regs) (x : UPred rec_to_asmUR) (bs : List Int) (h : HeapState) (s : label_state)
    (hout : regs !!! LR ∉ D ∪ dom_buffer_asm) :
    let πe := EPi γ δ ρ ω;
    ⊢ Γ_tgt γ none -∗ Γ_link_in (TPi γ) none -∗
      (SPi γ ⤆ buffer_result (SPi γ) (regs !!! LR) bs) -∗
      Γ_prepost_in (LPi γ δ) (R2A (stack regs) old) x -∗ r2a_closed ω x old -∗
      rec_inv h -∗ |~[(¡ ERReturn (ValNum (sum_listZ bs)) h s) @ πe] := by
  intro πe
  iintro hγ hL hs hP hc hi
  iapply r2a_tgt_out_Return (π := LPi γ δ) (γ := ρ) (γs := ω) $$ hP hc hi
  iintro %new %mem %ssz %z %x' hpc h0 - - - - hra - - hz -
  ieval (simp only [r2a_val_rel]) at hz
  icases hz with %hz
  subst z
  ihave %hpc := asm_reg_mapsto_lookup _ _ _ $$ hra hpc
  iapply switch_mod_intro
  iintro %σ hv -
  iapply switch_end_elim $$ hv
  have hl : new !!! PC ∉ D := by
    rw [hpc]
    exact fun ha => hout (mem_union.mpr (.inl ha))
  have hr : new !!! PC ∉ dom_buffer_asm := by
    rw [hpc]
    exact fun ha => hout (mem_union.mpr (.inr ha))
  iapply asm_link_left_handler_Jump_external (π := TPi γ) (γ := δ) _ _ hl hr $$ hL
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ
  unfold buffer_result
  iexists new,mem
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_out γ $$ hγ
  iintro %e hγ
  iapply asm_link_waiting_intro_Jump
  simp only [ts_all_ex,ts_wand_star]
  iintro %rs' %m - !>
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in γ $$ hγ
  iintro - -
  ihave %hr0 := asm_reg_mapsto_lookup _ _ _ $$ hra h0
  isplit
  · ipureintro; exact hpc
  ipureintro; exact hr0

private theorem resume (γ : Names D) (δ : linkNames D) (ρ : PP rec_trans.{1}) (ω : SN)
    (regs rs old : Regs) (x : UPred rec_to_asmUR) (Φ : RecExpr → IProp GF) (bs : List Int)
    (hout : regs !!! LR ∉ D ∪ dom_buffer_asm) (hlr : rs !!! LR ∈ D)
    (hd : D ## dom_buffer_asm) :
    ⊢ asm_instrs_auth buffer_asm -∗ (SPi γ ⤆ buffer_result (SPi γ) (regs !!! LR) bs) -∗
      suspended γ δ ρ ω regs rs old x Φ -∗ buffer_k (RPi γ δ) ((rs !!! SP,rs !!! LR),sum_listZ bs) := by
  let πl := LPi γ δ
  let πr := RPi γ δ
  unfold suspended buffer_k buffer_post
  iintro #hcode hs ⟨hγ,hL,hk,he,hx,hl,htmp,hsaved,hex⟩
    ⟨%ssz,hstk,hpc,h0,h1,h2,h3,h4,h8,hsp,h30⟩
  iapply sim_gen_asm_Jump_external πr _ $$ hpc []
  · iapply asm_instrs_intro _ _ buffer_asm (no_instr _ (fun ha => hd _ ⟨hlr,ha⟩)) $$ hcode
  iintro %mem %new hm hra hpc !>
  iapply switch_mod_redirect $$ hl
  iintro hr
  ihave %hpc' := asm_reg_mapsto_lookup _ _ _ $$ hra hpc
  iapply asm_link_right_handler_Jump_left (π := TPi γ) (γ := δ) _ _ _ (hpc'.symm ▸ hlr) $$ hL
  iintro hL
  iapply r2a_waiting_tgt_intro_Return
  iintro %e
  iapply switch_mod_bupd
  imod hL with hL
  iintro %heq
  subst e
  imod r2a_exchange_stack_from_asm ω _ _ _ $$ hex hm hstk with ⟨hex,hm,hstk⟩
  imodintro
  ihave ⟨htmp,hra⟩ := htmp $$ %new hra [h1 h2 h3 h4 h8]
  · simp only [bigSepL_cons.to_eq,bigSepL_nil.to_eq]
    iframe
  ihave %_hsp := asm_reg_mapsto_lookup _ _ _ $$ hra hsp
  iexists new,mem,ssz,ValNum (sum_listZ bs),sum_listZ bs
  iframe h0 hpc h30 htmp hm hra hstk hex
  isplit
  · ipureintro; rfl
  isplitl [hsaved hsp]
  · rw [saved_app,(reg_col_app _ _ _).to_eq]
    iframe hsaved
    simp only [reg_col,bigSepL_singleton.to_eq]
    iexact hsp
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
  iexists ValNum (sum_listZ bs),h',()
  iframe hi
  isplit
  · ipureintro; rfl
  unfold read_post
  iapply hk
  iintro %h %s hi
  iapply finish_jump γ δ ρ ω regs new x' bs h s hout $$ hγ hL hs hP hc hi

private theorem callback (γ : Names D) (δ : linkNames D) (ρ : PP rec_trans.{1}) (ω : SN)
    (regs rs : Regs) (x : UPred rec_to_asmUR) (Φ : RecExpr → IProp GF) (bs : List Int)
    (hout : regs !!! LR ∉ D ∪ dom_buffer_asm) (hlr : rs !!! LR ∈ D)
    (hdom : Entries ⊆ D) (hd : D ## dom_buffer_asm) :
    let πr : DSHandler (GF := GF) true Tgt asm_trans.{1} := RPi γ δ;
    ⊢ rec_fn_auth main_hash_prog -∗ asm_instrs_auth buffer_asm -∗
      ⌈r2a_f2i_incl (<[ι"hash_buffer" := hash_base_addr]>∅) ∅ @ᵂ sat ω⌉ -∗
      (SPi γ ⤆ buffer_result (SPi γ) (regs !!! LR) bs) -∗
      suspended γ δ ρ ω regs rs regs x Φ -∗
      buffer_call πr (rs !!! SP) (rs !!! LR) hash_base_addr (buffer_k πr) bs := by
  intro πr
  let πl := LPi γ δ
  let πe := EPi γ δ ρ ω
  unfold suspended buffer_call
  iintro #hf #hcode #harg hs ⟨hγ,hL,hk,he,hx,hl,htmp,hsaved,hex⟩
    %ret %a %sp %ssz hpc h30 %hret h0 h1 h2 h3 h4 h8 hsp %hz hbuf hstk
  iapply sim_gen_asm_Jump_external_post πr _ $$ hpc []
  · iapply asm_instrs_intro _ _ buffer_asm (no_instr _ (fun h =>
      dom_buffer_asm_disjoint _ ⟨mem_union.mpr (.inr (mem_singleton.mpr rfl)),h⟩)) $$ hcode
  iintro %mem %rc hm hra hpc !>
  iapply switch_mod_redirect $$ hl
  iintro hr
  ihave %hpc' := asm_reg_mapsto_lookup _ _ _ $$ hra hpc
  have hhash : hash_base_addr ∈ D := hdom _ (mem_union.mpr (.inr (mem_singleton.mpr rfl)))
  iapply asm_link_right_handler_Jump_left (π := TPi γ) (γ := δ) _ _ _ (hpc'.symm ▸ hhash) $$ hL
  iintro hL
  iapply r2a_waiting_tgt_intro_Call (γs := ω)
  iintro !> %e
  iapply switch_mod_bupd
  imod hL with hL
  iintro %heq
  subst e
  imod r2a_exchange_stack_from_asm ω _ _ _ $$ hex hm hstk with ⟨hex,hm,hstk⟩
  imod r2a_exchange_alloc a (buf bs) (PartialMap.map ValNum (buf bs)) [] mem
    $$ hex hm [] [hbuf] with ⟨%p,#hshared,hex,hp,hm⟩
  · iapply weak_embed_emp_valid_2 (sat ω) _ (buf_rel _)
  · iapply (buffer_asm_cells a bs).mpr $$ hbuf
  imodintro
  ihave %hsp' := asm_reg_mapsto_lookup _ _ _ $$ hra hsp
  ihave %h0' := asm_reg_mapsto_lookup _ _ _ $$ hra h0
  ihave %h30' := asm_reg_mapsto_lookup _ _ _ $$ hra h30
  subst sp a ret
  ihave ⟨htmp,hra⟩ := htmp $$ %rc hra [h1 h2 h3 h4 h8]
  · simp only [bigSepL_cons.to_eq,bigSepL_nil.to_eq]
    iframe
  ihave %hpres := reg_col_preserved _ _ _ $$ hra hsaved
  ihave ⟨hsaved,hra⟩ := reg_col_update _ _ _ $$ hra hsaved
  iexists rc,mem,ssz,ι"hash_buffer",[ValLoc (p,0) ()],[rc !!! RZero],hash_base_addr,rc !!! LR
  iframe hpc h0 h30 hm hra htmp hex hstk harg
  isplit
  · ipureintro; rfl
  isplit
  · ipureintro
    intro i v h
    cases i with
    | zero =>
      have he : rc !!! RZero = v := Option.some.inj h
      exact ⟨RZero,rfl,he⟩
    | succ => simp at h
  isplit
  · ipureintro; exact hhash
  isplit
  · ipureintro; exact fun h => hd _ ⟨h,hret⟩
  isplitl [hsaved hsp]
  · rw [saved_app,(reg_col_app _ _ _).to_eq]
    iframe hsaved
    simp only [reg_col,bigSepL_singleton.to_eq]
    iexact hsp
  isplit
  · rw [bigSepL2_singleton.to_eq]
    simp only [r2a_val_rel]
    iexists rc !!! RZero
    iframe hshared
    ipureintro; omega
  imodintro
  iframe hx
  iintro %x' %h %s hc hi
  cases s
  imodintro
  iapply prepost_recv_switch_intro (π := πl) $$ he
  iintro hP
  unfold caller
  iapply rec_gen_waiting_mod_intro_Call
  simp only [ts_all_ex,ts_wand_star]
  iintro %e -
  imod hP with hP
  iintro %heq !>
  subst e
  iexists ι"hash_buffer",[ValLoc (p,0) ()],h,()
  iframe hi
  isplit
  · ipureintro; rfl
  icases (buffer_rec_cells p bs).mp $$ hp with ⟨hdom,hp⟩
  ihave hhash := sim_hash_buffer πe $$ []
  · iapply rec_fn_intro _ _ main_hash_prog _ $$ hf
    rw [main_hash_prog,get?_insert_ne (by decide),get?_insert_eq rfl]
  iapply invoke $$ hhash
  iexists (p,(0 : Int)),bs
  isplit
  · ipureintro; rfl
  isplit
  · ipureintro; exact hz
  isplitl [hp]
  · iexact hp
  iintro %v ⟨%he,hp⟩
  subst v
  iexists ValNum (sum_listZ bs)
  isplit
  · ipureintro; rfl
  iintro %h' %s hi
  cases s
  iapply switch_mod_intro
  iintro %σ hv he
  iapply switch_end_elim $$ hv
  iapply r2a_tgt_out_Return (π := πl) (γ := ρ) (γs := ω) $$ hP hc hi
  iintro %back %m %ssz' %z %y hpc h0 h30 htmp hsaved hm hra hstk hex hval hy
  ihave %hret' := asm_reg_mapsto_lookup _ _ _ $$ hra hpc
  iapply switch_mod_redirect $$ hr
  iintro hl
  iapply asm_link_left_handler_Jump_right (π := TPi γ) (γ := δ) _ _ _
    (hret'.symm ▸ hret) (by rw [hret']; exact fun ha => hd _ ⟨ha,hret⟩) $$ hL
  iintro hL %r %m' %instr -
  imod hL with hL
  iintro %heq
  cases heq
  imod r2a_exchange_free (rc !!! RZero) (PartialMap.map ValNum (buf bs)) p [] m (by simp)
    $$ hshared hex hm [hp hdom] with ⟨%mret,hrels,hbuf,hex,-,hm⟩
  · iapply (buffer_rec_cells p bs).mpr
    iframe hdom
    iexact hp
  ihave %he := weak_embed_mono (sat ω) (buf_unique mret (buf bs)) $$ hrels
  subst mret
  imod r2a_exchange_stack_to_asm ω _ _ _ $$ hex hm hstk with ⟨hex,hm,hstk⟩
  ihave ⟨htmp,ht⟩ := reg_col_acc_sublist_tmp _ _ _ tmp_sub $$ htmp
  ieval (simp only [bigSepL_cons.to_eq,bigSepL_nil.to_eq]) at ht
  icases ht with ⟨h1,h2,h3,h4,h8,-⟩
  ieval (simp only [saved_app,(reg_col_app Saved [SP] rc).to_eq]) at hsaved
  icases hsaved with ⟨hsaved,hsp⟩
  ieval (simp only [reg_col,bigSepL_singleton.to_eq]) at hsp
  ihave %hsp' := asm_reg_mapsto_lookup _ _ _ $$ hra hsp
  ieval (simp only [hsp']) at hstk
  imodintro
  iframe hm hra
  iapply sim_gen_expr_stop
  isplit
  · ipureintro; rfl
  icases h30 with ⟨%lr,h30⟩
  ieval (simp only [r2a_val_rel]) at hval
  icases hval with %hval
  subst z
  iexists lr,sum_listZ bs,ssz'
  iframe hpc h30 h0 h1 h2 h3 h4 h8 hsp hstk
  isplitl [hbuf]
  · iapply (buffer_asm_cells _ _).mp $$ hbuf
  iapply resume γ δ ρ ω regs rs rc y Φ bs hout hlr hd $$ hcode hs
  simp only [suspended]
  iframe hγ hL hk he hy hl htmp hex
  iapply reg_col_preserved_inv _ _ _ hpres $$ hsaved

private theorem drive_reader (γ : Names D) (δ : linkNames D) (ρ : PP rec_trans.{1}) (ω : SN)
    (regs rs : Regs) (x : UPred rec_to_asmUR) (Φ : RecExpr → IProp GF)
    (hout : regs !!! LR ∉ D ∪ dom_buffer_asm) (hlr : rs !!! LR ∈ D)
    (hdom : Entries ⊆ D) (hd : D ## dom_buffer_asm) :
    let πr : DSHandler (GF := GF) true Tgt asm_trans.{1} := RPi γ δ;
    ⊢ rec_fn_auth main_hash_prog -∗ asm_instrs_auth buffer_asm -∗
      ⌈r2a_f2i_incl (<[ι"hash_buffer" := hash_base_addr]>∅) ∅ @ᵂ sat ω⌉ -∗
      ord_later_ctx -∗
      (SPi γ ⤆ bi_loop (buffer_read_body (SPi γ) (regs !!! LR)) []) -∗
      suspended γ δ ρ ω regs rs regs x Φ -∗
      bi_loop (buffer_body πr (rs !!! SP) (rs !!! LR) hash_base_addr (buffer_k πr)) [] := by
  intro πr
  let inv := fun bs => iprop((SPi γ ⤆ bi_loop (buffer_read_body (SPi γ) (regs !!! LR)) bs) ∗
    suspended γ δ ρ ω regs rs regs x Φ)
  iintro #hf #hcode #harg #hc hs hctrl
  iapply bi_loop_coind inv _ $$ hc [] %([]) [hs hctrl]
  rotate_left
  · unfold inv
    iframe
  unfold inv buffer_body
  iintro !> %bs %loop ih ⟨hs,hctrl⟩
  ieval (simp only [suspended]) at hctrl
  icases hctrl with ⟨hγ,hL,hctrl⟩
  iintro %args %mem %a %old %ha %h₁ %h₂ hm hv hr
  iapply asm_link_right_handler_Syscall (π := TPi γ) (γ := δ) $$ hL
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ
  iapply bi_loop_unfold
  ieval (unfold buffer_read_body)
  iexists args,mem,a,old
  isplit
  · ipureintro; exact ha
  isplit
  · ipureintro; exact h₁
  isplit
  · ipureintro; exact h₂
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
  iintro hm %b hv
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ !>
  iapply asm_link_recv_intro_SyscallRet_right (π := TPi γ) (γ := δ) $$ hr
  iintro hL %r' %m
  imod hL with hL
  iintro %he
  cases he
  iexists b
  iframe hm hv
  by_cases hb : b = 0
  · simp only [ite_eq_left hb]
    iapply callback γ δ ρ ω regs rs x Φ (bs ++ [b]) hout hlr hdom hd $$ hf hcode harg hs
    simp only [suspended]
    iframe
  · simp only [hb,ite_false]
    imodintro
    iapply ih $$ %(bs ++ [b])
    simp only [suspended]
    iframe

end Simulation

@[rocq_alias dimsum.examples.iris.buffer.buffer_example_refines_spec]
theorem buffer_example_refines_spec [AsmPreGS GF] (rGS : RecGS GF)
    (dom_rec : GSet Int) (hdom : Entries ⊆ dom_rec) (hd : dom_rec ## dom_buffer_asm) :
    ⊢ rec_state_interp (rec_init.{1} main_hash_prog) none -∗
      asm_link dom_rec dom_buffer_asm (rec_to_asm dom_rec main_hash_f2i ∅ ∅ (rec_mod.{1} main_hash_prog))
        (asm_mod.{1} buffer_asm) ⪯¿¡ SrcMod dom_rec := by
  change ⊢ rec_state_interp (rec_init.{1} main_hash_prog) none -∗ TargetMod dom_rec ⪯¿¡ SrcMod dom_rec
  have hpc : main_base_addr ∈ dom_rec := hdom _ (mem_union.mpr (.inl (mem_singleton.mpr rfl)))
  have haddr : main_hash_f2i !! ι"main" = some main_base_addr := get?_insert_eq rfl
  simp only [rec_state_interp,rec_init]
  iintro ⟨#hf,hh⟩
  iapply sim_io_intro (mt := TargetMod dom_rec) (ms := SrcMod dom_rec)
  simp only [linked,asm_link,asm_link_trans,asm_mod,spec_mod]
  iintro %γ hs ht %e hγ
  imod alloc_spec () with ⟨%g,hσ,hσ'⟩
  letI : SpecGS Unit := g
  imod sim_gen_link_alloc_state (wrapped dom_rec) asm_trans with ⟨%δ,hl,hr⟩
  let πl := LPi γ δ
  let πr := RPi γ δ
  imod sim_gen_prepost_alloc_state rec_trans with ⟨%ρ,hp⟩
  imod mstate_var_split δ.mnLσl (leftMod dom_rec main_hash_f2i main_hash_prog).m_init $$ hl with ⟨hl,hl'⟩
  imod mstate_var_split δ.mnLσr (asm_init buffer_asm) $$ hr with ⟨hr,hr'⟩
  imod mstate_var_split ρ.mnPPσ (rec_init main_hash_prog) $$ hp with ⟨hp,hp'⟩
  rw [← show (LPi γ δ).ds_handler_name = δ.mnLσl from by unfold link_left_handler; rfl,
    ← show (RPi γ δ).ds_handler_name = δ.mnLσr from by unfold link_right_handler; rfl]
  iapply sim_gen_asm_link_init (π := TPi γ) (γ := δ) _ _ none $$ hl hr ht
  iapply asm_link_waiting_intro_Jump
  simp only [ts_all_ex,ts_wand_star]
  iintro %regs %mem -
  imod asmgs_alloc _ regs buffer_asm initial_registers with ⟨%ag,hm,hra,#hcode,hregs⟩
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
  iapply sim_gen_expr_elim (Λ := SpecLang) () (buffer_main_asm_pseudo (dom_rec ∪ dom_buffer_asm)) (SPi γ)
    (buffer_main_asm_pseudo (dom_rec ∪ dom_buffer_asm),()) (spec_equiv_equiv.refl _) $$ hst [hσ]
  · simp only [spec_mod_lang]
    iexact hσ
  iapply sim_buffer_main_asm_pseudo (dom_rec ∪ dom_buffer_asm) (SPi γ) $$ hσ'
  iexists regs,mem
  imod hγ with hγ
  iintro %ssz %he %hlret %hst
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ !>
  ihave hl := ready_wrap πl ρ main_hash_f2i main_hash_prog $$ hl' hp
  iapply asm_link_recv_intro_Jump_left (π := TPi γ) (γ := δ) _ _ _ (by rw [he]; exact hpc) $$ hl
  iintro hL
  imod sat_alloc_open _ (r2a_res_init mem ∅ main_hash_f2i) with ⟨%ω,hω,hres⟩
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
  iexists regs,mem,ssz,ι"main",[],[],(regs !!! PC),(regs !!! LR)
  isplit
  · ipureintro; rfl
  isplit
  · ipureintro; simp [r2a_args_pure]
  isplit
  · ipureintro; rw [he]; exact hpc
  isplit
  · ipureintro; exact fun ha => hlret (mem_union.mpr (.inl ha))
  iframe hpc' hr0 hlr hm hra htmp hsaved hx
  isplitl [hmm]
  · iapply r2a_mem_stack_init
    iapply weak_embed_mono (sat ω) (bigSepM_subseteq (PROP := UPred rec_to_asmUR) hst) $$ hmm
  isplit
  · rw [bigSepL2_nil.to_eq]
    itrivial
  isplit
  · rw [he]
    iapply r2a_f2i_full_to_singleton main_hash_f2i _ _ haddr $$ hfull
  imodintro
  isplitl []
  · unfold wrapClaim r2a_mem_map
    rw [bigSepM_empty.to_eq,bigSepM_empty.to_eq]
    isplit
    · itrivial
    isplit
    · itrivial
    iapply r2a_f2i_incl_from_full main_hash_f2i main_hash_f2i dom_rec
      (fun _ _ h => h) (fun _ _ _ h => h) $$ hfull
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
  ihave he := sim_main πe $$ []
  · iapply rec_fn_intro _ _ main_hash_prog _ $$ hf
    exact get?_insert_eq rfl
  iapply invoke $$ he
  isplit
  · ipureintro; rfl
  unfold rec_hoare
  iintro %es %Φ ⟨%he,hk⟩
  subst es
  iapply sim_gen_rec_Call_external πe _ _ _ [ValFn ι"hash_buffer"] $$ []
  · iapply rec_fn_intro _ _ main_hash_prog _ $$ hf
    rw [main_hash_prog,get?_insert_ne (by decide),get?_insert_ne (by decide),get?_empty]
  iintro %h %s hi !> he
  cases s
  iapply r2a_tgt_out_Call (π := πl) (γ := ρ) (γs := ω) $$ hP hclosed hi
  iintro %rs %m %ssz' %x' %he %hlr hpc h0 h30 hm hra htmp hsaved hstack hex hargs #hf2i hx
  ihave hr := ready_asm πr buffer_asm $$ hcode hr'
  iapply switch_mod_redirect $$ hr
  iintro hl
  ihave %hp := r2a_f2i_full_singleton _ _ _ _ $$ hfull hf2i
  rw [main_hash_f2i,get?_insert_ne (by decide),get?_insert_ne (by decide),get?_insert_eq rfl] at hp
  have hpc' := (Option.some.inj hp).symm
  iapply asm_link_left_handler_Jump_right (π := TPi γ) (γ := δ) _ _ _
    (hpc'.symm ▸ buffer_entry) he $$ hL
  iintro hL
  iapply sim_gen_asm_waiting_intro_Jump
  simp only [ts_all_ex,ts_wand_star]
  iintro %regs' %mem' %instr -
  imod hL with hL
  iintro %heq
  cases heq
  imod r2a_exchange_stack_to_asm ω _ _ _ $$ hex hm hstack with ⟨hex,hm,hstk⟩
  imodintro
  iframe hm hra
  ihave ⟨htmp,ht⟩ := reg_col_acc_sublist_tmp _ _ _ tmp_sub $$ htmp
  ieval (simp only [bigSepL_cons.to_eq,bigSepL_nil.to_eq]) at ht
  icases ht with ⟨h1,h2,h3,h4,h8,-⟩
  ieval (simp only [saved_app,(reg_col_app Saved [SP] rs).to_eq]) at hsaved
  icases hsaved with ⟨hsaved,hsp⟩
  ieval (simp only [reg_col,bigSepL_singleton.to_eq]) at hsp
  ieval (simp only [bigSepL_singleton.to_eq,r2a_val_rel]) at hargs
  icases hargs with #harg
  ihave %hhash := r2a_f2i_full_singleton _ _ _ _ $$ hfull harg
  rw [main_hash_f2i,get?_insert_ne (by decide),get?_insert_eq rfl] at hhash
  have hr0 : rs !!! RZero = hash_base_addr := (Option.some.inj hhash).symm
  ieval (simp only [hpc']) at hpc
  ieval (simp only [hr0]) at h0
  ihave hbuf := sim_buffer_asm πr $$ []
  · iapply asm_instrs_big_intro $$ hcode
  ieval (unfold asm_spec) at hbuf
  iapply hbuf
  iexists hash_base_addr,rs !!! LR,rs !!! SP,ssz'
  iframe hstk hpc h0 h1 h2 h3 h4 h8 h30 hsp
  iapply drive_reader γ δ ρ ω regs rs x' Φ hlret hlr hdom hd $$ hf hcode [] hc hs
  · rw [Option.some.inj hhash]
    iexact harg
  simp only [suspended]
  iframe hγ hL he hx hl htmp hsaved hex
  unfold read_post
  iintro %v hret
  iapply hk
  iintro %w %heq
  subst w
  iexists v
  isplit
  · ipureintro; rfl
  iintro %h %s hi -
  iapply hret $$ %h %s hi

@[rocq_alias dimsum.examples.iris.buffer.buffer_example_refines_spec']
theorem buffer_example_refines_spec' [AsmPreGS GF] (rGS : RecGS GF) :
    ⊢ rec_state_interp (rec_init.{1} main_hash_prog) none -∗
      asm_link Entries dom_buffer_asm main_hash_wrapped_mod.{1} (asm_mod.{1} buffer_asm) ⪯¿¡ SrcMod Entries :=
  buffer_example_refines_spec rGS Entries (fun _ h => h) dom_buffer_asm_disjoint

@[rocq_alias dimsum.examples.iris.buffer.buffer_example_trefines_spec]
theorem buffer_example_trefines_spec (dom_rec : GSet Int)
    (hdom : Entries ⊆ dom_rec) (hd : dom_rec ## dom_buffer_asm) :
    trefines
      (asm_link dom_rec dom_buffer_asm (rec_to_asm dom_rec main_hash_f2i ∅ ∅ (rec_mod.{1} main_hash_prog))
        (asm_mod.{1} buffer_asm)) (SrcMod dom_rec) := by
  let G := toBundled («dimsumΣ».{1} ++
    («recΣ».{2} ++ («asmΣ».{2} ++ «satLiftΣ».{0,2} rec_to_asmUR)))
  letI : VisNoAng (SrcMod dom_rec).m_trans := spec_vis_no_all asm_event Unit
  apply sim_io_adequacy G AsmEvent
  intro inv ord
  letI : DimsumGS G := ⟨inv,ord,inferInstance⟩
  imod recgs_alloc main_hash_prog with ⟨%g,hi,hf⟩
  imodintro
  iapply buffer_example_refines_spec g dom_rec hdom hd
  simp only [rec_state_interp,rec_init]
  iframe

@[rocq_alias dimsum.examples.iris.buffer.buffer_example_trefines_spec']
theorem buffer_example_trefines_spec' :
    trefines (asm_link Entries dom_buffer_asm main_hash_wrapped_mod.{1} (asm_mod.{1} buffer_asm))
      (SrcMod Entries) :=
  buffer_example_trefines_spec Entries (fun _ h => h) dom_buffer_asm_disjoint

end Refinements

section Compile
local notation "SrcMod" D:max => spec_mod (buffer_main_asm_pseudo (D ∪ dom_buffer_asm)) ()

abbrev main_code := r2a_compile main_hash_f2i main_base_addr main_rec
abbrev hash_code := r2a_compile main_hash_f2i hash_base_addr hash_rec

@[rocq_alias dimsum.examples.iris.buffer.main_compiled]
def main_compiled := deep_to_asm_instrs main_base_addr main_code
@[rocq_alias dimsum.examples.iris.buffer.hash_compiled]
def hash_compiled := deep_to_asm_instrs hash_base_addr hash_code

local notation "Dom" m:max => (FiniteMap.dom_set m : GSet Int)
local notation "FnDom" m:max => (FiniteMap.dom_set m : GSet Ident)
local notation "Main" => (<[ι"main" := main_rec]>∅ : GMap Ident FnDef)
local notation "Hash" => (<[ι"hash_buffer" := hash_rec]>∅ : GMap Ident FnDef)

private def output_length : CompilerSuccess CompileError (List DeepAsmInstr) → Nat
  | CSuccess l => l.length
  | CError _ => 0

private theorem main_success : compile main_hash_f2i main_base_addr main_rec = CSuccess main_code :=
  r2a_compile_success _ _ _

private theorem hash_success : compile main_hash_f2i hash_base_addr hash_rec = CSuccess hash_code :=
  r2a_compile_success _ _ _

private theorem main_length : main_code.length = 14 := by
  have h : output_length (compile main_hash_f2i main_base_addr main_rec) = 14 := by cbv
  rw [main_success] at h
  exact h

private theorem hash_length : hash_code.length = 61 := by
  have h : output_length (compile main_hash_f2i hash_base_addr hash_rec) = 61 := by cbv
  rw [hash_success] at h
  exact h

private theorem main_range (a : Int) :
    (main_compiled !! a).isSome ↔ 2000 ≤ a ∧ a < 2014 := by
  rw [main_compiled,deep_to_asm_instrs_is_Some,main_length]
  exact Iff.rfl

private theorem hash_range (a : Int) :
    (hash_compiled !! a).isSome ↔ 3000 ≤ a ∧ a < 3061 := by
  rw [hash_compiled,deep_to_asm_instrs_is_Some,hash_length]
  exact Iff.rfl

private theorem table_entry (f : Ident) (a : Int) (h : main_hash_f2i !! f = some a) :
    f = ι"main" ∧ a = main_base_addr ∨ f = ι"hash_buffer" ∧ a = hash_base_addr ∨
    f = ι"read_buffer" ∧ a = buffer_base_addr := by
  simp only [main_hash_f2i,get?_insert_some_iff,get?_empty,reduceCtorEq,and_false,or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨_,⟨rfl,rfl⟩ | ⟨_,rfl,rfl⟩⟩ <;> simp

private theorem main_table :
    map_Forall (fun f i => main_compiled !! i = none ↔ f ≠ ι"main") main_hash_f2i := by
  intro f i h
  rw [← Option.not_isSome_iff_eq_none,main_range]
  rcases table_entry f i h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

private theorem hash_table :
    map_Forall (fun f i => hash_compiled !! i = none ↔ f ≠ ι"hash_buffer") main_hash_f2i := by
  intro f i h
  rw [← Option.not_isSome_iff_eq_none,hash_range]
  rcases table_entry f i h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

@[rocq_alias dimsum.examples.iris.buffer.main_compiled_correct]
theorem main_compiled_correct :
    trefines (asm_mod.{s} main_compiled)
      (rec_to_asm (Dom main_compiled) main_hash_f2i ∅ ∅ (rec_mod Main)) := by
  refine compile_correct main_base_addr _ _ _ main_code _ main_base_addr _ _ main_success
    rfl (get?_insert_eq rfl) main_table ?_ rfl rfl
  simp [main_rec]

@[rocq_alias dimsum.examples.iris.buffer.hash_compiled_correct]
theorem hash_compiled_correct :
    trefines (asm_mod.{s} hash_compiled)
      (rec_to_asm (Dom hash_compiled) main_hash_f2i ∅ ∅ (rec_mod Hash)) := by
  refine compile_correct hash_base_addr _ _ _ hash_code _ hash_base_addr _ _ hash_success
    rfl ?_ hash_table ?_ rfl rfl
  · rw [main_hash_f2i,get?_insert_ne (by decide),get?_insert_eq rfl]
  simp [hash_rec]

private theorem compiled_wf (ins : GMap Int asm_instr) (f : Ident) (fn : FnDef) (a : Int)
    (ha : main_hash_f2i !! f = some a)
    (ht : map_Forall (fun g i => ins !! i = none ↔ g ≠ f) main_hash_f2i) :
    f2i_fns_ins_wf main_hash_f2i (FnDom (<[f := fn]>∅ : GMap Ident FnDef)) (Dom ins) := by
  have he (g : Ident) : g ∈ FnDom (<[f := fn]>∅ : GMap Ident FnDef) ↔ g = f := by
    rw [mem_dom_set,get?_insert]
    split <;> simp_all [get?_empty,eq_comm]
  constructor
  · intro g i h
    rw [he,mem_dom_set]
    simpa only [← Option.not_isSome_iff_eq_none,Ne,Classical.not_not] using not_congr (ht _ _ h)
  · intro g hg
    obtain rfl := (he g).mp hg
    exact mem_dom_set.mpr (Option.isSome_of_eq_some ha)

private theorem code_disjoint : main_compiled ##ₘ hash_compiled := by
  rintro a ⟨hm,hh⟩
  rw [main_range] at hm
  rw [hash_range] at hh
  omega

private theorem functions_disjoint : Main ##ₘ Hash := by
  rintro f ⟨hm,hh⟩
  by_cases he : ι"main" = f
  · subst f
    rw [get?_insert_ne (by decide),get?_empty] at hh
    contradiction
  rw [get?_insert_ne he,get?_empty] at hm
  contradiction

private theorem empty_regions {I A M} [LawfulPartialMap M I] :
    (∅ : M A) ##ₘ ∅ := by
  intro k
  simp [get?_empty]

@[rocq_alias dimsum.examples.iris.buffer.main_hash_compiled_asm_refines_rec]
theorem main_hash_compiled_asm_refines_rec :
    trefines (asm_mod.{s} (main_compiled ∪ₘ hash_compiled))
      (rec_to_asm (Dom main_compiled ∪ Dom hash_compiled) main_hash_f2i ∅ ∅
        (rec_mod main_hash_prog)) := by
  refine trefines.trans (asm_syn_link_refines_link _ _ code_disjoint) ?_
  refine trefines.trans (asm_link_trefines _ _ _ _ _ _ main_compiled_correct hash_compiled_correct) ?_
  refine trefines.trans (rec_to_asm_combine _ _ (FnDom Main) (FnDom Hash)
    _ _ _ _ _ _ _ _ ?_ ?_ empty_regions empty_regions
    (compiled_wf _ _ _ main_base_addr (get?_insert_eq rfl) main_table)
    (compiled_wf _ _ _ hash_base_addr ?_ hash_table)
    ?_ (fun _ _ h => .inr h) (fun _ _ h => .inr h)) ?_
  · rintro a ⟨hm,hh⟩
    exact code_disjoint a ⟨mem_dom_set.mp hm,mem_dom_set.mp hh⟩
  · rintro f ⟨hm,hh⟩
    exact functions_disjoint f ⟨mem_dom_set.mp hm,mem_dom_set.mp hh⟩
  · rw [main_hash_f2i,get?_insert_ne (by decide),get?_insert_eq rfl]
  · intro f
    cases main_hash_f2i !! f <;> simp
  refine trefines.trans (rec_to_asm_trefines _ _ _ _ _ _
    (rec_link_refines_syn_link Main Hash functions_disjoint)) ?_
  have he : main_hash_f2i ∪ₘ main_hash_f2i = main_hash_f2i := by
    apply equiv_iff_eq.mp
    intro f
    rw [lookup_union]
    cases main_hash_f2i !! f <;> rfl
  rw [he,map_empty_union,map_empty_union,rec_syn_link,← insert_union_l,map_empty_union]
  exact trefines.refl _

private theorem combined_disjoint : (main_compiled ∪ₘ hash_compiled) ##ₘ buffer_asm := by
  rintro i ⟨hi,hb⟩
  rw [lookup_union_is_Some,main_range,hash_range] at hi
  rw [buffer_asm,deep_to_asm_instrs_is_Some] at hb
  have hl : buffer_asm_instrs.length = 27 := rfl
  unfold buffer_base_addr at hb
  omega

@[rocq_alias dimsum.examples.iris.buffer.buffer_example_compiled_trefines_spec]
theorem buffer_example_compiled_trefines_spec :
    trefines (asm_mod.{1} (main_compiled ∪ₘ hash_compiled ∪ₘ buffer_asm))
      (SrcMod (Dom main_compiled ∪ Dom hash_compiled)) := by
  refine trefines.trans (asm_syn_link_refines_link _ _ combined_disjoint) ?_
  refine trefines.trans (asm_link_trefines _ _ _ _ _ _
    main_hash_compiled_asm_refines_rec (trefines.refl _)) ?_
  rw [dom_union_L,← dom_buffer_asm_def]
  apply buffer_example_trefines_spec
  · intro a ha
    simp only [mem_union,mem_singleton] at ha
    rw [mem_union,mem_dom_set,mem_dom_set,main_range,hash_range]
    rcases ha with rfl | rfl <;> decide
  rintro i ⟨hi,hb⟩
  rw [dom_buffer_asm_def,mem_dom_set] at hb
  rw [← dom_union_L,mem_dom_set] at hi
  exact combined_disjoint i ⟨hi,hb⟩

end Compile

end Buffer

end

end DimSum.Examples
