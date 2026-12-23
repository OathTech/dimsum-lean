/-
DimSum, dimsum_examples/iris/wrapper_test.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Examples.Iris.Asm
public import DimSum.Examples.Iris.Rec
public import DimSum.Examples.RecToAsm2
import DimSum.Examples.Iris.RecToAsm
import DimSum.Examples.Iris.Echo.Proofs
import DimSum.Examples.Iris.WrapperProofs

/-! A wrapped Rec client linked with assembly increment and print routines. -/

@[expose] public section

namespace DimSum.Examples

noncomputable section
namespace WrapperTest
open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS DimSum.IrisAdapter
open scoped DimSum.Hotpot
local stepindex Nat
attribute [local instance] default_rec_label_params
local prefix:max "ι" => Ident.ofString
open EchoProofs WrapperProofs

@[rocq_alias dimsum.examples.iris.wrapper_test.test_rec]
def test_rec : FnDef :=
  ⟨[],[],[(ι"x",1),(ι"y",1)],
    LetE ι"_" (Store (Var ι"x") (Val (ValNum 0))) <|
    LetE ι"_" (Store (Var ι"y") (Val (ValNum 1))) <|
    LetE ι"_" (Call (Val (ValFn ι"incr")) [Var ι"x"]) <|
    LetE ι"v" (Load (Var ι"x")) <|
    LetE ι"_" (Call (Val (ValFn ι"print")) [Var ι"v"]) <|
    LetE ι"v'" (Load (Var ι"y")) <|
    LetE ι"_" (Call (Val (ValFn ι"print")) [Var ι"v'"]) (Val (ValNum 0)),rfl⟩

@[rocq_alias dimsum.examples.iris.wrapper_test.test_prog]
def test_prog : GMap Ident FnDef := <[ι"test" := test_rec]>∅

@[rocq_alias dimsum.examples.iris.wrapper_test.test_wrapped_addr]
def test_wrapped_addr : Int := 100
@[rocq_alias dimsum.examples.iris.wrapper_test.test_wrapped_mod]
def test_wrapped_mod.{s} : Module.{s,0} asm_event :=
  rec_to_asm {test_wrapped_addr} (<[ι"test" := test_wrapped_addr]>∅) ∅ ∅ (rec_mod test_prog)

local notation "PC" => Ident.ofString "PC"
local notation "SP" => Ident.ofString "SP"
local notation "RZero" => Ident.ofString "R0"
local notation "ROne" => Ident.ofString "R1"
local notation "REight" => Ident.ofString "R8"
local notation "LR" => Ident.ofString "R30"

@[rocq_alias dimsum.examples.iris.wrapper_test.incr_addr]
def incr_addr : Int := 0
@[rocq_alias dimsum.examples.iris.wrapper_test.incr_asm]
def incr_asm : GMap Int asm_instr :=
  deep_to_asm_instrs incr_addr
    [Aload ROne RZero 0,Aadd ROne ROne (ImmediateOp 1),Astore ROne RZero 0,Aret]

@[rocq_alias dimsum.examples.iris.wrapper_test.__NR_PRINT]
def NR_PRINT : Int := 8
@[rocq_alias dimsum.examples.iris.wrapper_test.print_addr]
def print_addr : Int := 500

@[rocq_alias dimsum.examples.iris.wrapper_test.print_args]
def print_args (z : Int) (args : List Int) : Prop :=
  args.length = syscall_arg_regs.length ∧ args[0]? = some z ∧ args[8]? = some NR_PRINT

@[rocq_alias dimsum.examples.iris.wrapper_test.print_asm]
def print_asm : GMap Int asm_instr :=
  deep_to_asm_instrs print_addr [Amov REight NR_PRINT,Asyscall,Aret]

local notation "Mem" => GMap Int (Option Int)
local notation "Regs" => GMap Ident Int
local notation "Addrs" => (({(test_wrapped_addr)} ∪ FiniteMap.dom_set incr_asm) ∪ FiniteMap.dom_set print_asm : GSet Int)

@[rocq_alias dimsum.examples.iris.wrapper_test.test_spec]
def test_spec : spec asm_event Unit void :=
  Spec.bind (TReceive (fun x : Regs × Mem => (Incoming,EAJump x.1 x.2))) fun x =>
  Spec.bind (TAssume (x.1 !!! PC = test_wrapped_addr)) fun _ =>
  Spec.bind (TAssume (x.1 !!! LR ∉ Addrs)) fun _ =>
  Spec.bind (TAssume (∃ ssz : Nat, r2a_mem_stack_mem (x.1 !!! SP) ssz ⊆ x.2)) fun _ =>
  Spec.bind (TExist (List Int × Mem)) fun a₁ =>
  Spec.bind (TAssert (print_args 1 a₁.1)) fun _ =>
  Spec.bind (TVis (Outgoing,EASyscallCall a₁.1 a₁.2)) fun _ =>
  Spec.bind (TReceive (fun y : Int × Mem => (Incoming,EASyscallRet y.1 y.2))) fun y₁ =>
  Spec.bind (TAssume (a₁.2 = y₁.2)) fun _ =>
  Spec.bind (TExist (List Int × Mem)) fun a₂ =>
  Spec.bind (TAssert (print_args 1 a₂.1)) fun _ =>
  Spec.bind (TVis (Outgoing,EASyscallCall a₂.1 a₂.2)) fun _ =>
  Spec.bind (TReceive (fun y : Int × Mem => (Incoming,EASyscallRet y.1 y.2))) fun y₂ =>
  Spec.bind (TAssume (a₂.2 = y₂.2)) fun _ =>
  Spec.bind (TReceive (fun x : Regs × Mem => (Outgoing,EAJump x.1 x.2))) fun _ => TUb

section Specification
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF]
local bi (IProp GF)
local macro "spec_assoc " π:ident : tactic =>
  `(tactic| iapply (sim_gen_expr_spec_proper $π (bind_bind _ _ _) rfl).mpr)
local macro "spec_ret " π:ident : tactic =>
  `(tactic| iapply (sim_gen_expr_spec_proper $π (bind_ret_l _ _) rfl).mpr)

@[rocq_alias dimsum.examples.iris.wrapper_test.sim_test_spec]
theorem sim_test_spec [SpecGS Unit]
    (π : DSHandler (GF := GF) true Src (mtrans (spec_mod_lang (GF := GF) asm_event Unit)))
    (Φ : spec asm_event Unit void → IProp GF) :
    ⊢ spec_state.{0,1} () -∗
      (∃ regs mem, |~[(¿ EAJump regs mem) @ π]~>
        ∀ ssz, ⌜regs !!! PC = test_wrapped_addr⌝ -∗ ⌜regs !!! LR ∉ Addrs⌝ -∗
        ⌜r2a_mem_stack_mem (regs !!! SP) ssz ⊆ mem⌝ -∗
        |~[- @ π]~>
        ∃ args₁ mem₁, ⌜print_args 1 args₁⌝ ∗ |~[(¡ EASyscallCall args₁ mem₁) @ π]~>
        ∃ ret mem₁', |~[(¿ EASyscallRet ret mem₁') @ π]~> ⌜mem₁' = mem₁⌝ -∗
        |~[- @ π]~>
        ∃ args₂ mem₂, ⌜print_args 1 args₂⌝ ∗ |~[(¡ EASyscallCall args₂ mem₂) @ π]~>
        ∃ ret mem₂', |~[(¿ EASyscallRet ret mem₂') @ π]~> ⌜mem₂' = mem₂⌝ -∗
        |~[- @ π]~> ∃ rs m, |~[(¡ EAJump rs m) @ π]~> True) -∗
      SRC test_spec @ π {{ Φ }} := by
  iintro - ⟨%regs,%mem,hs⟩
  unfold test_spec TReceive
  spec_assoc π
  iapply sim_src_TExist (regs,mem)
  spec_assoc π
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with hs
  spec_ret π
  iapply sim_src_TAssume
  iintro %hpc
  iapply sim_src_TAssume
  iintro %hlr
  iapply sim_src_TAssume
  iintro %hst
  obtain ⟨ssz,hst⟩ := hst
  iapply sim_gen_expr_None
  imod hs $$ %ssz %hpc %hlr %hst with ⟨%a,%m,%ha,hs⟩
  iapply sim_src_TExist (a,m)
  iapply sim_src_TAssert _ π _ _ ha
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with ⟨%r,%m',hs⟩
  spec_assoc π
  iapply sim_src_TExist (r,m')
  spec_assoc π
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with hs
  spec_ret π
  iapply sim_src_TAssume
  iintro %he
  iapply sim_gen_expr_None
  imod hs $$ %he.symm with ⟨%a,%m,%ha,hs⟩
  iapply sim_src_TExist (a,m)
  iapply sim_src_TAssert _ π _ _ ha
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with ⟨%r,%m',hs⟩
  spec_assoc π
  iapply sim_src_TExist (r,m')
  spec_assoc π
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with hs
  spec_ret π
  iapply sim_src_TAssume
  iintro %he
  iapply sim_gen_expr_None
  imodintro
  imod hs $$ %he.symm with ⟨%rs,%m,hs⟩
  spec_assoc π
  iapply sim_src_TExist (rs,m)
  spec_assoc π
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with -
  spec_ret π
  iapply sim_src_TUb_end

end Specification

universe s
section Machine
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF]
local bi (IProp GF)
section Assembly
variable [AsmGS GF]
local notation "AsmLang" => asm_mod_lang (GF := GF)
local notation "Target" => DSHandler (GF := GF) true Tgt (mtrans AsmLang)

@[rocq_alias dimsum.examples.iris.wrapper_test.sim_print_asm]
theorem sim_print_asm (π : Target) :
    ⊢ (↪ₐ∗ print_asm) -∗
      {{[k, ∃ za z z' ret,
        PC ↦ᵣ za ∗ RZero ↦ᵣ z ∗ REight ↦ᵣ z' ∗ LR ↦ᵣ ret ∗ ⌜za = print_addr⌝ ∗
        (∀ args mem, ⌜print_args z args⌝ -∗ asm_mem_inv mem -∗
          |~[(¡ EASyscallCall args mem) @ π]~>
          ∀ r mem', |~[(¿ EASyscallRet r mem') @ π]~>
          asm_mem_inv mem' ∗ ⌜mem = mem'⌝ ∗ k ret)]}}
      ⋅ @ π
      {{[ret, ∃ z z', PC ↦ᵣ ret ∗ RZero ↦ᵣ z ∗ REight ↦ᵣ z' ∗ LR ↦ᵣ ret]}} := by
  unfold asm_spec print_asm
  iintro #hcode ⟨%za,%z,%z',%ret,hpc,hr0,hr8,hlr,%hza,hs⟩
  subst za
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 0 print_addr _ (Amov REight NR_PRINT) [Amov REight NR_PRINT,Asyscall,Aret] (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_done
  iframe hr8
  iintro !> %_ - hr8
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs1 %hp1 hpc
  rw [hp1.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 1 print_addr _ (Asyscall) [Amov REight NR_PRINT,Asyscall,Aret] (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr]
  iapply sim_tgt_asm_Syscall
  iintro !> %regs %mem
  iexists _
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_reg RZero $$ hr0
    iapply learn_regs_reg REight $$ hr8
    iapply learn_regs_reg LR $$ hlr
    iapply learn_regs_done
  iintro %hp hi
  obtain ⟨_,h0,h8,_,_⟩ := hp
  have ha : print_args z (extract_syscall_args regs) := ⟨rfl,congrArg some h0,congrArg some h8⟩
  imod hs $$ %(extract_syscall_args regs) %mem %ha hi with hs
  iexists _
  iframe hr0
  iintro %r %mem' hr0
  imod hs $$ %r %mem' with ⟨hi,-,he⟩
  iframe hi
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs2 %hp2 hpc
  rw [hp2.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 2 print_addr _ (Aret) [Amov REight NR_PRINT,Asyscall,Aret] (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg LR $$ hlr
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs3 %hp3 hpc
  rw [hp3.1]
  iapply he
  iexists r,NR_PRINT
  iframe

@[rocq_alias dimsum.examples.iris.wrapper_test.sim_incr_asm]
theorem sim_incr_asm (π : Target) :
    ⊢ (↪ₐ∗ incr_asm) -∗
      {{[k, ∃ za addr z z' ret,
        PC ↦ᵣ addr ∗ RZero ↦ᵣ za ∗ ROne ↦ᵣ z' ∗ LR ↦ᵣ ret ∗ za ↦ₐ z ∗
        ⌜addr = incr_addr⌝ ∗ k ((ret,za),z)]}}
      ⋅ @ π
      {{[x, ∃ z' z'', PC ↦ᵣ x.1.1 ∗ RZero ↦ᵣ z' ∗ ROne ↦ᵣ z'' ∗ LR ↦ᵣ x.1.1 ∗
        x.1.2 ↦ₐ (x.2 + 1)]}} := by
  unfold asm_spec incr_asm
  iintro #hcode ⟨%za,%addr,%z,%z',%ret,hpc,hr0,hr1,hlr,hm,%he,hs⟩
  subst addr
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 0 incr_addr _ (Aload ROne RZero 0)
      [Aload ROne RZero 0,Aadd ROne ROne (ImmediateOp 1),Astore ROne RZero 0,Aret] (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr]
  iapply sim_gen_asm_ReadMem π _ _ (fun v => v + 0) _ _ z _ $$ hr1 hr0 [hm]
  · rw [Int.add_zero]
    iexact hm
  iintro !> hr1 hr0 hm
  rw [Int.add_zero]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs1 %hp1 hpc
  rw [hp1.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 1 incr_addr _ (Aadd ROne ROne (ImmediateOp 1))
      [Aload ROne RZero 0,Aadd ROne ROne (ImmediateOp 1),Astore ROne RZero 0,Aret] (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg ROne $$ hr1
    iapply learn_regs_done
  iframe hr1
  iintro !> %rs2 %hp2 hr1
  rw [hp2.1]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs3 %hp3 hpc
  rw [hp3.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 2 incr_addr _ (Astore ROne RZero 0)
      [Aload ROne RZero 0,Aadd ROne ROne (ImmediateOp 1),Astore ROne RZero 0,Aret] (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr]
  iapply sim_gen_asm_WriteMem π _ _ (fun v => v + 0) _ _ z _ $$ hr1 hr0 [hm]
  · rw [Int.add_zero]
    iexact hm
  iintro !> hr1 hr0 hm
  rw [Int.add_zero]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs4 %hp4 hpc
  rw [hp4.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 3 incr_addr _ (Aret)
      [Aload ROne RZero 0,Aadd ROne ROne (ImmediateOp 1),Astore ROne RZero 0,Aret] (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg LR $$ hlr
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs5 %hp5 hpc
  rw [hp5.1]
  iapply hs
  iexists za,z + 1
  iframe

end Assembly

section RecProof
variable [RecGS GF]
local notation "RecLang" => rec_mod_lang (GF := GF)

@[rocq_alias dimsum.examples.iris.wrapper_test.test_hoare]
def test_hoare {ts : TgtSrc} (π : DSHandler (GF := GF) true ts (mtrans RecLang)) : IProp GF :=
  {{[es k, ⌜es = []⌝ ∗
    {{[es ret, ∃ l, ⌜es = [Val (ValLoc l ())]⌝ ∗ l ↦ ValNum 0 ∗ ret l]}}
      ι"incr" @ π
    {{[l _, l ↦ ValNum 1 ∗
      {{[es ret, ⌜es = [Val (ValNum 1)]⌝ ∗ ret ()]}}
        ι"print" @ π
      {{[_ _,
        {{[es ret, ⌜es = [Val (ValNum 1)]⌝ ∗ ret ()]}}
          ι"print" @ π
        {{[_ _, k ()]}}]}}]}}]}}
    ι"test" @ π {{[(_ : Unit) _, emp]}}

@[rocq_alias dimsum.examples.iris.wrapper_test.sim_test]
theorem sim_test (π : DSHandler (GF := GF) true Tgt (mtrans RecLang)) :
    ⊢ ι"test" ↪ some test_rec -∗ test_hoare π := by
  unfold test_hoare rec_hoare
  iintro #hf %es %Φ ⟨%he,hs⟩
  subst es
  iapply sim_tgt_rec_Call_internal π _ test_rec _ _ [] rfl $$ hf
  iintro %s !>
  simp only [test_rec,subst_static,subst_l,List.map_nil]
  iapply sim_tgt_rec_AllocA π _ _ [(ι"x",1),(ι"y",1)] (by simp)
  iintro %ls %hz hb !>
  simp only [List.map_cons,List.map_nil]
  ihave %hlen := bigSepL2_length $$ hb
  obtain _|⟨lx,ls⟩ := ls
  · simp at hlen
  obtain ⟨ly,rfl⟩ := List.length_eq_one_iff.mp (show ls.length = 1 by simpa using hlen)
  have hlx := hz lx (by simp)
  have hly := hz ly (by simp)
  rw [bigSepL2_cons.to_eq,bigSepL2_singleton.to_eq]
  icases hb with ⟨hx,hy⟩
  icases open_cell lx hlx $$ hx with ⟨hdx,hx⟩
  icases open_cell ly hly $$ hy with ⟨hdy,hy⟩
  simp (config := { decide := true }) only [List.map_cons,List.map_nil,subst_l,subst,subst_mapArgs,
    ite_true,ite_false,ite_self]
  iapply bind_let π
  iapply sim_gen_rec_Store π _ lx () (ValNum 0) (ValNum 0) $$ hx
  iintro hx !>
  iapply sim_gen_rec_LetE π
  imodintro
  simp (config := { decide := true }) only [subst,subst_mapArgs,List.map_cons,List.map_nil,ite_false,ite_self]
  iapply bind_let π
  iapply sim_gen_rec_Store π _ ly () (ValNum 0) (ValNum 1) $$ hy
  iintro hy !>
  iapply sim_gen_rec_LetE π
  imodintro
  simp (config := { decide := true }) only [subst,subst_mapArgs,List.map_cons,List.map_nil,ite_false,ite_self]
  iapply bind_let π
  iapply hs
  iexists lx
  iframe hx
  isplit
  · ipureintro; rfl
  iintro %v ⟨hx,hs⟩
  iapply sim_gen_rec_LetE π
  imodintro
  simp (config := { decide := true }) only [subst,subst_mapArgs,List.map_cons,List.map_nil,ite_false,ite_self]
  iapply bind_let π
  iapply sim_gen_rec_Load π _ lx () (ValNum 1) $$ hx
  iintro hx !>
  iapply sim_gen_rec_LetE π
  imodintro
  simp (config := { decide := true }) only [subst,subst_mapArgs,List.map_cons,List.map_nil,ite_true,ite_false,ite_self]
  iapply bind_let π
  iapply hs
  isplit
  · ipureintro; rfl
  iintro %v hs
  iapply sim_gen_rec_LetE π
  imodintro
  simp (config := { decide := true }) only [subst,subst_mapArgs,List.map_cons,List.map_nil,ite_false,ite_self]
  iapply bind_let π
  iapply sim_gen_rec_Load π _ ly () (ValNum 1) $$ hy
  iintro hy !>
  iapply sim_gen_rec_LetE π
  imodintro
  simp (config := { decide := true }) only [subst,subst_mapArgs,List.map_cons,List.map_nil,ite_true,ite_self]
  iapply bind_let π
  iapply hs
  isplit
  · ipureintro; rfl
  iintro %v hs
  iapply sim_gen_rec_LetE π
  imodintro
  simp only [subst]
  iapply sim_gen_expr_stop
  iexists ValNum 0
  isplit
  · ipureintro; rfl
  isplitr [hs]
  · rw [bigSepL2_cons.to_eq,bigSepL2_singleton.to_eq]
    isplitl [hdx hx]
    · iapply close_cell lx _ hlx $$ hdx hx
    iapply close_cell ly _ hly $$ hdy hy
  iintro -
  iapply hs
  itrivial

end RecProof

end Machine

@[rocq_alias dimsum.examples.iris.wrapper_test.test_f2i]
def test_f2i : GMap Ident Int :=
  <[ι"test" := test_wrapped_addr]> (<[ι"incr" := incr_addr]> (<[ι"print" := print_addr]>∅))

section Refinements
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF] [SatG GF rec_to_asmUR]
local bi (IProp GF)
local notation "Entry" => ({(test_wrapped_addr)} : GSet Int)
local notation "Bodies" => (FiniteMap.dom_set incr_asm ∪ FiniteMap.dom_set print_asm : GSet Int)
local notation "CodeMap" => (incr_asm ∪ₘ print_asm)
local notation "Entries" => (<[ι"test" := test_wrapped_addr]>∅ : GMap Ident Int)
local notation "Names" => simNames Entry Bodies
local notation "Links" => linkNames Entry
local notation "SrcMod" => spec_mod test_spec ()
local notation "SpecLang" => spec_mod_lang (GF := GF) asm_event Unit
local notation "SPi" γ:max => sim_src_handler (GF := GF) γ
local notation "TPi" γ:max => sim_tgt_handler (GF := GF) γ
local notation "LPi" γ:max δ:max => link_left_handler (TPi γ) δ
local notation "RPi" γ:max δ:max => link_right_handler (TPi γ) δ
local notation "EPi" γ:max δ:max ρ:max ω:max => prepost_handler (LPi γ δ) ρ ω
local notation "PP" => PrepostMNames
local notation "SN" => SatName rec_to_asmUR

private theorem incr_entry : incr_addr ∈ Bodies := by
  apply mem_union.mpr
  left
  rw [mem_dom_set,incr_asm,deep_to_asm_instrs_is_Some]
  decide

private theorem print_entry : print_addr ∈ Bodies := by
  apply mem_union.mpr
  right
  rw [mem_dom_set,print_asm,deep_to_asm_instrs_is_Some]
  decide

private theorem code_disjoint : incr_asm ##ₘ print_asm := by
  rintro a ⟨hi,hp⟩
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hi
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hp
  have hi := deep_to_asm_instrs_Some _ _ _ x hx
  have hp := deep_to_asm_instrs_Some _ _ _ y hy
  simp only [incr_addr,print_addr,List.length_cons,List.length_nil] at hi hp
  omega

private theorem return_outside (a : Int) (ha : a ∈ Entry) : CodeMap !! a = none := by
  obtain rfl := mem_singleton.mp ha
  rw [lookup_union_None,incr_asm,print_asm,deep_to_asm_instrs,deep_to_asm_instrs,
    lookup_map_seqZ_None,lookup_map_seqZ_None]
  decide

private theorem entries_full (f : Ident) (i : Int) (hi : i ∈ Entry) (hf : test_f2i !! f = some i) :
    Entries !! f = some i := by
  obtain rfl := mem_singleton.mp hi
  simp only [test_f2i,get?_insert_some_iff,get?_empty] at hf
  rcases hf with ⟨rfl,_⟩ | ⟨_,⟨_,he⟩ | ⟨_,⟨_,he⟩ | ⟨_,he⟩⟩⟩
  · exact get?_insert_eq rfl
  · exact absurd he (by decide)
  · exact absurd he (by decide)
  · cases he

private abbrev done_src (γ : Names) : IProp GF :=
  iprop(∃ rs m, |~[(¡ EAJump rs m) @ SPi γ]~> True)

private abbrev print_src (γ : Names) (P : IProp GF) : IProp GF :=
  iprop(∃ args mem, ⌜print_args 1 args⌝ ∗ |~[(¡ EASyscallCall args mem) @ SPi γ]~>
    ∃ r mem', |~[(¿ EASyscallRet r mem') @ SPi γ]~> ⌜mem' = mem⌝ -∗ |~[- @ SPi γ]~> P)

section Calls
variable [RecGS GF] [AsmGS GF]

private def control (γ : Names) (δ : Links) (ω : SN) (rs : Regs) : IProp GF :=
  let πr := RPi γ δ
  iprop(∃ x regs,
    Γ_tgt γ none ∗ Γ_link_in (TPi γ) none ∗
    Γ_prepost_in (LPi γ δ) (R2A (stack rs) regs) x ∗
    r2a_closed ω x regs ∗ (πr ⤆ asm_waiting πr))

private theorem jump_back (γ : Names) (δ : Links) (ρ : PP rec_trans.{1}) (ω : SN)
    (regs rs rs' : Regs) (x : UPred rec_to_asmUR) (ssz : Nat) (z : Int)
    (Φ : RecExpr → IProp GF) (ls : List Loc) (P : IProp GF)
    (hlr : regs !!! LR ∈ Entry) :
    let πl := LPi γ δ
    let πr := RPi γ δ
    let πe := prepost_handler πl ρ ω;
    ⊢ Γ_tgt γ none -∗ Γ_link_in (TPi γ) none -∗
      (πl ⤆ prepost_waiting πl ρ (R2A (R2AI true (regs !!! LR) regs :: stack rs') rs) x) -∗
      (πe ⤆ caller πe Φ) -∗ ⌈x @ᵂ sat ω⌉ -∗
      PC ↦ᵣ (regs !!! LR) -∗ (regs !!! LR) ↪ₐ none -∗
      LR ↦ᵣ (regs !!! LR) -∗ RZero ↦ᵣ z -∗
      (∀ regs', asm_reg_auth regs' -∗ reg_col r2a_tmp_registers regs' ∗ asm_reg_auth regs') -∗
      reg_col saved_registers regs -∗
      ⌈r2a_mem_stack (regs !!! SP) ssz @ᵂ sat ω⌉ -∗ r2a_exchange ω ls -∗
      (∀ m, r2a_exchange ω ls -∗ asm_mem_inv m ==∗ r2a_exchange ω [] ∗ P ∗ asm_mem_inv m) -∗
      (P -∗ control γ δ ω rs' -∗ Φ (Val (ValNum z))) -∗
      sim_gen_expr (Λ := asm_mod_lang (GF := GF)) πr [] (fun _ => iprop(False)) := by
  intro πl πr πe
  iintro hγ hL hl he hx hpc hnone h30 h0 htmp hsaved hstack hex hsync hk
  iapply sim_gen_asm_Jump_external πr _ $$ hpc hnone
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
  imod hsync $$ %mem hex hm with ⟨hex,hp,hm⟩
  imodintro
  ihave ⟨htmp,hra⟩ := htmp $$ %new hra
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
  iexists x',new
  iframe

omit [RecGS GF] [SatG GF rec_to_asmUR] in
private theorem print_syscall (γ : Names) (δ : Links)
    (args : List Int) (mem : Mem) (Q : IProp GF) (P : Int → Mem → IProp GF)
    (ha : print_args 1 args) :
    ⊢ Γ_tgt γ none -∗ Γ_link_in (TPi γ) none -∗
      (SPi γ ⤆ print_src γ Q) -∗ asm_mem_inv mem -∗
      (Γ_tgt γ none -∗ Γ_link_in (TPi γ) none -∗ (SPi γ ⤆ Q) -∗
        ∀ r, asm_mem_inv mem -∗ P r mem) -∗
      |~[(¡ EASyscallCall args mem) @ RPi γ δ]~>
        ∀ r mem', |~[(¿ EASyscallRet r mem') @ RPi γ δ]~> P r mem' := by
  iintro hγ hL hs hm hk hr
  iapply asm_link_right_handler_Syscall (π := TPi γ) (γ := δ) $$ hL
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ
  unfold print_src
  iexists args,mem
  isplit
  · ipureintro; exact ha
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
  iintro %he
  subst mem'
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ !>
  iapply asm_link_recv_intro_SyscallRet_right (π := TPi γ) (γ := δ) $$ hr
  iintro hL %ret %m
  imod hL with hL
  iintro %he
  cases he
  iapply hk $$ hγ hL hs %r hm

omit [DimsumGS GF] [RecGS GF] [SatG GF rec_to_asmUR] in
private theorem restore_tmp (r : Ident) (v : Int) (K : Regs → IProp GF) :
    ⊢ (∀ rs, asm_reg_auth rs -∗ ([∗list] r ∈ [r], r ↦ᵣ?) -∗ K rs) -∗
      r ↦ᵣ v -∗ ∀ rs, asm_reg_auth rs -∗ K rs := by
  iintro h hr %rs ha
  iapply h $$ %rs ha
  rw [bigSepL_singleton.to_eq]
  iexists v
  iexact hr

private theorem run_incr (γ : Names) (δ : Links) (ρ : PP rec_trans.{1}) (ω : SN)
    (rs' : Regs) (l : Loc) (Φ : RecExpr → IProp GF) :
    let πe := EPi γ δ ρ ω;
    ⊢ ι"incr" ↪ none -∗ asm_instrs_auth CodeMap -∗ ⌈r2a_f2i_full test_f2i @ᵂ sat ω⌉ -∗
      control γ δ ω rs' -∗ l ↦ ValNum 0 -∗
      (∀ z, l ↦ ValNum 1 -∗ control γ δ ω rs' -∗ Φ (Val (ValNum z))) -∗
      sim_gen_expr (Λ := rec_mod_lang (GF := GF)) πe
        (Call (Val (ValFn ι"incr")) [Val (ValLoc l ())]) Φ := by
  intro πe
  let πl := LPi γ δ
  let πr := RPi γ δ
  iintro #hf #hcode #hfull hctrl hv hk
  ieval (unfold control) at hctrl
  icases hctrl with ⟨%x,%rs,hγ,hL,hP,hc,hr⟩
  iapply sim_gen_rec_Call_external πe _ _ _ [ValLoc l ()] $$ hf
  iintro %h %s hi !> he
  cases s
  iapply r2a_tgt_out_Call (π := πl) (γ := ρ) (γs := ω) $$ hP hc hi
  iintro %regs %mem %ssz %x' %hpc %hlr hpc h0 h30 hm hra htmp hsaved hstack hex hargs #hf2i hx
  iapply switch_mod_redirect $$ hr
  iintro hl
  ihave %haddr := r2a_f2i_full_singleton _ _ _ _ $$ hfull hf2i
  rw [test_f2i,get?_insert_ne (by decide),get?_insert_eq rfl] at haddr
  have hpc' := (Option.some.inj haddr).symm
  iapply asm_link_left_handler_Jump_right (π := TPi γ) (γ := δ) _ _ _
    (hpc'.symm ▸ incr_entry) hpc $$ hL
  iintro hL
  iapply sim_gen_asm_waiting_intro_Jump
  simp only [ts_all_ex,ts_wand_star]
  iintro %regs' %mem' %instr -
  imod hL with hL
  iintro %heq
  cases heq
  have hsub : [ROne] ⊆+ r2a_tmp_registers :=
    Submseteq.iff_subperm.mpr (List.Sublist.subperm (by decide))
  ihave ⟨htmp,ht⟩ := reg_col_acc_sublist_tmp _ _ _ hsub $$ htmp
  ieval (simp only [bigSepL_singleton.to_eq]) at ht
  ihave #hbody := asm_subseteq_instrs_big_intro incr_asm CodeMap
    (map_union_subseteq_l _ _) $$ hcode
  ieval (simp only [bigSepL_singleton.to_eq,r2a_val_rel]) at hargs
  icases hargs with ⟨%base,%hb,#hshared⟩
  change regs !!! RZero = base + l.2 at hb
  imod r2a_exchange_heap_ptsto l [] base (ValNum 0) mem (by simp)
    $$ hshared hex hm hv with ⟨%u,hex,hcell,hu,hm⟩
  ieval (simp only [r2a_val_rel]) at hu
  icases hu with %hu
  subst u
  imodintro
  iframe hm hra
  ihave hf' := sim_incr_asm πr $$ hbody
  ieval (unfold asm_spec) at hf'
  iapply hf'
  iexists regs !!! RZero,regs !!! PC,(0 : Int),regs !!! ROne,regs !!! LR
  iframe hpc h0 ht h30
  rw [hb]
  iframe hcell
  isplit
  · ipureintro; exact hpc'
  iintro ⟨%z,%z',hpc,h0,ht,h30,hcell⟩
  ihave htmp := restore_tmp ROne $$ htmp ht
  ihave hnone := asm_instrs_intro _ _ CodeMap (return_outside _ hlr) $$ hcode
  iapply jump_back γ δ ρ ω regs rs rs' x' ssz z Φ [l] iprop(l ↦ ValNum 1) hlr
    $$ hγ hL hl he hx hpc hnone h30 h0 htmp hsaved hstack hex [hcell]
  · iintro %m hex hm
    ieval (simp only [Int.zero_add]) at hcell
    iapply r2a_exchange_mem_ptsto base (ValNum 1) l [] 1 m $$ hshared [] hex hm hcell
    simp only [r2a_val_rel]
    itrivial
  iintro hv hctrl
  iapply hk $$ %z hv hctrl

private theorem run_print (γ : Names) (δ : Links) (ρ : PP rec_trans.{1}) (ω : SN)
    (rs' : Regs) (Q : IProp GF) (Φ : RecExpr → IProp GF) :
    let πe := EPi γ δ ρ ω;
    ⊢ ι"print" ↪ none -∗ asm_instrs_auth CodeMap -∗ ⌈r2a_f2i_full test_f2i @ᵂ sat ω⌉ -∗
      control γ δ ω rs' -∗ (SPi γ ⤆ print_src γ Q) -∗
      (∀ z, control γ δ ω rs' -∗ (SPi γ ⤆ Q) -∗ Φ (Val (ValNum z))) -∗
      sim_gen_expr (Λ := rec_mod_lang (GF := GF)) πe
        (Call (Val (ValFn ι"print")) [Val (ValNum 1)]) Φ := by
  intro πe
  let πl := LPi γ δ
  let πr := RPi γ δ
  iintro #hf #hcode #hfull hctrl hs hk
  ieval (unfold control) at hctrl
  icases hctrl with ⟨%x,%rs,hγ,hL,hP,hc,hr⟩
  iapply sim_gen_rec_Call_external πe _ _ _ [ValNum 1] $$ hf
  iintro %h %s hi !> he
  cases s
  iapply r2a_tgt_out_Call (π := πl) (γ := ρ) (γs := ω) $$ hP hc hi
  iintro %regs %mem %ssz %x' %hpc %hlr hpc h0 h30 hm hra htmp hsaved hstack hex hargs #hf2i hx
  iapply switch_mod_redirect $$ hr
  iintro hl
  ihave %haddr := r2a_f2i_full_singleton _ _ _ _ $$ hfull hf2i
  rw [test_f2i,get?_insert_ne (by decide),get?_insert_ne (by decide),get?_insert_eq rfl] at haddr
  have hpc' := (Option.some.inj haddr).symm
  iapply asm_link_left_handler_Jump_right (π := TPi γ) (γ := δ) _ _ _
    (hpc'.symm ▸ print_entry) hpc $$ hL
  iintro hL
  iapply sim_gen_asm_waiting_intro_Jump
  simp only [ts_all_ex,ts_wand_star]
  iintro %regs' %mem' %instr -
  imod hL with hL
  iintro %heq
  cases heq
  have hsub : [REight] ⊆+ r2a_tmp_registers :=
    Submseteq.iff_subperm.mpr (List.Sublist.subperm (by decide))
  ihave ⟨htmp,ht⟩ := reg_col_acc_sublist_tmp _ _ _ hsub $$ htmp
  ieval (simp only [bigSepL_singleton.to_eq]) at ht
  ihave #hbody := asm_subseteq_instrs_big_intro print_asm CodeMap
    (map_union_subseteq_r _ _ code_disjoint) $$ hcode
  ieval (simp only [bigSepL_singleton.to_eq,r2a_val_rel]) at hargs
  icases hargs with %hz
  change regs !!! RZero = 1 at hz
  imodintro
  iframe hm hra
  ihave hf' := sim_print_asm πr $$ hbody
  ieval (unfold asm_spec) at hf'
  iapply hf'
  iexists regs !!! PC,regs !!! RZero,regs !!! REight,regs !!! LR
  iframe hpc h0 ht h30
  isplit
  · ipureintro; exact hpc'
  rw [hz]
  iintro %args %mem %ha hm
  iapply print_syscall γ δ args mem Q _ ha $$ hγ hL hs hm
  iintro hγ hL hs %r hm
  iframe hm
  isplit
  · ipureintro; rfl
  iintro ⟨%z,%z',hpc,h0,ht,h30⟩
  ihave htmp := restore_tmp REight $$ htmp ht
  ihave hnone := asm_instrs_intro _ _ CodeMap (return_outside _ hlr) $$ hcode
  iapply jump_back γ δ ρ ω regs rs rs' x' ssz z Φ [] iprop(emp) hlr
    $$ hγ hL hl he hx hpc hnone h30 h0 htmp hsaved hstack hex []
  · iintro %m hex hm !>
    iframe
  iintro - hctrl
  iapply hk $$ %z hctrl hs

private theorem finish_call (γ : Names) (δ : Links) (ρ : PP rec_trans.{1}) (ω : SN)
    (rs : Regs) (v : RecVal) (h : HeapState) (s : label_state) (P : IProp GF)
    (hout : rs !!! LR ∉ Addrs) :
    let πe := EPi γ δ ρ ω;
    ⊢ control γ δ ω rs -∗ (SPi γ ⤆ done_src γ) -∗ rec_inv h -∗
      |~[(¡ ERReturn v h s) @ πe]~> P := by
  intro πe
  unfold control
  iintro ⟨%x,%old,hγ,hL,hP,hc,-⟩ hs hi -
  iapply r2a_tgt_out_Return (π := LPi γ δ) (γ := ρ) (γs := ω) $$ hP hc hi
  iintro %regs %mem %ssz %z %x' hpc - - - - - hra - - - - -
  ihave %he := asm_reg_mapsto_lookup _ _ _ $$ hra hpc
  have hl : regs !!! PC ∉ Entry := by
    rw [he]
    exact fun h => hout (mem_union.mpr (.inl (mem_union.mpr (.inl h))))
  have hr : regs !!! PC ∉ Bodies := by
    rw [he]
    intro ha
    rcases mem_union.mp ha with hi | hp
    · exact hout (mem_union.mpr (.inl (mem_union.mpr (.inr hi))))
    · exact hout (mem_union.mpr (.inr hp))
  iapply asm_link_left_handler_Jump_external (π := TPi γ) (γ := δ) _ _ hl hr $$ hL
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ
  unfold done_src
  iexists regs,mem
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
  itrivial

end Calls

@[rocq_alias dimsum.examples.iris.wrapper_test.test_refines_spec]
theorem test_refines_spec [AsmPreGS GF] (rGS : RecGS GF) :
    ⊢ rec_state_interp (rec_init.{1} test_prog) none -∗
      asm_link Entry Bodies test_wrapped_mod.{1} (asm_mod.{1} CodeMap) ⪯¿¡ SrcMod := by
  change ⊢ rec_state_interp (rec_init.{1} test_prog) none -∗
    linked Entry Bodies Entries test_prog CodeMap ⪯¿¡ SrcMod
  have hpc : test_wrapped_addr ∈ Entry := mem_singleton.mpr rfl
  have haddr : test_f2i !! ι"test" = some test_wrapped_addr := get?_insert_eq rfl
  have hsub : PartialMap.submap Entries test_f2i := (map_singleton_subseteq_l _ _ _).mpr haddr
  have hfull := entries_full
  simp only [rec_state_interp,rec_init]
  iintro ⟨#hf,hh⟩
  iapply sim_io_intro (mt := linked Entry Bodies Entries test_prog CodeMap) (ms := SrcMod)
  simp only [linked,asm_link,asm_link_trans,asm_mod,spec_mod]
  iintro %γ hs ht %e hγ
  imod alloc_spec () with ⟨%g,hσ,hσ'⟩
  letI : SpecGS Unit := g
  imod sim_gen_link_alloc_state (wrapped Entry) asm_trans with ⟨%δ,hl,hr⟩
  let πl := LPi γ δ
  let πr := RPi γ δ
  imod sim_gen_prepost_alloc_state rec_trans with ⟨%ρ,hp⟩
  imod mstate_var_split δ.mnLσl (leftMod Entry Entries test_prog).m_init $$ hl with ⟨hl,hl'⟩
  imod mstate_var_split δ.mnLσr (asm_init CodeMap) $$ hr with ⟨hr,hr'⟩
  imod mstate_var_split ρ.mnPPσ (rec_init test_prog) $$ hp with ⟨hp,hp'⟩
  rw [← show (LPi γ δ).ds_handler_name = δ.mnLσl from by unfold link_left_handler; rfl,
    ← show (RPi γ δ).ds_handler_name = δ.mnLσr from by unfold link_right_handler; rfl]
  iapply sim_gen_asm_link_init (π := TPi γ) (γ := δ) _ _ none $$ hl hr ht
  iapply asm_link_waiting_intro_Jump
  simp only [ts_all_ex,ts_wand_star]
  iintro %regs %mem -
  imodintro
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in_continue γ $$ hγ
  iintro %he hγ hst
  subst e
  iapply sim_gen_expr_elim (Λ := SpecLang) () (test_spec) (SPi γ)
    (test_spec,()) (spec_equiv_equiv.refl _) $$ hst [hσ]
  · simp only [spec_mod_lang]
    iexact hσ
  iapply sim_test_spec (SPi γ) $$ hσ'
  iexists regs,mem
  imod hγ with hγ
  iintro %ssz %he %hlret %hst
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ !>
  ihave hl := ready_wrap πl ρ Entries test_prog $$ hl' hp
  iapply asm_link_recv_intro_Jump_left (π := TPi γ) (γ := δ) _ _ _ (by rw [he]; exact hpc) $$ hl
  iintro hL
  imod asmgs_alloc _ regs CodeMap initial_registers with ⟨%ag,hm,hra,#hcode,hregs⟩
  letI : AsmGS GF := ag
  icases (reg_col_app _ _ _).mp $$ hregs with ⟨hregs,hrest⟩
  ieval (simp only [(reg_col_cons _ _ _).to_eq]) at hregs
  icases hregs with ⟨hr0,hlr,hpc',-⟩
  icases (reg_col_app _ _ _).mp $$ hrest with ⟨htmp,hsaved⟩
  imod sat_alloc_open _ (r2a_res_init mem ∅ test_f2i) with ⟨%ω,hω,hres⟩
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
  iexists regs,mem,ssz,ι"test",[],[],(regs !!! PC),(regs !!! LR)
  isplit
  · ipureintro; rfl
  isplit
  · ipureintro; simp [r2a_args_pure]
  isplit
  · ipureintro; rw [he]; exact hpc
  isplit
  · ipureintro; exact fun ha => hlret (mem_union.mpr (.inl (mem_union.mpr (.inl ha))))
  iframe hpc' hr0 hlr hm hra htmp hsaved hx
  isplitl [hmm]
  · iapply r2a_mem_stack_init
    iapply weak_embed_mono (sat ω) (bigSepM_subseteq (PROP := UPred rec_to_asmUR) hst) $$ hmm
  isplit
  · rw [bigSepL2_nil.to_eq]
    itrivial
  isplit
  · rw [he]
    iapply r2a_f2i_full_to_singleton test_f2i _ _ haddr $$ hfull
  imodintro
  isplitl []
  · unfold wrapClaim r2a_mem_map
    rw [bigSepM_empty.to_eq,bigSepM_empty.to_eq]
    isplit
    · itrivial
    isplit
    · itrivial
    iapply r2a_f2i_incl_from_full test_f2i Entries Entry hsub hfull $$ hfull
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
  ihave htest := sim_test πe $$ []
  · iapply rec_fn_intro _ _ test_prog _ $$ hf
    exact get?_insert_eq rfl
  ieval (unfold test_hoare) at htest
  iapply invoke $$ htest
  isplit
  · ipureintro; rfl
  unfold rec_hoare
  iintro %es %Φ ⟨%l,%he,hv,hk⟩
  subst es
  ihave hr := ready_asm πr CodeMap $$ hcode hr'
  ihave hctrl : control γ δ ω regs $$ [hγ hL hP hclosed hr]
  · unfold control
    iexists x,regs
    iframe
  iapply run_incr γ δ ρ ω regs l Φ $$ [] hcode hfull hctrl hv
  · iapply rec_fn_intro _ _ test_prog _ $$ hf
    rw [test_prog,get?_insert_ne (by decide),get?_empty]
  iintro %v hv hctrl
  iapply hk
  isplitl [hv]
  · iexact hv
  iintro %es %Φ ⟨%he,hk⟩
  subst es
  iapply run_print γ δ ρ ω regs (print_src γ (done_src γ)) Φ $$ [] hcode hfull hctrl hs
  · iapply rec_fn_intro _ _ test_prog _ $$ hf
    rw [test_prog,get?_insert_ne (by decide),get?_empty]
  iintro %v hctrl hs
  iapply hk
  iintro %es %Φ ⟨%he,hk⟩
  subst es
  iapply run_print γ δ ρ ω regs (done_src γ) Φ $$ [] hcode hfull hctrl hs
  · iapply rec_fn_intro _ _ test_prog _ $$ hf
    rw [test_prog,get?_insert_ne (by decide),get?_empty]
  iintro %v hctrl hs
  iapply hk
  iintro %w -
  iexists w
  isplit
  · ipureintro; rfl
  iintro %h' %s hi
  iapply finish_call γ δ ρ ω regs w h' s _ hlret $$ hctrl hs hi

end Refinements

end WrapperTest

end

end DimSum.Examples
