/-
DimSum, dimsum_examples/coroutine_example.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
import DimSum.SpecMod
import DimSum.Examples.Rec
import DimSum.Examples.Asm
import DimSum.Examples.RecToAsm2
public import DimSum.Examples.Print
import DimSum.Examples.PrintProofs
public import DimSum.Examples.Coroutine
public import DimSum.Examples.Compiler.Compiler

/-! Compiling and linking a stream coroutine that yields the numbers 0, 1 and 2. -/

@[expose] public section

noncomputable section
namespace DimSum.Examples

namespace CoroutineExample
open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS
local stepindex Nat
local prefix:max "ι" => Ident.ofString
local notation "Regs" => GMap Ident Int
local notation "Mem" => GMap Int (Option Int)
universe s
attribute [local instance] default_rec_label_params
local bi (UPred rec_to_asmUR)
local notation "PC" => ι"PC"
local notation "SP" => ι"SP"
local notation "LR" => ι"R30"
local notation "R0" => ι"R0"
local notation "R8" => ι"R8"
local notation "MAIN" => ι"main"
local notation "STREAM" => ι"stream"
local notation "PRINT" => ι"print"
local notation "YIELD" => ι"yield"
local notation "Dom" => (fun m : GMap Int asm_instr => (FiniteMap.dom_set m : GSet Int))

@[rocq_alias dimsum.examples.coroutine_example.stream_addr]
def stream_addr : Int := 700
@[rocq_alias dimsum.examples.coroutine_example.main_addr]
def main_addr : Int := 800

@[rocq_alias dimsum.examples.coroutine_example.stream_rec]
def stream_rec : FnDef :=
  ⟨[ι"n"],[],[],
    LetE ι"_" (Call (Val (ValFn YIELD)) [Var ι"n"])
      (Call (Val (ValFn STREAM)) [BinOp (Var ι"n") AddOp (Val (ValNum 1))]),rfl⟩

@[rocq_alias dimsum.examples.coroutine_example.stream_prog]
def stream_prog : GMap Ident FnDef := <[STREAM := stream_rec]>∅

@[rocq_alias dimsum.examples.coroutine_example.main_rec]
def main_rec : FnDef :=
  ⟨[],[],[],
    LetE ι"x" (Call (Val (ValFn YIELD)) [Val (ValNum 0)])
    (LetE ι"_" (Call (Val (ValFn PRINT)) [Var ι"x"])
    (LetE ι"y" (Call (Val (ValFn YIELD)) [Val (ValNum 0)])
    (LetE ι"_" (Call (Val (ValFn PRINT)) [Var ι"y"])
      (Call (Val (ValFn YIELD)) [Val (ValNum 0)])))),rfl⟩

@[rocq_alias dimsum.examples.coroutine_example.main_prog]
def main_prog : GMap Ident FnDef := <[MAIN := main_rec]>∅

@[rocq_alias dimsum.examples.coroutine_example.all_f2i]
def all_f2i : GMap Ident Int :=
  <[YIELD := yield_addr]>(<[STREAM := stream_addr]>(<[MAIN := main_addr]>(<[PRINT := print_addr]>∅)))

abbrev stream_code := r2a_compile all_f2i 1000 stream_rec
abbrev main_code := r2a_compile all_f2i 2000 main_rec

@[rocq_alias dimsum.examples.coroutine_example.stream_asm]
def stream_asm := deep_to_asm_instrs stream_addr stream_code
@[rocq_alias dimsum.examples.coroutine_example.main_asm]
def main_asm := deep_to_asm_instrs main_addr main_code
@[rocq_alias dimsum.examples.coroutine_example.stream_asm_dom]
def stream_asm_dom : GSet Int := locked Dom stream_asm
@[rocq_alias dimsum.examples.coroutine_example.main_asm_dom]
def main_asm_dom : GSet Int := locked Dom main_asm

private def output_length : CompilerSuccess CompileError (List DeepAsmInstr) → Nat
  | CSuccess l => l.length
  | CError _ => 0

private theorem table_entry (f : Ident) (a : Int) (h : all_f2i !! f = some a) :
    f = YIELD ∧ a = yield_addr ∨ f = STREAM ∧ a = stream_addr ∨
    f = MAIN ∧ a = main_addr ∨ f = PRINT ∧ a = print_addr := by
  simp only [all_f2i,get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,_root_.or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨_,⟨rfl,rfl⟩ | ⟨_,⟨rfl,rfl⟩ | ⟨_,rfl,rfl⟩⟩⟩ <;> simp

private theorem stream_success :
    compile all_f2i 1000 stream_rec = CSuccess stream_code :=
  r2a_compile_success _ _ _

private theorem stream_length : stream_code.length = 37 := by
  have h : output_length (compile all_f2i 1000 stream_rec) = 37 := by cbv
  rw [stream_success] at h
  exact h

private theorem stream_range (a : Int) :
    (stream_asm !! a).isSome ↔ 700 ≤ a ∧ a < 737 := by
  rw [stream_asm,deep_to_asm_instrs_is_Some,stream_length]
  exact Iff.rfl

private theorem stream_table :
    map_Forall (fun f i => stream_asm !! i = none ↔ f ≠ STREAM) all_f2i := by
  intro f i h
  rw [← Option.not_isSome_iff_eq_none,stream_range]
  rcases table_entry f i h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

private theorem stream_lookup : all_f2i !! STREAM = some stream_addr := by
  rw [all_f2i,get?_insert_ne (by decide),get?_insert_eq rfl]

@[rocq_alias dimsum.examples.coroutine_example.stream_asm_refines_rec]
theorem stream_asm_refines_rec :
    trefines (asm_mod.{s} stream_asm)
      (rec_to_asm (Dom stream_asm) all_f2i ∅ ∅ (rec_mod (<[STREAM := stream_rec]>∅))) := by
  refine compile_correct 1000 _ _ _ stream_code _ stream_addr _ _ stream_success
    rfl stream_lookup stream_table ?_ rfl rfl
  simp [stream_rec]

private theorem main_success :
    compile all_f2i 2000 main_rec = CSuccess main_code :=
  r2a_compile_success _ _ _

private theorem main_length : main_code.length = 62 := by
  have h : output_length (compile all_f2i 2000 main_rec) = 62 := by cbv
  rw [main_success] at h
  exact h

private theorem main_range (a : Int) :
    (main_asm !! a).isSome ↔ 800 ≤ a ∧ a < 862 := by
  rw [main_asm,deep_to_asm_instrs_is_Some,main_length]
  exact Iff.rfl

private theorem main_table :
    map_Forall (fun f i => main_asm !! i = none ↔ f ≠ MAIN) all_f2i := by
  intro f i h
  rw [← Option.not_isSome_iff_eq_none,main_range]
  rcases table_entry f i h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

private theorem main_lookup : all_f2i !! MAIN = some main_addr := by
  rw [all_f2i,get?_insert_ne (by decide),get?_insert_ne (by decide),get?_insert_eq rfl]

@[rocq_alias dimsum.examples.coroutine_example.main_asm_refines_rec]
theorem main_asm_refines_rec :
    trefines (asm_mod.{s} main_asm)
      (rec_to_asm (Dom main_asm) all_f2i ∅ ∅ (rec_mod (<[MAIN := main_rec]>∅))) := by
  refine compile_correct 2000 _ _ _ main_code _ main_addr _ _ main_success
    rfl main_lookup main_table ?_ rfl rfl
  simp [main_rec]

private abbrev is_return : RecEvent → Prop
  | ERReturn .. => True
  | ERCall .. => False

private abbrev main_return (h : HeapState) : spec rec_event Unit void :=
  Spec.bind (TVis (Outgoing,ERReturn (ValNum 2) h ())) fun _ => TUb

private abbrev main_print (z : Int) (h : HeapState)
    (k : HeapState → spec rec_event Unit void) : spec rec_event Unit void :=
  Spec.bind (TVis (Outgoing,ERCall PRINT [ValNum z] h ())) fun _ =>
  Spec.bind (TExist RecEvent) fun e =>
  Spec.bind (TVis (Incoming,e)) fun _ =>
  Spec.bind (TAssume (is_return e)) fun _ => k (heap_of_event e)

@[rocq_alias dimsum.examples.coroutine_example.main_spec]
def main_spec : spec rec_event Unit void :=
  Spec.bind (TReceive (fun x : (Ident × List RecVal) × HeapState =>
    (Incoming,ERCall x.1.1 x.1.2 x.2 ()))) fun x =>
  Spec.bind (TAssume (x.1.1 = MAIN)) fun _ =>
  Spec.bind (TAssume (x.1.2 = [])) fun _ =>
  Spec.bind (TVis (Outgoing,ERCall PRINT [ValNum 0] x.2 ())) fun _ =>
  Spec.bind (TExist RecEvent) fun e =>
  Spec.bind (TVis (Incoming,e)) fun _ =>
  Spec.bind (TAssume (match e with | ERReturn .. => True | ERCall .. => False)) fun _ =>
  Spec.bind (TVis (Outgoing,ERCall PRINT [ValNum 1] (heap_of_event e) ())) fun _ =>
  Spec.bind (TExist RecEvent) fun e =>
  Spec.bind (TVis (Incoming,e)) fun _ =>
  Spec.bind (TAssume (match e with | ERReturn .. => True | ERCall .. => False)) fun _ =>
  Spec.bind (TVis (Outgoing,ERReturn (ValNum 2) (heap_of_event e) ())) fun _ => TUb

private abbrev main_link :=
  coro_link_trans {MAIN} {STREAM} rec_trans.{1} rec_trans.{1}

local macro "simpl_rec" : tactic =>
  `(tactic| simp (config := { decide := true }) only [expr_fill_cons,expr_fill_nil,expr_fill_item,
    List.map_nil,List.map_cons,List.zip_nil_left,subst_static,subst_l,subst,subst_mapArgs,
    List.nil_append,List.cons_append,ite_true,ite_false,option_trace,Bool.true_or,Int.reduceAdd])

local macro "accept_call" : tactic =>
  `(tactic| (
    refine ⟨?_,fun _ _ _ h => by cases h⟩
    intro f fn vs h s _ he
    cases he
    simpl_rec))

local macro "internal_call " fn:ident : tactic =>
  `(tactic| (
    tstep_i
    refine ⟨?_,fun hn => by
      simp only [main_prog,stream_prog,get?_insert_eq rfl] at hn
      contradiction⟩
    rintro fn ⟨⟩ hf _
    simp only [main_prog,stream_prog,get?_insert_eq rfl] at hf
    cases hf
    refine ⟨rfl,?_⟩
    unfold $fn:ident
    simpl_rec
    tstep_i
    rintro ls is h ⟨⟩ ⟨hl,hh⟩ _
    subst ls h
    refine ⟨by simp,?_⟩
    simpl_rec))

local macro "external_call" : tactic =>
  `(tactic| (
    tstep_i
    refine ⟨?_,?_⟩
    · intro fn s hf
      simp (disch := decide) only [main_prog,stream_prog,get?_insert_ne,get?_empty] at hf
      contradiction
    intro _))

local macro "route_yield" : tactic =>
  `(tactic| (
    rintro p s e ok ⟨_,he⟩ _
    simp only [ite_true] at he
    obtain ⟨he,hp,hs,hok⟩ := he
    subst e p s ok
    simp only [link_to_case,ite_true,List.length_cons,List.length_nil,decide_true]
    simpl_rec))

local macro "accept_return" : tactic =>
  `(tactic| (
    tstep_i
    refine ⟨(fun _ _ _ _ _ _ he => by cases he),?_⟩
    intro v h s _ he
    cases he
    simpl_rec))

local macro "print_and_return" : tactic =>
  `(tactic| (
    rintro p s e ok ⟨_,he⟩ _
    simp (config := { decide := true }) only [ite_false] at he
    obtain ⟨he,hp,hs,hok⟩ := he
    subst e p s ok
    simp only [link_to_case,ite_true,decide_true,List.getElem?_cons_zero,Option.getD_some]
    simpl_rec
    tstep_s
    refine ⟨rfl,?_⟩
    apply spec_rel_tsim_r
    tstep_i
    rintro e p s e' ok ⟨he,hp,hs,hok⟩
    subst e' s ok
    cases hp
    tstep_s
    refine ⟨e,?_⟩
    apply spec_rel_tsim_r
    tstep_s
    refine ⟨rfl,?_⟩
    apply spec_rel_tsim_r
    tstep_s
    intro he
    cases e
    · cases he
    rename_i v h st
    cases st
    apply spec_rel_tsim_r
    simp only [link_to_case,ite_true,heap_of_event]
    accept_return))

@[rocq_alias dimsum.examples.coroutine_example.main_refines_spec]
theorem main_refines_spec :
    trefines (coro_link {MAIN} {STREAM} STREAM (rec_mod.{1} main_prog) (rec_mod.{1} stream_prog))
      (spec_mod main_spec ()) := by
  apply tsim_implies_trefines
  intro n
  change (((MLFRun none,(CPFInit,some STREAM)),rec_init main_prog),rec_init stream_prog)
    ⪯{main_link,spec_trans rec_event Unit,n,false} (main_spec,())
  unfold main_spec TReceive
  tstep_i
  rintro e p s e' ok ⟨f,vs,h,⟨⟩,rfl,rfl,hp,rfl,rfl⟩
  cases hp
  tstep_s
  refine ⟨((f,vs),h),?_⟩
  apply spec_rel_tsim_r
  tstep_s
  refine ⟨rfl,?_⟩
  apply spec_rel_tsim_r
  tstep_s
  intro hf
  apply spec_rel_tsim_r
  tstep_s
  intro hv
  apply spec_rel_tsim_r
  change f = MAIN at hf
  change vs = [] at hv
  subst f vs
  simp only [link_to_case,decide_eq_true (LawfulSet.mem_singleton.mpr rfl),ite_true,rec_init]
  tstep_i
  accept_call
  internal_call main_rec
  external_call
  route_yield
  tstep_i
  accept_call
  internal_call stream_rec
  external_call
  route_yield
  accept_return
  tstep_i
  simpl_rec
  external_call
  print_and_return
  tstep_i
  simpl_rec
  external_call
  route_yield
  accept_return
  tstep_i
  simpl_rec
  tstep_i
  simpl_rec
  internal_call stream_rec
  external_call
  route_yield
  accept_return
  tstep_i
  simpl_rec
  external_call
  print_and_return
  tstep_i
  simpl_rec
  external_call
  route_yield
  accept_return
  tstep_i
  simpl_rec
  tstep_i
  simpl_rec
  internal_call stream_rec
  external_call
  route_yield
  accept_return
  tstep_i
  refine ⟨_,(),rfl,?_,?_⟩
  · trivial
  simpl_rec
  tstep_i
  rintro p s e ok ⟨_,rfl,rfl,rfl,rfl⟩ _
  tstep_s
  refine ⟨rfl,?_⟩
  apply spec_rel_tsim_r
  tstep_s

open PrintProofs

@[rocq_alias dimsum.examples.coroutine_example.stream_sp]
def stream_sp : Int := 20000
@[rocq_alias dimsum.examples.coroutine_example.stream_ssz]
def stream_ssz : Nat := 4098
@[rocq_alias dimsum.examples.coroutine_example.stream_regs_init]
def stream_regs_init : Regs := <[SP := stream_sp]>(<[PC := stream_addr]>∅)

abbrev ins := yield_asm_dom ∪ main_asm_dom ∪ stream_asm_dom
abbrev reserved :=
  r2a_mem_stack_mem (stream_regs_init !!! SP) stream_ssz ∪ₘ coro_regs_mem stream_regs_init

private abbrev final_jump (rs : Regs) : spec asm_event Unit void :=
  Spec.bind (TExist Regs) fun rs' =>
  Spec.bind (TExist Mem) fun mem' =>
  Spec.bind (TAssert (rs' !!! PC = rs !!! LR)) fun _ =>
  Spec.bind (TAssert (rs' !!! R0 = 2)) fun _ =>
  Spec.bind (TVis (Outgoing,EAJump rs' mem')) fun _ => TUb

@[rocq_alias dimsum.examples.coroutine_example.top_level_spec]
def top_level_spec : spec asm_event Unit void :=
  Spec.bind (TReceive (fun x : Regs × Mem => (Incoming,EAJump x.1 x.2))) fun x =>
  Spec.bind (TAssume (x.1 !!! PC = main_addr)) fun _ =>
  Spec.bind (TAssume (x.1 !!! LR ∉ ins ∪ Dom print_asm)) fun _ =>
  Spec.bind (TAssume (∃ sz, r2a_mem_stack_mem (x.1 !!! SP) sz ##ₘ reserved ∧
    r2a_mem_stack_mem (x.1 !!! SP) sz ∪ₘ reserved ⊆ x.2)) fun _ =>
  Spec.bind (TExist (List Int)) fun args =>
  Spec.bind (TExist Mem) fun mem =>
  Spec.bind (TAssert (print_args 0 args)) fun _ =>
  Spec.bind (TVis (Outgoing,EASyscallCall args mem)) fun _ =>
  Spec.bind (TReceive (fun x : Int × Mem => (Incoming,EASyscallRet x.1 x.2))) fun ret =>
  Spec.bind (TAssume (ret.2 = mem)) fun _ =>
  Spec.bind (TExist (List Int)) fun args =>
  Spec.bind (TExist Mem) fun mem =>
  Spec.bind (TAssert (print_args 1 args)) fun _ =>
  Spec.bind (TVis (Outgoing,EASyscallCall args mem)) fun _ =>
  Spec.bind (TReceive (fun x : Int × Mem => (Incoming,EASyscallRet x.1 x.2))) fun ret =>
  Spec.bind (TAssume (ret.2 = mem)) fun _ =>
  Spec.bind (TExist Regs) fun rs' =>
  Spec.bind (TExist Mem) fun mem' =>
  Spec.bind (TAssert (rs' !!! PC = x.1 !!! LR)) fun _ =>
  Spec.bind (TAssert (rs' !!! R0 = 2)) fun _ =>
  Spec.bind (TVis (Outgoing,EAJump rs' mem')) fun _ => TUb

private theorem yield_range (a : Int) : (yield_asm !! a).isSome ↔ 2000 ≤ a ∧ a < 2041 := by
  rw [yield_asm,deep_to_asm_instrs_is_Some,show yield_code.length = 41 by
    unfold yield_code yield_swaps
    rw [← lock]
    rfl]
  exact Iff.rfl

private theorem print_range (a : Int) : (print_asm !! a).isSome ↔ 500 ≤ a ∧ a < 503 := by
  rw [print_asm,deep_to_asm_instrs_is_Some]
  exact Iff.rfl

private theorem print_disjoint : ins ## Dom print_asm := by
  intro a
  simp only [ins,main_asm_dom,stream_asm_dom,yield_asm_dom,← lock,LawfulSet.mem_union,
    mem_dom_set,main_range,stream_range,yield_range,print_range]
  omega

private theorem print_lookup : all_f2i !! PRINT = some print_addr := by
  rw [all_f2i,get?_insert_ne (by decide),get?_insert_ne (by decide),
    get?_insert_ne (by decide),get?_insert_eq rfl]

@[rocq_alias dimsum.examples.coroutine_example.top_level_refines_spec]
theorem top_level_refines_spec :
    trefines (asm_link ins (Dom print_asm)
        (rec_to_asm ins all_f2i reserved ∅ (spec_mod main_spec ())) (spec_mod print_spec ()))
      (spec_mod top_level_spec ()) := by
  unfold top_level_spec
  refine start ins all_f2i reserved main_addr (ins ∪ Dom print_asm)
    (fun rs m => ∃ sz, r2a_mem_stack_mem (rs !!! SP) sz ##ₘ reserved ∧
      r2a_mem_stack_mem (rs !!! SP) sz ∪ₘ reserved ⊆ m)
    (fun rs => syscall 0 (syscall 1 (final_jump rs)))
    (fun h => main_print 0 h (fun h' => main_print 1 h' main_return)) main_lookup ?_ ?_
    (fun _ _ h => h) ?_
  · exact LawfulSet.mem_union.mpr (.inl (LawfulSet.mem_union.mpr (.inr (by
      rw [main_asm_dom,← lock,mem_dom_set,main_range]
      decide))))
  · exact fun _ h => LawfulSet.mem_union.mpr (.inl h)
  intro n rs hl t ht
  refine print_step _ _ _ _ _ t _ 0 ∅ is_return (fun e => main_print 1 (heap_of_event e) main_return)
    _ print_disjoint print_lookup ht (spec_equiv_equiv.refl _) (fun _ => trivial) ?_
  intro lr t' p _ ht' hp
  refine print_step _ _ _ _ _ t' _ 1 ∅ is_return (fun e => main_return (heap_of_event e))
    _ print_disjoint print_lookup ht' hp (fun _ => trivial) ?_
  intro lr' t'' p' _ ht'' _
  unfold main_return at ht''
  haveI : SpecEq t'' _ := ⟨ht''⟩
  unfold running
  tstep_i
  intro_spec
  tstep_i
  intro _ rs' m sz avs old tail heq hreg _ rest hs
  simp only [List.cons.injEq,RecToAsmStackItem.R2AI.injEq] at heq
  obtain ⟨⟨_,he,_⟩,_⟩ := heq
  rintro side s e ok ⟨he',rfl,_,rfl,hside,_⟩ _
  subst e
  rw [← he,ite_eq_right (fun h => hl (LawfulSet.mem_union.mpr (.inl h))),
    ite_eq_right (fun h => hl (LawfulSet.mem_union.mpr (.inr h)))] at hside
  subst side
  unfold final_jump
  tstep_s
  refine ⟨rs',?_⟩
  apply spec_rel_tsim_r
  tstep_s
  refine ⟨m,?_⟩
  apply spec_rel_tsim_r
  tstep_s
  refine ⟨he.symm,?_⟩
  apply spec_rel_tsim_r
  tstep_s
  refine ⟨?_,?_⟩
  · rw [hreg.1]
    simp only [vals_of_event] at hs
    iSatStart hs
    iintro ⟨-,⟨⟨-,-,hv⟩,-⟩,-⟩
    icases bigSepL2_cons_inv_left.mp $$ hv with ⟨%a,%as',%ha,hv,-⟩
    rw [r2a_val_rel]
    icases hv with %hv
    iSatStop
    subst avs
    exact hv
  apply spec_rel_tsim_r
  tstep_s
  refine ⟨rfl,?_⟩
  apply spec_rel_tsim_r
  tstep_s

private theorem compiled_wf (m : GMap Int asm_instr) (f : Ident) (a : Int)
    (ha : all_f2i !! f = some a)
    (ht : map_Forall (fun g i => m !! i = none ↔ g ≠ f) all_f2i) :
    f2i_fns_ins_wf all_f2i {f} (Dom m) := by
  constructor
  · intro g i h
    rw [mem_singleton,mem_dom_set]
    simpa only [← Option.not_isSome_iff_eq_none,Ne,Classical.not_not] using not_congr (ht _ _ h)
  · intro g hg
    obtain rfl := mem_singleton.mp hg
    exact mem_dom_set.mpr (Option.isSome_of_eq_some ha)

private theorem code_disjoint : main_asm ##ₘ stream_asm := by
  intro a
  rw [main_range,stream_range]
  omega

private theorem yield_disjoint : yield_asm ##ₘ (main_asm ∪ₘ stream_asm) := by
  intro a
  rw [yield_range,lookup_union_is_Some,main_range,stream_range]
  omega

private theorem stack_disjoint :
    r2a_mem_stack_mem (stream_regs_init !!! SP) stream_ssz ##ₘ coro_regs_mem stream_regs_init := by
  rintro i ⟨hi,hc⟩
  have hsp : stream_regs_init !!! SP = stream_sp := lookup_total_correct _ _ _ (get?_insert_eq rfl)
  rw [hsp,r2a_mem_stack_mem,lookup_union_is_Some,lookup_map_seqZ_is_Some,
    lookup_map_seqZ_is_Some] at hi
  have h : coro_regs_mem stream_regs_init !! i = none := by
    rw [coro_regs_mem,coro_regs_mem_n_lookup_None]
    unfold stream_sp stream_ssz GUARD_PAGE_SIZE at hi
    unfold coro_state_addr
    omega
  rw [h] at hc
  contradiction

private theorem table_idem : all_f2i ∪ₘ all_f2i = all_f2i := by
  apply equiv_iff_eq.mp
  intro f
  rw [lookup_union]
  cases all_f2i !! f <;> rfl

private theorem assembled :
    trefines (asm_mod.{1} (yield_asm ∪ₘ (main_asm ∪ₘ stream_asm)))
      (rec_to_asm ins all_f2i reserved ∅ (spec_mod main_spec ())) := by
  refine trefines.trans (asm_syn_link_refines_link _ _ yield_disjoint) ?_
  refine trefines.trans (asm_link_trefines _ _ _ _ _ _ (trefines.refl _)
    (asm_syn_link_refines_link _ _ code_disjoint)) ?_
  refine trefines.trans (asm_link_trefines _ _ _ _ _ _ (trefines.refl _)
    (asm_link_trefines _ _ _ _ _ _ main_asm_refines_rec stream_asm_refines_rec)) ?_
  rw [dom_union_L,show FiniteMap.dom_set yield_asm = yield_asm_dom by rw [yield_asm_dom,← lock]]
  have hy : all_f2i !! YIELD = some yield_addr := get?_insert_eq rfl
  refine trefines.trans (coro_spec STREAM stream_regs_init stream_ssz {MAIN} {STREAM}
    (rec_mod main_prog) (rec_mod stream_prog) (Dom main_asm) (Dom stream_asm) all_f2i all_f2i
    ?_ ?_ ?_ ?_ ?_ ?_ hy hy (compiled_wf _ _ _ main_lookup main_table)
    (compiled_wf _ _ _ stream_lookup stream_table) ?_ (fun _ _ h => .inr h)
    (fun _ _ h => .inr h) ?_ stack_disjoint) ?_
  · have he : stream_regs_init !!! PC = stream_addr := by
      apply lookup_total_correct
      rw [stream_regs_init,get?_insert_ne (by decide),get?_insert_eq rfl]
    rw [he,stream_lookup]
  · exact mem_singleton.mpr rfl
  · rw [LawfulSet.mem_union,mem_singleton,mem_singleton]
    decide
  · rintro a ⟨hm,hs⟩
    exact code_disjoint a ⟨mem_dom_set.mp hm,mem_dom_set.mp hs⟩
  · intro f
    rw [mem_singleton,mem_singleton]
    rintro ⟨rfl,h⟩
    exact (by decide : MAIN ≠ STREAM) h
  · rw [yield_asm_dom,← lock,← dom_union_L]
    rintro a ⟨hy,hi⟩
    exact yield_disjoint a ⟨mem_dom_set.mp hy,mem_dom_set.mp hi⟩
  · intro f
    cases all_f2i !! f <;> simp
  · rw [table_idem]
    intro f a h
    rw [yield_asm_dom,← lock,mem_dom_set,yield_range]
    rcases table_entry f a h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  rw [table_idem]
  unfold ins main_asm_dom stream_asm_dom
  rw [← lock]
  exact rec_to_asm_trefines _ _ _ _ _ _ main_refines_spec

private theorem domain_eq :
    FiniteMap.dom_set (yield_asm ∪ₘ (main_asm ∪ₘ stream_asm)) = ins := by
  unfold ins yield_asm_dom main_asm_dom stream_asm_dom
  rw [dom_union_L,dom_union_L,← lock,LawfulSet.union_assoc]

@[rocq_alias dimsum.examples.coroutine_example.complete_refinement]
theorem complete_refinement :
    trefines (asm_mod.{1} (yield_asm ∪ₘ (main_asm ∪ₘ stream_asm) ∪ₘ print_asm))
      (spec_mod top_level_spec ()) := by
  refine trefines.trans (asm_syn_link_refines_link _ _ ?_) ?_
  · rintro a ⟨hi,hp⟩
    apply print_disjoint a
    rw [← domain_eq]
    exact ⟨mem_dom_set.mpr hi,mem_dom_set.mpr hp⟩
  rw [domain_eq]
  exact trefines.trans (asm_link_trefines _ _ _ _ _ _ assembled print_asm_refines_spec)
    top_level_refines_spec

end CoroutineExample

end DimSum.Examples
