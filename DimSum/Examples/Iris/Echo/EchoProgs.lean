/-
DimSum, dimsum_examples/iris/echo/echo_progs.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Examples.Iris.Pseudo
import DimSum.Examples.Iris.Asm
import DimSum.Examples.Iris.Rec
public import DimSum.Examples.Iris.RecToAsm
import DimSum.Examples.RecToAsm2
import DimSum.Examples.Iris.Echo.Proofs

/-! Echo programs, client triples and their Hotpot simulation proofs. -/

@[expose] public section

namespace DimSum.Examples

noncomputable section EchoProgs
open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS DimSum.IrisAdapter
open scoped DimSum.Hotpot
local stepindex Nat
attribute [local instance] default_rec_label_params
local prefix:max "ι" => Ident.ofString

@[rocq_alias dimsum.examples.iris.echo.echo_progs.echo_rec]
def echo_rec : FnDef :=
  ⟨[],[],[],
    LetE ι"c" (Call (Val (ValFn ι"getc")) [])
      (LetE ι"_" (Call (Val (ValFn ι"putc")) [Var ι"c"])
        (Call (Val (ValFn ι"echo")) [])),rfl⟩

@[rocq_alias dimsum.examples.iris.echo.echo_progs.echo_prog]
def echo_prog : GMap Ident FnDef := <[ι"echo" := echo_rec]>∅

@[rocq_alias dimsum.examples.iris.echo.echo_progs.getc_rec]
def getc_rec : FnDef :=
  ⟨[],[],[(ι"l",1)],
    LetE ι"c" (Call (Val (ValFn ι"read")) [Val (ValNum 0),Var ι"l",Val (ValNum 1)])
      (Load (Var ι"l")),rfl⟩

@[rocq_alias dimsum.examples.iris.echo.echo_progs.getc_prog]
def getc_prog : GMap Ident FnDef := <[ι"getc" := getc_rec]>∅

@[rocq_alias dimsum.examples.iris.echo.echo_progs.putc_rec]
def putc_rec : FnDef :=
  ⟨[ι"c"],[],[(ι"l",1)],
    LetE ι"_" (Store (Var ι"l") (Var ι"c"))
      (LetE ι"_" (Call (Val (ValFn ι"write")) [Val (ValNum 0),Var ι"l",Val (ValNum 1)])
        (Val (ValNum 0))),rfl⟩

@[rocq_alias dimsum.examples.iris.echo.echo_progs.putc_prog]
def putc_prog : GMap Ident FnDef := <[ι"putc" := putc_rec]>∅

local notation "Input" => (Ident × List RecVal) × HeapState
local notation "ReadArgs" => ((HeapState × Loc) × Nat) × List RecVal

@[rocq_alias dimsum.examples.iris.echo.echo_progs.putc_spec_prog]
def putc_spec_prog : spec rec_event Unit void :=
  Spec.forever (
    Spec.bind (TReceive (fun x : Input => (Incoming,ERCall x.1.1 x.1.2 x.2 ()))) fun x =>
    Spec.bind (TAssume (x.1.1 = ι"putc")) fun _ =>
    Spec.bind (TAll Int) fun v =>
    Spec.bind (TAssume (x.1.2 = [ValNum v])) fun _ =>
    let l := heap_fresh ∅ x.2
    let h' := heap_update (heap_alloc x.2 l 1) l (ValNum v)
    Spec.bind (TCallRet ι"write" [ValNum 0,ValLoc l (),ValNum 1] h' ()) fun y =>
    TVis (Outgoing,ERReturn (ValNum 0) y.1.2 ()))

@[rocq_alias dimsum.examples.iris.echo.echo_progs.putc_buf_spec_prog]
def putc_buf_spec_prog : spec rec_event (List Int) void :=
  Spec.forever (
    Spec.bind (TReceive (fun x : Input => (Incoming,ERCall x.1.1 x.1.2 x.2 ()))) fun x =>
    Spec.bind (TAll Int) fun c =>
    Spec.bind (TAssume (x.1.1 = ι"putc")) fun _ =>
    Spec.bind (TAssume (x.1.2 = [ValNum c])) fun _ =>
    Spec.bind TGet fun buf =>
    Spec.bind (TPut (c :: buf)) fun _ =>
    Spec.bind (TExist Bool) fun b =>
    Spec.bind (if b then
      let l := heap_fresh ∅ x.2
      Spec.bind TGet fun buf =>
      let h := heap_update_big (heap_alloc x.2 l buf.length) (array l (buf.map ValNum))
      Spec.bind (TCallRet ι"write" [ValNum 0,ValLoc l (),ValNum buf.length] h ()) fun y =>
      Spec.bind (TPut []) fun _ => TRet y.1.2
    else TRet x.2) fun h' =>
    TVis (Outgoing,ERReturn (ValNum 0) h' ()))

@[rocq_alias dimsum.examples.iris.echo.echo_progs.echo_rw_spec_prog]
def echo_rw_spec_prog : spec rec_event Unit void :=
  Spec.bind (TReceive (fun x : Input => (Incoming,ERCall x.1.1 x.1.2 x.2 ()))) fun x =>
  Spec.bind (TAssume (x.1.1 = ι"echo")) fun _ =>
  Spec.bind (TAssume (x.1.2 = [])) fun _ =>
  Spec.forever (
    Spec.bind (TExist ReadArgs) fun r =>
    let (((h,l),n),vs) := r
    Spec.bind (TAssert (n = vs.length)) fun _ =>
    Spec.bind (TAssert (array l vs ⊆ h.h_heap)) fun _ =>
    Spec.bind (TCallRet ι"read" [ValNum 0,ValLoc l (),ValNum n] h ()) fun y =>
    Spec.bind (TAll (List Int)) fun zs =>
    Spec.bind (TAssume (n = zs.length)) fun _ =>
    Spec.bind (TAssume (y.1.2 = heap_update_big h (array l (zs.map ValNum)))) fun _ =>
    Spec.bind (TExist (HeapState × Loc)) fun w =>
    Spec.bind (TAssert (array w.2 (zs.map ValNum) ⊆ w.1.h_heap)) fun _ =>
    Spec.bind (TCallRet ι"write" [ValNum 0,ValLoc w.2 (),ValNum n] w.1 ()) fun y =>
    TAssume (w.1 = y.1.2))

@[rocq_alias dimsum.examples.iris.echo.echo_progs.echo_rw_buf_spec_prog]
def echo_rw_buf_spec_prog : spec rec_event (List Int × List Int) void :=
  Spec.bind (TReceive (fun x : Input => (Incoming,ERCall x.1.1 x.1.2 x.2 ()))) fun x =>
  Spec.bind (TAssume (x.1.1 = ι"echo")) fun _ =>
  Spec.bind (TAssume (x.1.2 = [])) fun _ =>
  Spec.forever (
    Spec.bind (TExist Ident) fun f =>
    Spec.bind TGet fun buf =>
    Spec.bind (if f = ι"read" then
      Spec.bind (TExist ReadArgs) fun r =>
      let (((h,l),n),vs) := r
      Spec.bind (TAssert (n = vs.length)) fun _ =>
      Spec.bind (TAssert (array l vs ⊆ h.h_heap)) fun _ =>
      Spec.bind (TCallRet f [ValNum 0,ValLoc l (),ValNum n] h ()) fun y =>
      Spec.bind (TAll (List Int)) fun zs =>
      Spec.bind (TAssume (n = zs.length)) fun _ =>
      Spec.bind (TAssume (y.1.2 = heap_update_big h (array l (zs.map ValNum)))) fun _ =>
      TPut (zs ++ buf.1,buf.2)
    else if f = ι"write" then
      Spec.bind (TExist (List Int)) fun zs =>
      Spec.bind (TExist (HeapState × Loc)) fun w =>
      Spec.bind (TAssert (array w.2 (zs.map ValNum) ⊆ w.1.h_heap)) fun _ =>
      Spec.bind (TCallRet ι"write" [ValNum 0,ValLoc w.2 (),ValNum zs.length] w.1 ()) fun y =>
      Spec.bind (TAssume (w.1 = y.1.2)) fun _ =>
      TPut (buf.1,zs ++ buf.2)
    else TNb) fun _ =>
    Spec.bind TGet fun buf =>
    TAssert (buf.2 <:+ buf.1))

@[rocq_alias dimsum.examples.iris.echo.echo_progs.__NR_READ]
def NR_READ : Int := 63
@[rocq_alias dimsum.examples.iris.echo.echo_progs.read_addr]
def read_addr : Int := 630

@[rocq_alias dimsum.examples.iris.echo.echo_progs.read_asm]
def read_asm : GMap Int asm_instr :=
  deep_to_asm_instrs read_addr [Amov ι"R8" NR_READ,Asyscall,Aret]

@[rocq_alias dimsum.examples.iris.echo.echo_progs.read_args]
def read_args (args : List Int) : Prop :=
  args.length = syscall_arg_regs.length ∧ args[0]? = some 0 ∧ args[8]? = some NR_READ

@[rocq_alias dimsum.examples.iris.echo.echo_progs.__NR_WRITE]
def NR_WRITE : Int := 64
@[rocq_alias dimsum.examples.iris.echo.echo_progs.write_addr]
def write_addr : Int := 640

@[rocq_alias dimsum.examples.iris.echo.echo_progs.write_asm]
def write_asm : GMap Int asm_instr :=
  deep_to_asm_instrs write_addr [Amov ι"R8" NR_WRITE,Asyscall,Aret]

@[rocq_alias dimsum.examples.iris.echo.echo_progs.write_args]
def write_args (args : List Int) : Prop :=
  args.length = syscall_arg_regs.length ∧ args[0]? = some 0 ∧ args[8]? = some NR_WRITE

@[rocq_alias dimsum.examples.iris.echo.echo_progs.getc_addr]
def getc_addr : Int := 1000

@[rocq_alias dimsum.examples.iris.echo.echo_progs.getc_body_instrs]
def getc_body_instrs : List DeepAsmInstr :=
  [Amov ι"R0" (ImmediateOp 0),Amov ι"R1" ι"SP",Amov ι"R2" (ImmediateOp 1),Amov ι"R8" NR_READ,
    Asyscall,Aload ι"R0" ι"R1" 0]

@[rocq_alias dimsum.examples.iris.echo.echo_progs.getc_asm]
def getc_asm := asm_fn getc_addr 1 getc_body_instrs
@[rocq_alias dimsum.examples.iris.echo.echo_progs.getc_body_addr]
def getc_body_addr : Int := 1002
@[rocq_alias dimsum.examples.iris.echo.echo_progs.getc_body_asm]
def getc_body_asm := deep_to_asm_instrs getc_body_addr getc_body_instrs

@[rocq_alias dimsum.examples.iris.echo.echo_progs.putc_addr]
def putc_addr : Int := 1100

@[rocq_alias dimsum.examples.iris.echo.echo_progs.putc_body_instrs]
def putc_body_instrs : List DeepAsmInstr :=
  [Astore ι"R0" ι"SP" 0,Amov ι"R0" (ImmediateOp 0),Amov ι"R1" ι"SP",
    Amov ι"R2" (ImmediateOp 1),Amov ι"R8" NR_WRITE,Asyscall]

@[rocq_alias dimsum.examples.iris.echo.echo_progs.putc_asm]
def putc_asm := asm_fn putc_addr 1 putc_body_instrs
@[rocq_alias dimsum.examples.iris.echo.echo_progs.putc_body_addr]
def putc_body_addr : Int := 1102
@[rocq_alias dimsum.examples.iris.echo.echo_progs.putc_body_asm]
def putc_body_asm := deep_to_asm_instrs putc_body_addr putc_body_instrs
@[rocq_alias dimsum.examples.iris.echo.echo_progs.getc_wrapped_addr]
def getc_wrapped_addr : Int := 40000
@[rocq_alias dimsum.examples.iris.echo.echo_progs.echo_wrapped_addr]
def echo_wrapped_addr : Int := 30000

@[rocq_alias dimsum.examples.iris.echo.echo_progs.echo_wrapped_mod]
def echo_wrapped_mod.{s} : Module.{s,0} asm_event :=
  rec_to_asm {echo_wrapped_addr} (<[ι"echo" := echo_wrapped_addr]>∅) ∅ ∅ (rec_mod echo_prog)

local notation "Mem" => GMap Int (Option Int)
local notation "Regs" => GMap Ident Int

@[rocq_alias dimsum.examples.iris.echo.echo_progs.echo_syscall_spec_prog]
def echo_syscall_spec_prog (addrs : GSet Int) : spec asm_event Unit void :=
  Spec.bind (TReceive (fun x : Regs × Mem => (Incoming,EAJump x.1 x.2))) fun x =>
  Spec.bind (TAssume (x.1 !!! ι"PC" = echo_wrapped_addr)) fun _ =>
  Spec.bind (TAssume (x.1 !!! ι"R30" ∉ addrs)) fun _ =>
  Spec.bind (TAssume (∃ ssz : Nat, r2a_mem_stack_mem (x.1 !!! ι"SP") ssz ⊆ x.2)) fun _ =>
  Spec.forever (
    Spec.bind (TExist (List Int × Mem)) fun r =>
    Spec.bind (TAssert (read_args r.1)) fun _ =>
    Spec.bind (TExist (Int × Int)) fun p =>
    Spec.bind (TAssert (r.1[1]? = some p.1 ∧ r.1[2]? = some p.2)) fun _ =>
    Spec.bind (TVis (Outgoing,EASyscallCall r.1 r.2)) fun _ =>
    Spec.bind (TReceive (fun y : Int × Mem => (Incoming,EASyscallRet y.1 y.2))) fun y =>
    Spec.bind (TAll (List Int)) fun zs =>
    Spec.bind (TAssume (p.2 = zs.length)) fun _ =>
    Spec.bind (TAssume (FiniteMap.map_seqZ p.1 (zs.map some) ∪ₘ r.2 = y.2)) fun _ =>
    Spec.bind (TExist (List Int × Mem)) fun w =>
    Spec.bind (TAssert (write_args w.1)) fun _ =>
    Spec.bind (TExist Int) fun l =>
    Spec.bind (TAssert (w.1[1]? = some l ∧ w.1[2]? = some p.2)) fun _ =>
    Spec.bind (TAssert (FiniteMap.map_seqZ l (zs.map some) ⊆ w.2)) fun _ =>
    Spec.bind (TVis (Outgoing,EASyscallCall w.1 w.2)) fun _ =>
    Spec.bind (TReceive (fun z : Int × Mem => (Incoming,EASyscallRet z.1 z.2))) fun z =>
    TAssume (w.2 = z.2))

section PseudoPrograms
open DimSum.ITree (itree Ret)
variable {S : Type}
local notation "E" => pseudoE RecEvent S

@[rocq_alias dimsum.examples.iris.echo.echo_progs.read_into_heap]
def read_into_heap (l : Loc) (h h' : HeapState) : Prop := ∃ v, h' = heap_update h l v

@[rocq_alias dimsum.examples.iris.echo.echo_progs.echo_rw_pseudo]
def echo_rw_pseudo (heapI : InState HeapState S) (ub : Bool) (args : List RecVal) : itree E RecVal :=
  ITree.bind (assume (args = [])) fun _ =>
  ITree.forever (
    ITree.bind (if ub then rec_scramble_heap heapI else Ret ()) fun _ =>
    ITree.bind (demonic Loc) fun l =>
    ITree.bind (rec_valid heapI l) fun _ =>
    ITree.bind (rec_call heapI false (read_into_heap l) ι"read" [ValNum 0,ValLoc l (),ValNum 1]) fun _ =>
    ITree.bind (rec_load heapI l) fun v =>
    ITree.bind (assume (∃ z, v = ValNum z)) fun _ =>
    ITree.bind (if ub then rec_scramble_heap heapI else Ret ()) fun _ =>
    ITree.bind (demonic Loc) fun l' =>
    ITree.bind (rec_valid heapI l') fun _ =>
    ITree.bind (rec_load heapI l') fun v' =>
    ITree.bind (assert (v = v')) fun _ =>
    rec_call heapI false Eq ι"write" [ValNum 0,ValLoc l' (),ValNum 1])

@[rocq_alias dimsum.examples.iris.echo.echo_progs.echo_rw_pseudo_fn]
def echo_rw_pseudo_fn (heapI : InState HeapState S) (ub : Bool) : PseudoFn RecEvent S :=
  pseudo_rec_fn heapI (<[ι"echo" := echo_rw_pseudo heapI ub]>∅)

@[rocq_alias dimsum.examples.iris.echo.echo_progs.putc_buf_pseudo]
def putc_buf_pseudo (heapI : InState HeapState S) (bufI : InState (List Int) S)
    (args : List RecVal) : itree E RecVal :=
  ITree.bind (angelic Int) fun c =>
  ITree.bind (assume (args = [ValNum c])) fun _ =>
  ITree.bind (getInS bufI) fun buf =>
  ITree.bind (setInS bufI (c :: buf)) fun _ =>
  ITree.bind (demonic Bool) fun b =>
  if b then
    ITree.bind (rec_alloc heapI (c :: buf).length) fun l =>
    ITree.bind (rec_store_big heapI (array l ((c :: buf).map ValNum))) fun _ =>
    ITree.bind (rec_call heapI false (fun _ _ => True) ι"write"
      [ValNum 0,ValLoc l (),ValNum (c :: buf).length]) fun _ =>
    ITree.bind (setInS bufI []) fun _ =>
    Ret (ValNum 0)
  else Ret (ValNum 0)

@[rocq_alias dimsum.examples.iris.echo.echo_progs.putc_buf_pseudo_fn]
def putc_buf_pseudo_fn (heapI : InState HeapState S) (bufI : InState (List Int) S) : PseudoFn RecEvent S :=
  pseudo_rec_fn heapI (<[ι"putc" := putc_buf_pseudo heapI bufI]>∅)

@[rocq_alias dimsum.examples.iris.echo.echo_progs.putc_pseudo]
def putc_pseudo (heapI : InState HeapState S) (args : List RecVal) : itree E RecVal :=
  ITree.bind (angelic Int) fun c =>
  ITree.bind (assume (args = [ValNum c])) fun _ =>
  ITree.bind (rec_alloc heapI 1) fun l =>
  ITree.bind (rec_store heapI l (ValNum c)) fun _ =>
  ITree.bind (rec_call heapI false (fun _ _ => True) ι"write" [ValNum 0,ValLoc l (),ValNum 1]) fun _ =>
  Ret (ValNum 0)

@[rocq_alias dimsum.examples.iris.echo.echo_progs.putc_pseudo_fn]
def putc_pseudo_fn (heapI : InState HeapState S) : PseudoFn RecEvent S :=
  pseudo_rec_fn heapI (<[ι"putc" := putc_pseudo heapI]>∅)

end PseudoPrograms

universe s
section Machine
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF]
local bi (IProp GF)

section Triples
variable [RecGS GF] {ts : TgtSrc}
local notation "RecLang" => rec_mod_lang (GF := GF)
local notation "Handler" => DSHandler (GF := GF) true ts (mtrans RecLang)

@[rocq_alias dimsum.examples.iris.echo.echo_progs.echo_hoare]
def echo_hoare (π : Handler) : IProp GF :=
  {{[es _, ⌜es = []⌝ ∗
    bi_loop ({{ (loop : Unit → IProp GF) _,
      {{[es ret, ⌜es = []⌝ ∗ ret ()]}} ι"getc" @ π
      {{[_ v, {{[es ret, ⌜es = [Val v]⌝ ∗ ret ()]}} ι"putc" @ π {{[_ _, loop ()]}}]}} }}) ()]}}
    ι"echo" @ π {{[(_ : Unit) _, emp]}}

@[rocq_alias dimsum.examples.iris.echo.echo_progs.read_hoare]
def read_hoare (π : Handler) (n : Int) (K : List Int → IProp GF) : IProp GF :=
  {{[es ret, ∃ l vs, ⌜es = [Val (ValNum 0),Val (ValLoc l ()),Val (ValNum n)]⌝ ∗
      ([∗map] l ↦ v ∈ array l vs, l ↦ v) ∗ ⌜n = vs.length⌝ ∗ ret (l,n)]}}
    ι"read" @ π
  {{[x _, ∃ zs, ([∗map] l ↦ v ∈ array x.1 (zs.map ValNum), l ↦ v) ∗ ⌜x.2 = zs.length⌝ ∗ K zs]}}

@[rocq_alias dimsum.examples.iris.echo.echo_progs.write_hoare]
def write_hoare (π : Handler) (zs : List Int) (K : IProp GF) : IProp GF :=
  {{[es ret, ∃ l, ⌜es = [Val (ValNum 0),Val (ValLoc l ()),Val (ValNum zs.length)]⌝ ∗
      ([∗map] l ↦ v ∈ array l (zs.map ValNum), l ↦ v) ∗ ret l]}}
    ι"write" @ π
  {{[l _, ∃ vs, ([∗map] l ↦ v ∈ array l vs, l ↦ v) ∗ ⌜zs.length = vs.length⌝ ∗ K]}}

@[rocq_alias dimsum.examples.iris.echo.echo_progs.getc_hoare]
def getc_hoare (π : Handler) : IProp GF :=
  {{[es ret, ⌜es = []⌝ ∗ read_hoare π 1 ret]}}
    ι"getc" @ π
  {{[a v, ⌜a.map ValNum = [v]⌝]}}

@[rocq_alias dimsum.examples.iris.echo.echo_progs.putc_hoare]
def putc_hoare (π : Handler) : IProp GF :=
  {{[es ret, ∃ v, ⌜es = [Val (ValNum v)]⌝ ∗ write_hoare π [v] (ret ())]}}
    ι"putc" @ π
  {{[_ _, emp]}}

end Triples

section RecProofs
variable [RecGS GF]
local notation "RecLang" => rec_mod_lang (GF := GF)
local notation "Target" => DSHandler (GF := GF) true Tgt (mtrans RecLang)

open EchoProofs

@[rocq_alias dimsum.examples.iris.echo.echo_progs.sim_echo]
theorem sim_echo (π : Target) :
    ⊢ ι"echo" ↪ some echo_rec -∗ echo_hoare π := by
  unfold echo_hoare rec_hoare
  iintro #hf %es %Φ ⟨%he,h⟩
  subst es
  let goal (_ : Unit) := iprop(∀ Ψ, TGT (Call (Val (ValFn ι"echo")) []) @ π {{ Ψ }})
  ihave hw := bi_loop_ind_fixed goal _ $$ [] %() h
  · unfold goal
    iintro !> %loop %u #ih h %Ψ
    iapply sim_tgt_rec_Call_internal π _ echo_rec _ _ [] rfl $$ hf
    iintro %l !>
    simp only [echo_rec,subst_static,subst_l,List.map_nil]
    iapply sim_tgt_rec_AllocA π _ _ [] (by simp)
    iintro %ls - - !>
    simp only [List.map_nil,subst_l]
    iapply bind_let π
    iapply h
    isplit
    · ipureintro; rfl
    iintro %v h
    iapply sim_gen_rec_LetE π
    imodintro
    simp only [subst,subst_mapArgs,List.map_cons,List.map_nil,ite_true,ite_eq_left (show ι"c" ≠ ι"_" by decide)]
    iapply bind_let π
    iapply h
    isplit
    · ipureintro; rfl
    iintro %w h
    iapply sim_gen_rec_LetE π
    imodintro
    simp only [subst,subst_mapArgs,List.map_nil]
    iapply ih $$ %() h
  iapply hw $$ %Φ

omit [DimsumGS GF] in
private theorem array_one_kmap (l : Loc) (v : RecVal) :
    ([∗map] k ↦ w ∈ array l [v], k ↦ w) ⊣⊢ l ↦ v := by
  rw [array,(big_sepM_kmap_intro _ _ _).to_eq,map_seqZ_cons,map_seqZ_nil]
  refine bigSepM_singleton.trans ?_
  rw [offset_loc_0]
  exact .rfl

@[rocq_alias dimsum.examples.iris.echo.echo_progs.sim_getc]
theorem sim_getc (π : Target) :
    ⊢ ι"getc" ↪ some getc_rec -∗ getc_hoare π := by
  unfold getc_hoare read_hoare rec_hoare
  iintro #hf %es %Φ ⟨%he,hr⟩
  subst es
  iapply sim_tgt_rec_Call_internal π _ getc_rec _ _ [] rfl $$ hf
  iintro %s !>
  simp only [getc_rec,subst_static,subst_l,List.map_nil]
  iapply sim_tgt_rec_AllocA π _ _ [(ι"l",1)] (by simp)
  iintro %ls %hz hb !>
  simp only [List.map_cons,List.map_nil]
  ihave %hlen := bigSepL2_length $$ hb
  obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp hlen
  have hl := hz l (by simp)
  ihave hb := bigSepL2_singleton.mp $$ hb
  icases zero_block_array l 1 hl $$ hb with ⟨hd,hv⟩
  rw [show List.replicate (Int.toNat 1) (ValNum 0) = [ValNum 0] from rfl]
  simp only [List.map_cons,List.map_nil,subst_l,subst,subst_mapArgs,ite_true,
    ite_eq_left (show ι"l" ≠ ι"c" by decide)]
  iapply bind_let π
  iapply hr
  iexists l,[ValNum 0]
  isplit
  · ipureintro; rfl
  iframe hv
  isplit
  · ipureintro; rfl
  iintro %v ⟨%zs,hv,%hs,hw⟩
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp (show zs.length = 1 by omega)
  simp only [List.map_cons,List.map_nil]
  ihave hv := (array_one_kmap _ _).mp $$ hv
  iapply sim_gen_rec_LetE π
  imodintro
  simp only [subst]
  iapply sim_gen_rec_Load π _ l () (ValNum z) $$ hv
  iintro hv !>
  iexists ValNum z
  isplit
  · ipureintro; rfl
  isplitl [hd hv]
  · iapply bigSepL2_singleton.mpr
    iapply close_cell l _ hl $$ hd hv
  iintro -
  iapply hw
  ipureintro
  rfl

@[rocq_alias dimsum.examples.iris.echo.echo_progs.sim_putc]
theorem sim_putc (π : Target) :
    ⊢ ι"putc" ↪ some putc_rec -∗ putc_hoare π := by
  unfold putc_hoare write_hoare rec_hoare
  iintro #hf %es %Φ ⟨%z,%he,hw⟩
  subst es
  iapply sim_tgt_rec_Call_internal π _ putc_rec _ _ [ValNum z] rfl $$ hf
  iintro %s !>
  simp only [putc_rec,subst_static,subst_l,List.map_nil]
  iapply sim_tgt_rec_AllocA π _ _ [(ι"l",1)] (by simp)
  iintro %ls %hz hb !>
  simp only [List.map_cons,List.map_nil]
  ihave %hlen := bigSepL2_length $$ hb
  obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp hlen
  have hl := hz l (by simp)
  ihave hb := bigSepL2_singleton.mp $$ hb
  icases zero_block_array l 1 hl $$ hb with ⟨hd,hv⟩
  rw [show List.replicate (Int.toNat 1) (ValNum 0) = [ValNum 0] from rfl]
  simp only [List.map_cons,List.map_nil,subst_l,subst,subst_mapArgs,ite_true,
    ite_eq_left (show ι"l" ≠ ι"_" by decide),ite_eq_left (show ι"c" ≠ ι"_" by decide),
    ite_eq_right (show ι"c" ≠ ι"l" by decide)]
  iapply bind_let π
  ihave hv := (array_one_kmap _ _).mp $$ hv
  iapply sim_gen_rec_Store π _ l () (ValNum 0) (ValNum z) $$ hv
  iintro hv !>
  iapply sim_gen_rec_LetE π
  imodintro
  simp only [subst,subst_mapArgs,List.map_nil,List.map_cons]
  iapply bind_let π
  iapply hw
  iexists l
  isplit
  · ipureintro; rfl
  isplitl [hv]
  · iapply (array_one_kmap _ _).mpr $$ hv
  iintro %v ⟨%vs,hv,%he,hΦ⟩
  obtain ⟨v',rfl⟩ := List.length_eq_one_iff.mp he.symm
  ihave hv := (array_one_kmap _ _).mp $$ hv
  iapply sim_gen_rec_LetE π
  imodintro
  simp only [ite_self,subst]
  iapply sim_gen_expr_stop
  iexists ValNum 0
  isplit
  · ipureintro; rfl
  isplitl [hd hv]
  · iapply bigSepL2_singleton.mpr
    iapply close_cell l _ hl $$ hd hv
  iintro -
  iapply hΦ
  itrivial

end RecProofs

section AsmProofs
variable [AsmGS GF]
local notation "AsmLang" => asm_mod_lang (GF := GF)
local notation "Target" => DSHandler (GF := GF) true Tgt (mtrans AsmLang)
local notation "PC" => Ident.ofString "PC"
local notation "SP" => Ident.ofString "SP"
local notation "RZero" => Ident.ofString "R0"
local notation "ROne" => Ident.ofString "R1"
local notation "RTwo" => Ident.ofString "R2"
local notation "REight" => Ident.ofString "R8"
local notation "LR" => Ident.ofString "R30"

@[rocq_alias dimsum.examples.iris.echo.echo_progs.sim_getc_asm]
theorem sim_getc_asm (π : Target) :
    ⊢ (↪ₐ∗ getc_body_asm) -∗
      {{[ret, ∃ z₁ z₂ z₃ z₄ z₅ sp, PC ↦ᵣ getc_body_addr ∗ RZero ↦ᵣ z₁ ∗ ROne ↦ᵣ z₂ ∗
        RTwo ↦ᵣ z₃ ∗ REight ↦ᵣ z₄ ∗ SP ↦ᵣ sp ∗ sp ↦ₐ z₅ ∗
        (∀ args mem, ⌜read_args args⌝ -∗ ⌜args[1]? = some sp⌝ -∗
          ⌜args[2]? = some 1⌝ -∗ asm_mem_inv mem -∗ sp ↦ₐ z₅ -∗
          |~[(¡ EASyscallCall args mem) @ π]~>
          ∀ r mem', |~[(¿ EASyscallRet r mem') @ π]~>
          ∃ z, asm_mem_inv mem' ∗ sp ↦ₐ z ∗ ret (sp,z))]}}
      ⋅ @ π
      {{[x, ∃ a b c, PC ↦ᵣ (getc_body_addr + 6) ∗ x.1 ↦ₐ x.2 ∗ RZero ↦ᵣ x.2 ∗
        ROne ↦ᵣ a ∗ RTwo ↦ᵣ b ∗ REight ↦ᵣ c ∗ SP ↦ᵣ x.1]}} := by
  unfold asm_spec getc_body_asm
  iintro #hcode ⟨%z₁,%z₂,%z₃,%z₄,%z₅,%sp,hpc,hr0,hr1,hr2,hr8,hsp,hm,hs⟩
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 0 getc_body_addr _ (Amov RZero (ImmediateOp 0)) getc_body_instrs (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_done
  iframe hr0
  iintro !> %_ - hr0
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs1 %hp1 hpc
  rw [hp1.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 1 getc_body_addr _ (Amov ROne (RegisterOp SP)) getc_body_instrs (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg SP $$ hsp
    iapply learn_regs_done
  iframe hr1
  iintro !> %rs7 %hp7 hr1
  rw [hp7.1]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs2 %hp2 hpc
  rw [hp2.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 2 getc_body_addr _ (Amov RTwo (ImmediateOp 1)) getc_body_instrs (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_done
  iframe hr2
  iintro !> %_ - hr2
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs3 %hp3 hpc
  rw [hp3.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 3 getc_body_addr _ (Amov REight NR_READ) getc_body_instrs (by omega) rfl $$ hcode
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
  iintro !> %rs4 %hp4 hpc
  rw [hp4.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 4 getc_body_addr _ (Asyscall) getc_body_instrs (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr]
  iapply sim_tgt_asm_Syscall
  iintro !> %regs %mem
  iexists _
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_reg RZero $$ hr0
    iapply learn_regs_reg ROne $$ hr1
    iapply learn_regs_reg RTwo $$ hr2
    iapply learn_regs_reg REight $$ hr8
    iapply learn_regs_reg SP $$ hsp
    iapply learn_regs_done
  iintro %hp hi
  obtain ⟨_,h0,h1,h2,h8,_,_⟩ := hp
  have ha : read_args (extract_syscall_args regs) := ⟨rfl,congrArg some h0,congrArg some h8⟩
  have hb : (extract_syscall_args regs)[1]? = some sp := congrArg some h1
  have hc : (extract_syscall_args regs)[2]? = some 1 := congrArg some h2
  imod hs $$ %(extract_syscall_args regs) %mem %ha %hb %hc hi hm with hs
  iexists _
  iframe hr0
  iintro %r %mem' hr0
  imod hs $$ %r %mem' with ⟨%z,hi,hm,he⟩
  iframe hi
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs5 %hp5 hpc
  rw [hp5.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 5 getc_body_addr _ (Aload RZero ROne 0) getc_body_instrs (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr]
  iapply sim_gen_asm_ReadMem π _ _ (fun v => v + 0) _ _ z _ $$ hr0 hr1 [hm]
  · rw [Int.add_zero]
    iexact hm
  iintro !> hr0 hr1 hm
  rw [Int.add_zero]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs6 %hp6 hpc
  rw [hp6.1]
  iapply he
  rw [show getc_body_addr + 1 + 1 + 1 + 1 + 1 + 1 = getc_body_addr + 6 by omega]
  iexists sp,(1 : Int),NR_READ
  iframe

@[rocq_alias dimsum.examples.iris.echo.echo_progs.sim_putc_asm]
theorem sim_putc_asm (π : Target) :
    ⊢ (↪ₐ∗ putc_body_asm) -∗
      {{[ret, ∃ z₁ z₂ z₃ z₄ z₅ sp, PC ↦ᵣ putc_body_addr ∗ RZero ↦ᵣ z₁ ∗ ROne ↦ᵣ z₂ ∗
        RTwo ↦ᵣ z₃ ∗ REight ↦ᵣ z₄ ∗ SP ↦ᵣ sp ∗ sp ↦ₐ z₅ ∗
        (∀ args mem, ⌜write_args args⌝ -∗ ⌜args[1]? = some sp⌝ -∗
          ⌜args[2]? = some 1⌝ -∗ asm_mem_inv mem -∗ sp ↦ₐ z₁ -∗
          |~[(¡ EASyscallCall args mem) @ π]~>
          ∀ r mem', |~[(¿ EASyscallRet r mem') @ π]~>
          asm_mem_inv mem' ∗ ret sp)]}}
      ⋅ @ π
      {{[sp, ∃ a b c d, PC ↦ᵣ (putc_body_addr + 6) ∗ RZero ↦ᵣ a ∗
        ROne ↦ᵣ b ∗ RTwo ↦ᵣ c ∗ REight ↦ᵣ d ∗ SP ↦ᵣ sp]}} := by
  unfold asm_spec putc_body_asm
  iintro #hcode ⟨%z₁,%z₂,%z₃,%z₄,%z₅,%sp,hpc,hr0,hr1,hr2,hr8,hsp,hm,hs⟩
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 0 putc_body_addr _ (Astore RZero SP 0) putc_body_instrs (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr]
  iapply sim_gen_asm_WriteMem π _ _ (fun v => v + 0) _ _ z₅ _ $$ hr0 hsp [hm]
  · rw [Int.add_zero]
    iexact hm
  iintro !> hr0 hsp hm
  rw [Int.add_zero]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs1 %hp1 hpc
  rw [hp1.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 1 putc_body_addr _ (Amov RZero (ImmediateOp 0)) putc_body_instrs (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_done
  iframe hr0
  iintro !> %_ - hr0
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs2 %hp2 hpc
  rw [hp2.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 2 putc_body_addr _ (Amov ROne (RegisterOp SP)) putc_body_instrs (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg SP $$ hsp
    iapply learn_regs_done
  iframe hr1
  iintro !> %rs7 %hp7 hr1
  rw [hp7.1]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs3 %hp3 hpc
  rw [hp3.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 3 putc_body_addr _ (Amov RTwo (ImmediateOp 1)) putc_body_instrs (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_done
  iframe hr2
  iintro !> %_ - hr2
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs4 %hp4 hpc
  rw [hp4.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 4 putc_body_addr _ (Amov REight NR_WRITE) putc_body_instrs (by omega) rfl $$ hcode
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
  iintro !> %rs5 %hp5 hpc
  rw [hp5.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 5 putc_body_addr _ (Asyscall) putc_body_instrs (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr]
  iapply sim_tgt_asm_Syscall
  iintro !> %regs %mem
  iexists _
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_reg RZero $$ hr0
    iapply learn_regs_reg ROne $$ hr1
    iapply learn_regs_reg RTwo $$ hr2
    iapply learn_regs_reg REight $$ hr8
    iapply learn_regs_reg SP $$ hsp
    iapply learn_regs_done
  iintro %hp hi
  obtain ⟨_,h0,h1,h2,h8,_,_⟩ := hp
  have ha : write_args (extract_syscall_args regs) := ⟨rfl,congrArg some h0,congrArg some h8⟩
  have hb : (extract_syscall_args regs)[1]? = some sp := congrArg some h1
  have hc : (extract_syscall_args regs)[2]? = some 1 := congrArg some h2
  imod hs $$ %(extract_syscall_args regs) %mem %ha %hb %hc hi hm with hs
  iexists _
  iframe hr0
  iintro %r %mem' hr0
  imod hs $$ %r %mem' with ⟨hi,he⟩
  iframe hi
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs6 %hp6 hpc
  rw [hp6.1]
  iapply he
  rw [show putc_body_addr + 1 + 1 + 1 + 1 + 1 + 1 = putc_body_addr + 6 by omega]
  iexists r,sp,(1 : Int),NR_WRITE
  iframe

@[rocq_alias dimsum.examples.iris.echo.echo_progs.sim_read_asm]
theorem sim_read_asm (π : Target) :
    ⊢ (↪ₐ∗ read_asm) -∗
      {{[k, ∃ z₁ z₂ z₃ addr, ∃ len : Int, ∃ ret, ∃ vs : List Int,
        ⌜z₁ = read_addr⌝ ∗ ⌜z₂ = 0⌝ ∗ ⌜len = vs.length⌝ ∗
        PC ↦ᵣ z₁ ∗ RZero ↦ᵣ z₂ ∗ ROne ↦ᵣ addr ∗ RTwo ↦ᵣ len ∗ REight ↦ᵣ z₃ ∗ LR ↦ᵣ ret ∗
        ([∗map] a ↦ v ∈ (FiniteMap.map_seqZ addr vs : GMap Int Int), a ↦ₐ v) ∗
        (∀ args mem, ⌜read_args args⌝ -∗ ⌜args[1]? = some addr⌝ -∗
          ⌜args[2]? = some len⌝ -∗ asm_mem_inv mem -∗
          ([∗map] a ↦ v ∈ (FiniteMap.map_seqZ addr vs : GMap Int Int), a ↦ₐ v) -∗
          |~[(¡ EASyscallCall args mem) @ π]~>
          ∀ r mem', |~[(¿ EASyscallRet r mem') @ π]~>
          ∃ vs, asm_mem_inv mem' ∗
            ([∗map] a ↦ v ∈ (FiniteMap.map_seqZ addr vs : GMap Int Int), a ↦ₐ v) ∗
            ⌜len = vs.length⌝ ∗ k ((((addr,len),vs),ret),r))]}}
      ⋅ @ π
      {{[x, ∃ a b c, PC ↦ᵣ x.1.2 ∗ RZero ↦ᵣ x.2 ∗ ROne ↦ᵣ a ∗ RTwo ↦ᵣ b ∗ REight ↦ᵣ c ∗ LR ↦ᵣ x.1.2 ∗
        ([∗map] a ↦ v ∈ (FiniteMap.map_seqZ x.1.1.1.1 x.1.1.2 : GMap Int Int), a ↦ₐ v)]}} := by
  unfold asm_spec read_asm
  iintro #hcode ⟨%z₁,%z₂,%z₃,%addr,%len,%ret,%vs,%h₁,%h₂,%hl,hpc,hr0,hr1,hr2,hr8,hlr,hm,hs⟩
  subst z₁ z₂ len
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 0 read_addr _ (Amov REight NR_READ) [Amov REight NR_READ,Asyscall,Aret] (by omega) rfl $$ hcode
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
  · iapply asm_instrs_big_lookup_deep 1 read_addr _ (Asyscall) [Amov REight NR_READ,Asyscall,Aret] (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr]
  iapply sim_tgt_asm_Syscall
  iintro !> %regs %mem
  iexists _
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_reg RZero $$ hr0
    iapply learn_regs_reg ROne $$ hr1
    iapply learn_regs_reg RTwo $$ hr2
    iapply learn_regs_reg REight $$ hr8
    iapply learn_regs_reg LR $$ hlr
    iapply learn_regs_done
  iintro %hp hi
  obtain ⟨_,h0,h1,h2,h8,_,_⟩ := hp
  have ha : read_args (extract_syscall_args regs) := ⟨rfl,congrArg some h0,congrArg some h8⟩
  have hb : (extract_syscall_args regs)[1]? = some addr := congrArg some h1
  have hc : (extract_syscall_args regs)[2]? = some (vs.length : Int) := congrArg some h2
  imod hs $$ %(extract_syscall_args regs) %mem %ha %hb %hc hi hm with hs
  iexists _
  iframe hr0
  iintro %r %mem' hr0
  imod hs $$ %r %mem' with ⟨%vs',hi,hm,%hv,he⟩
  iframe hi
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs2 %hp2 hpc
  rw [hp2.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 2 read_addr _ (Aret) [Amov REight NR_READ,Asyscall,Aret] (by omega) rfl $$ hcode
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
  iexists addr,(vs.length : Int),NR_READ
  iframe

end AsmProofs

end Machine

section SpecProofs
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF]
local bi (IProp GF)
local notation "HeapOwn" => BiOwn (IProp GF) heapUR
local notation "Lang" S:max => spec_mod_lang (GF := GF) rec_event S
local notation "Target" S:max => DSHandler (GF := GF) true Tgt (mtrans (Lang S))
local notation "Source" S:max => DSHandler (GF := GF) true Src (mtrans (Lang S))
local notation "Post" S:max => spec rec_event S void → IProp GF

@[rocq_alias dimsum.examples.iris.echo.echo_progs.putc_loop]
def putc_loop (γ : HeapOwn) (π : DSHandler (GF := GF) true Tgt (spec_trans rec_event Unit)) : Unit → IProp GF :=
  bi_loop ({{ loop _,
    iprop(∀ f es h, |~[(¿ ERCall f es h ()) @ π]~>
      ∃ v, ⌜f = ι"putc"⌝ ∗ ⌜es = [ValNum v]⌝ ∗ heapUR_inv γ h ∗
      ∀ l h', heapUR_inv γ h' -∗ l ↦[γ] (ValNum v) -∗
      |~[(¡ ERCall ι"write" [ValNum 0,ValLoc l (),ValNum 1] h' ()) @ π]~>
      ∀ e, |~[(¿ e) @ π]~>
      ∃ v' h'', ⌜e = ERReturn v' h'' ()⌝ ∗ heapUR_inv γ h'' ∗ l ↦[γ] (ValNum v) ∗
      (∀ h₃, heapUR_inv γ h₃ -∗ |~[(¡ ERReturn (ValNum 0) h₃ ()) @ π]~>
        loop ())) }})

@[rocq_alias dimsum.examples.iris.echo.echo_progs.sim_putc_spec_prog]
theorem sim_putc_spec_prog (γ : HeapOwn) (sGS : SpecGS Unit) (π : Target Unit) (Φ : Post Unit) :
    ⊢ spec_state.{0,1} () -∗ putc_loop γ π () -∗ TGT putc_spec_prog @ π {{ Φ }} := by
  unfold putc_loop
  iintro - hs
  iapply bi_loop_ind_fixed (fun _ : Unit => iprop(TGT putc_spec_prog @ π {{ Φ }})) _ $$ [] %() hs
  iintro !> %loop %x #ih hs
  conv => rhs; arg -2; unfold putc_spec_prog
  iapply (sim_gen_expr_spec_proper π (unfold_forever _) rfl).mpr
  iapply sim_gen_spec_bind_bind
  conv => rhs; arg -2; arg -2; unfold TReceive
  iapply sim_gen_spec_bind_bind
  iapply sim_tgt_TExist
  iintro %x !>
  rcases x with ⟨⟨f,es⟩,h⟩
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  imodintro
  imod hs $$ %f %es %h with ⟨%v,%hf,%hes,hi,hs⟩
  subst f es
  iapply sim_gen_spec_bind_ret
  iapply sim_gen_spec_bind_bind
  iapply sim_tgt_TAssume _ π _ _ rfl
  imodintro
  iapply sim_gen_spec_bind_bind
  iapply sim_tgt_TAll v
  imodintro
  iapply sim_gen_spec_bind_bind
  iapply sim_tgt_TAssume _ π _ _ rfl
  imodintro
  iapply sim_gen_spec_bind_bind
  let l := heap_fresh ∅ h
  have hl : heap_is_fresh h l := heap_fresh_is_fresh _ _
  imod heapUR_alloc γ h l 1 hl $$ hi with ⟨hi,hb⟩
  icases zero_block_array l 1 hl.2.1 $$ hb with ⟨-,hv⟩
  rw [show List.replicate (Int.toNat 1) (ValNum 0) = [ValNum 0] from rfl,array_singleton]
  icases (bigSepM_insert (get?_empty l)).mp $$ hv with ⟨hv,-⟩
  imod heapUR_update γ (ValNum v) (heap_alloc h l 1) l (ValNum 0) $$ hi hv with ⟨hi,hv⟩
  iapply sim_tgt_TCallRet
  imod hs $$ %l %(heap_update (heap_alloc h l 1) l (ValNum v)) hi hv with hs
  iintro %e
  imod hs $$ %e with ⟨%w,%h',%he,hi,-,hs⟩
  subst e
  iexists w,h',()
  isplit
  · ipureintro; rfl
  iapply sim_gen_TVis
  imodintro
  imod hs $$ %h' hi with hs
  unfold putc_spec_prog
  iapply ih $$ %() hs

@[rocq_alias dimsum.examples.iris.echo.echo_progs.putc_buf_loop]
def putc_buf_loop (γ : HeapOwn) (π : DSHandler (GF := GF) true Tgt (spec_trans rec_event (List Int))) :
    List Int → IProp GF :=
  bi_loop ({{ loop buf,
    iprop(∀ f es h, |~[(¿ ERCall f es h ()) @ π]~>
      ∃ v, ⌜f = ι"putc"⌝ ∗ ⌜es = [ValNum v]⌝ ∗
      ∀ b : Bool, if b then
        iprop(heapUR_inv γ h ∗
          ∀ l h', heapUR_inv γ h' -∗
          ([∗map] k ↦ w ∈ array l ((v :: buf).map ValNum), k ↦[γ] w) -∗
          |~[(¡ ERCall ι"write" [ValNum 0,ValLoc l (),ValNum (v :: buf).length] h' ()) @ π]~>
          ∀ e, |~[(¿ e) @ π]~>
          ∃ v' h'', ⌜e = ERReturn v' h'' ()⌝ ∗ heapUR_inv γ h'' ∗
          (∀ h₃, heapUR_inv γ h₃ -∗ |~[(¡ ERReturn (ValNum 0) h₃ ()) @ π]~> loop []))
      else iprop(|~[(¡ ERReturn (ValNum 0) h ()) @ π]~> loop (v :: buf))) }})

@[rocq_alias dimsum.examples.iris.echo.echo_progs.sim_putc_buf_spec_prog]
theorem sim_putc_buf_spec_prog (sGS : SpecGS (List Int)) (π : Target (List Int))
    (Φ : Post (List Int)) (γ : HeapOwn) :
    ⊢ spec_state.{0,1} ([] : List Int) -∗ putc_buf_loop γ π [] -∗
      TGT putc_buf_spec_prog @ π {{ Φ }} := by
  unfold putc_buf_loop
  iintro hσ hs
  iapply bi_loop_ind_fixed (fun buf : List Int =>
    iprop(spec_state.{0,1} buf -∗ TGT putc_buf_spec_prog @ π {{ Φ }})) _ $$ [] %([] : List Int) hs hσ
  iintro !> %loop %buf #ih hs hσ
  conv => rhs; arg -2; unfold putc_buf_spec_prog
  iapply (sim_gen_expr_spec_proper π (unfold_forever _) rfl).mpr
  iapply sim_gen_spec_bind_bind
  conv => rhs; arg -2; arg -2; unfold TReceive
  iapply sim_gen_spec_bind_bind
  iapply sim_tgt_TExist
  iintro %x !>
  rcases x with ⟨⟨f,es⟩,h⟩
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  imodintro
  imod hs $$ %f %es %h with ⟨%z,%hf,%hes,hs⟩
  subst f es
  iapply sim_gen_spec_bind_ret
  iapply sim_gen_spec_bind_bind
  iapply sim_tgt_TAll z
  imodintro
  iapply sim_gen_spec_bind_bind
  iapply sim_tgt_TAssume _ π _ _ rfl
  imodintro
  iapply sim_gen_spec_bind_bind
  iapply sim_tgt_TAssume _ π _ _ rfl
  imodintro
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TGet _ π _ buf
  isplit
  · iexact hσ
  imodintro
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TPut _ π _ buf (z :: buf) $$ hσ
  iintro hσ !>
  iapply sim_gen_spec_bind_bind
  iapply sim_tgt_TExist
  iintro %b !>
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    iapply sim_gen_spec_bind_bind
    iapply sim_gen_spec_bind_ret
    iapply sim_gen_TVis
    imodintro
    ihave hs := hs $$ %false
    simp only [Bool.false_eq_true,ite_false]
    imod hs with hs
    unfold putc_buf_spec_prog
    iapply ih $$ %(z :: buf) hs hσ
  simp only [ite_true]
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_spec_bind_bind
  ihave hs := hs $$ %true
  simp only [ite_true]
  icases hs with ⟨hi,hs⟩
  let l := heap_fresh ∅ h
  let n := (z :: buf).length
  have hl : heap_is_fresh h l := heap_fresh_is_fresh _ _
  imod heapUR_alloc γ h l n hl $$ hi with ⟨hi,hb⟩
  icases zero_block_array l n hl.2.1 $$ hb with ⟨-,hv⟩
  let m := array l ((z :: buf).map ValNum)
  have hd := array_dom_eq l ((z :: buf).map ValNum)
    (List.replicate (Int.toNat n) (ValNum 0)) (by rw [List.length_map,List.length_replicate,Int.toNat_natCast])
  imod heapUR_update_big γ m (heap_alloc h l n) _ hd $$ hi hv with ⟨hi,hv⟩
  iapply sim_gen_TGet _ π _ (z :: buf)
  isplit
  · iexact hσ
  imodintro
  iapply sim_gen_spec_bind_bind
  iapply sim_tgt_TCallRet
  imod hs $$ %l %(heap_update_big (heap_alloc h l n) m) hi hv with hs
  iintro %e
  imod hs $$ %e with ⟨%w,%h',%he,hi,hs⟩
  subst e
  iexists w,h',()
  isplit
  · ipureintro; rfl
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TPut _ π _ (z :: buf) [] $$ hσ
  iintro hσ !>
  iapply sim_gen_spec_bind_ret
  iapply sim_gen_TVis
  imodintro
  imod hs $$ %h' hi with hs
  unfold putc_buf_spec_prog
  iapply ih $$ %([] : List Int) hs hσ

@[rocq_alias dimsum.examples.iris.echo.echo_progs.sim_echo_rw_spec_prog]
theorem sim_echo_rw_spec_prog (γ : HeapOwn) [SpecGS Unit] (π : Source Unit) (Φ : Post Unit) :
    ⊢ spec_state.{0,1} () -∗
      (∃ f es h, |~[(¿ ERCall f es h ()) @ π]~>
       ⌜f = ι"echo"⌝ -∗ ⌜es = []⌝ -∗
       |~[- @ π]~> bi_loop ({{ (loop : Unit → IProp GF) _,
        iprop(∃ l, ∃ n : Nat, ∃ h vs,
          heapUR_inv γ h ∗ ([∗map] k ↦ v ∈ array l vs, k ↦[γ] v) ∗ ⌜n = vs.length⌝ ∗
          |~[(¡ ERCall ι"read" [ValNum 0,ValLoc l (),ValNum n] h ()) @ π]~>
          ∃ e, |~[(¿ e) @ π]~>
          ∀ ret, ∀ vs' : List Int, ∀ h', ⌜e = ERReturn ret h' ()⌝ -∗ ⌜n = vs'.length⌝ -∗
          heapUR_inv γ h' -∗ ([∗map] k ↦ v ∈ array l (vs'.map ValNum), k ↦[γ] v) -∗
          |~[- @ π]~> ∃ h l,
          heapUR_inv γ h ∗ ([∗map] k ↦ v ∈ array l (vs'.map ValNum), k ↦[γ] v) ∗
          |~[(¡ ERCall ι"write" [ValNum 0,ValLoc l (),ValNum n] h ()) @ π]~>
          ∃ e, |~[(¿ e) @ π]~>
          ∀ v h', ⌜e = ERReturn v h' ()⌝ -∗
          heapUR_inv γ h' -∗ ([∗map] k ↦ v ∈ array l (vs'.map ValNum), k ↦[γ] v) -∗
          |~[- @ π]~> loop ()) }}) ()) -∗
      SRC echo_rw_spec_prog @ π {{ Φ }} := by
  iintro - ⟨%f,%es,%h,hs⟩
  unfold echo_rw_spec_prog TReceive
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist ((f,es),h)
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with hs
  iapply sim_gen_spec_bind_ret
  iapply sim_src_TAssume
  iintro %hf
  iapply sim_src_TAssume
  iintro %hes
  iapply sim_gen_expr_None
  imod hs $$ %hf %hes with hs
  iapply bi_loop_ind_fixed (fun _ : Unit => iprop(SRC _ @ π {{ Φ }})) _ $$ [] %() hs
  iintro !> %loop %u #ih ⟨%l,%n,%hr,%vs,hi,hv,%hn,hs⟩
  iapply (sim_gen_expr_spec_proper π (unfold_forever _) rfl).mpr
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist (((hr,l),n),vs)
  iapply sim_gen_spec_bind_bind
  ihave %hl := heapUR_lookup_big γ hr _ (.own 1) $$ hi hv
  iapply sim_src_TAssert _ π _ _ hn
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssert _ π _ _ hl
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TCallRet
  imod hs with ⟨%e,hs⟩
  imodintro
  iexists e
  imod hs with hs
  iintro %v %hr' %s %he
  cases s
  subst e
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAll
  iintro %zs
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssume
  iintro %hz
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssume
  iintro %hh
  dsimp only at hh hz
  subst hr'
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_expr_None
  have hd := array_dom_eq l (zs.map ValNum) vs (by rw [List.length_map,← hz,hn])
  imod heapUR_update_big γ (array l (zs.map ValNum)) hr _ hd $$ hi hv with ⟨hi,hv⟩
  imod hs $$ %v %zs %(heap_update_big hr (array l (zs.map ValNum))) %rfl %hz hi hv with
    ⟨%hw,%l',hi,hv,hs⟩
  ihave %hl := heapUR_lookup_big γ hw _ (.own 1) $$ hi hv
  iapply sim_src_TExist (hw,l')
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssert _ π _ _ hl
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TCallRet
  imod hs with ⟨%e,hs⟩
  imodintro
  iexists e
  imod hs with hs
  iintro %w %hw' %s %he
  cases s
  subst e
  iapply sim_src_TAssume
  iintro %hh
  dsimp only at hh
  subst hw'
  iapply sim_gen_expr_None
  imod hs $$ %w %hw %rfl hi hv with hs
  iapply ih $$ %() hs

local notation "Bufs" => List Int × List Int

@[rocq_alias dimsum.examples.iris.echo.echo_progs.echo_rw_buf_loop]
def echo_rw_buf_loop (γ : HeapOwn) (π : DSHandler (GF := GF) true Src (spec_trans rec_event Bufs)) :
    Bufs → IProp GF :=
  bi_loop ({{ loop bufs,
    let (rb,wb) := bufs
    iprop(∃ b : Bool, if b then
      iprop(∃ l h, ∃ n : Nat, ∃ vs,
        ⌜wb <:+ rb⌝ ∗ heapUR_inv γ h ∗
        ([∗map] k ↦ v ∈ array l vs, k ↦[γ] v) ∗ ⌜n = vs.length⌝ ∗
        |~[(¡ ERCall ι"read" [ValNum 0,ValLoc l (),ValNum n] h ()) @ π]~>
        ∃ e, |~[(¿ e) @ π]~>
        ∀ ret, ∀ zs : List Int, ∀ h', ⌜e = ERReturn ret h' ()⌝ -∗ ⌜n = zs.length⌝ -∗
        heapUR_inv γ h' -∗ ([∗map] k ↦ v ∈ array l (zs.map ValNum), k ↦[γ] v) -∗
        |~[- @ π]~> loop (zs ++ rb,wb))
    else
      iprop(∃ h l, ∃ zs : List Int,
        ⌜zs ++ wb <:+ rb⌝ ∗ heapUR_inv γ h ∗ ([∗map] k ↦ v ∈ array l (zs.map ValNum), k ↦[γ] v) ∗
        |~[(¡ ERCall ι"write" [ValNum 0,ValLoc l (),ValNum zs.length] h ()) @ π]~>
        ∃ e, |~[(¿ e) @ π]~>
        ∀ v h', ⌜e = ERReturn v h' ()⌝ -∗
        heapUR_inv γ h' -∗ ([∗map] k ↦ v ∈ array l (zs.map ValNum), k ↦[γ] v) -∗
        |~[- @ π]~> loop (rb,zs ++ wb))) }})

@[rocq_alias dimsum.examples.iris.echo.echo_progs.sim_echo_rw_buf_spec_prog]
theorem sim_echo_rw_buf_spec_prog (γ : HeapOwn) [SpecGS Bufs] (π : Source Bufs) (Φ : Post Bufs) :
    ⊢ spec_state.{0,1} (([],[]) : Bufs) -∗
      (∃ f es h, |~[(¿ ERCall f es h ()) @ π]~>
        ⌜f = ι"echo"⌝ -∗ ⌜es = []⌝ -∗
        |~[- @ π]~> echo_rw_buf_loop γ π ([],[])) -∗
      SRC echo_rw_buf_spec_prog @ π {{ Φ }} := by
  iintro hσ ⟨%f,%es,%h,hs⟩
  unfold echo_rw_buf_spec_prog TReceive echo_rw_buf_loop
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist ((f,es),h)
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with hs
  iapply sim_gen_spec_bind_ret
  iapply sim_src_TAssume
  iintro %hf
  iapply sim_src_TAssume
  iintro %hes
  iapply sim_gen_expr_None
  imod hs $$ %hf %hes with hs
  iapply bi_loop_ind_fixed (fun b : Bufs =>
    iprop(spec_state.{0,1} b -∗ SRC _ @ π {{ Φ }})) _ $$ [] %(([],[]) : Bufs) hs hσ
  iintro !> %loop %buf #ih hs hσ
  rcases buf with ⟨rb,wb⟩
  dsimp only [curly_lambda2]
  icases hs with ⟨%b,hs⟩
  cases b with
  | true =>
    simp only [ite_true]
    icases hs with ⟨%l,%hr,%n,%vs,%hsuf,hi,hv,%hn,hs⟩
    iapply (sim_gen_expr_spec_proper π (unfold_forever _) rfl).mpr
    iapply sim_gen_spec_bind_bind
    iapply sim_src_TExist ι"read"
    iapply sim_gen_spec_bind_bind
    iapply sim_gen_TGet _ π _ (rb,wb)
    isplit
    · iexact hσ
    simp only [ts_ord_later,ite_true]
    iapply sim_gen_spec_bind_bind
    iapply sim_gen_spec_bind_bind
    iapply sim_src_TExist (((hr,l),n),vs)
    iapply sim_gen_spec_bind_bind
    iapply sim_src_TAssert _ π _ _ hn
    iapply sim_gen_spec_bind_bind
    ihave %hl := heapUR_lookup_big γ hr _ (.own 1) $$ hi hv
    iapply sim_src_TAssert _ π _ _ hl
    iapply sim_gen_spec_bind_bind
    iapply sim_src_TCallRet
    imod hs with ⟨%e,hs⟩
    imodintro
    iexists e
    imod hs with hs
    iintro %v %hr' %s %he
    cases s
    subst e
    iapply sim_gen_spec_bind_bind
    iapply sim_src_TAll
    iintro %zs
    iapply sim_gen_spec_bind_bind
    iapply sim_src_TAssume
    iintro %hz
    iapply sim_gen_spec_bind_bind
    iapply sim_src_TAssume
    iintro %hh
    dsimp only at hh hz
    subst hr'
    iapply sim_gen_TPut _ π _ (rb,wb) (zs ++ rb,wb) $$ hσ
    iintro hσ
    simp only [ts_ord_later]
    iapply sim_gen_spec_bind_bind
    iapply sim_gen_TGet _ π _ (zs ++ rb,wb)
    isplit
    · iexact hσ
    simp only [ts_ord_later]
    have hsf : wb <:+ zs ++ rb := by
      obtain ⟨xs,hx⟩ := hsuf
      exact ⟨zs ++ xs,by rw [List.append_assoc,hx]⟩
    iapply sim_src_TAssert _ π _ _ hsf
    have hd := array_dom_eq l (zs.map ValNum) vs (by rw [List.length_map,← hz,hn])
    imod heapUR_update_big γ (array l (zs.map ValNum)) hr _ hd $$ hi hv with ⟨hi,hv⟩
    iapply sim_gen_expr_None
    imod hs $$ %v %zs %(heap_update_big hr (array l (zs.map ValNum))) %rfl %hz hi hv with hs
    iapply ih $$ %(zs ++ rb,wb) hs hσ
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    icases hs with ⟨%hw,%l,%zs,%hsuf,hi,hv,hs⟩
    iapply (sim_gen_expr_spec_proper π (unfold_forever _) rfl).mpr
    iapply sim_gen_spec_bind_bind
    iapply sim_src_TExist ι"write"
    iapply sim_gen_spec_bind_bind
    iapply sim_gen_TGet _ π _ (rb,wb)
    isplit
    · iexact hσ
    simp only [ts_ord_later,ite_true,ite_eq_right (show ι"write" ≠ ι"read" by decide)]
    iapply sim_gen_spec_bind_bind
    iapply sim_gen_spec_bind_bind
    iapply sim_src_TExist zs
    iapply sim_gen_spec_bind_bind
    iapply sim_src_TExist (hw,l)
    iapply sim_gen_spec_bind_bind
    ihave %hl := heapUR_lookup_big γ hw _ (.own 1) $$ hi hv
    iapply sim_src_TAssert _ π _ _ hl
    iapply sim_gen_spec_bind_bind
    iapply sim_src_TCallRet
    imod hs with ⟨%e,hs⟩
    imodintro
    iexists e
    imod hs with hs
    iintro %v %hw' %s %he
    cases s
    subst e
    iapply sim_gen_spec_bind_bind
    iapply sim_src_TAssume
    iintro %hh
    dsimp only at hh
    subst hw'
    iapply sim_gen_TPut _ π _ (rb,wb) (rb,zs ++ wb) $$ hσ
    iintro hσ
    simp only [ts_ord_later]
    iapply sim_gen_spec_bind_bind
    iapply sim_gen_TGet _ π _ (rb,zs ++ wb)
    isplit
    · iexact hσ
    simp only [ts_ord_later]
    iapply sim_src_TAssert _ π _ _ hsuf
    iapply sim_gen_expr_None
    imod hs $$ %v %hw %rfl hi hv with hs
    iapply ih $$ %(rb,zs ++ wb) hs hσ

/-- The two control points used in the linked assembly proofs. -/
abbrev echo_syscall_write (γ : BiOwn (IProp GF) memUR)
    (π : DSHandler (GF := GF) true Src (spec_trans asm_event Unit))
    (n : Int) (zs : List Int) (K : IProp GF) : IProp GF :=
  iprop(∃ aw mw l₂, ⌜write_args aw⌝ ∗ ⌜aw[1]? = some l₂ ∧ aw[2]? = some n⌝ ∗
    memUR_inv γ mw ∗ ([∗map] a ↦ v ∈ (FiniteMap.map_seqZ l₂ (zs.map some) : Mem), a ↦[γ]ₘ v) ∗
    |~[(¡ EASyscallCall aw mw) @ π]~>
    ∃ ret mw', |~[(¿ EASyscallRet ret mw') @ π]~>
    memUR_inv γ mw' -∗ ([∗map] a ↦ v ∈ (FiniteMap.map_seqZ l₂ (zs.map some) : Mem), a ↦[γ]ₘ v) -∗
    |~[- @ π]~> K)

abbrev echo_syscall_body (γ : BiOwn (IProp GF) memUR)
    (π : DSHandler (GF := GF) true Src (spec_trans asm_event Unit)) :
    (Unit → IProp GF) → Unit → IProp GF :=
  ({{ loop _,
    iprop(∃ ar mr l₁, ∃ n : Int, ∃ vs : List Int,
      ⌜read_args ar⌝ ∗ ⌜ar[1]? = some l₁ ∧ ar[2]? = some n⌝ ∗ ⌜n = vs.length⌝ ∗
      memUR_inv γ mr ∗ ([∗map] a ↦ v ∈ (FiniteMap.map_seqZ l₁ (vs.map some) : Mem), a ↦[γ]ₘ v) ∗
      |~[(¡ EASyscallCall ar mr) @ π]~>
      ∃ ret mr', |~[(¿ EASyscallRet ret mr') @ π]~>
      ∀ zs : List Int, ⌜n = zs.length⌝ -∗ memUR_inv γ mr' -∗
      ([∗map] a ↦ v ∈ (FiniteMap.map_seqZ l₁ (zs.map some) : Mem), a ↦[γ]ₘ v) -∗
      |~[- @ π]~> echo_syscall_write γ π n zs (loop ())) }})

@[rocq_alias dimsum.examples.iris.echo.echo_progs.sim_echo_syscall_spec_prog]
theorem sim_echo_syscall_spec_prog (γ : BiOwn (IProp GF) memUR) (addrs : GSet Int) [SpecGS Unit]
    (π : DSHandler (GF := GF) true Src (mtrans (spec_mod_lang (GF := GF) asm_event Unit)))
    (Φ : spec asm_event Unit void → IProp GF) :
    ⊢ spec_state.{0,1} () -∗
      (∃ regs mem, |~[(¿ EAJump regs mem) @ π]~>
       ∀ ssz, ⌜regs !!! ι"PC" = echo_wrapped_addr⌝ -∗ ⌜regs !!! ι"R30" ∉ addrs⌝ -∗
       ⌜r2a_mem_stack_mem (regs !!! ι"SP") ssz ⊆ mem⌝ -∗
       |~[- @ π]~> bi_loop (echo_syscall_body γ π) ()) -∗
      SRC (echo_syscall_spec_prog addrs) @ π {{ Φ }} := by
  unfold echo_syscall_body echo_syscall_write
  iintro - ⟨%regs,%mem,hs⟩
  unfold echo_syscall_spec_prog TReceive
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
  iapply bi_loop_ind_fixed (fun _ : Unit => iprop(SRC _ @ π {{ Φ }})) _ $$ [] %() hs
  iintro !> %loop %u #ih ⟨%ar,%mr,%l₁,%n,%vs,%ha,%hr,%hn,hi,hv,hs⟩
  iapply (sim_gen_expr_spec_proper π (unfold_forever _) rfl).mpr
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist (ar,mr)
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssert _ π _ _ ha
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist (l₁,n)
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssert _ π _ _ hr
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with ⟨%r,%mr',hs⟩
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist (r,mr')
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with hs
  iapply sim_gen_spec_bind_ret
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAll
  iintro %zs
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssume
  iintro %hz
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssume
  iintro %hm
  dsimp only at hz hm
  subst mr'
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_expr_None
  have hd := map_seqZ_dom_eq l₁ (zs.map some) (vs.map some) (by
    rw [List.length_map,List.length_map]
    omega)
  imod memUR_update_big γ _ mr _ hd $$ hi hv with ⟨hi,hv⟩
  ihave %_hread := memUR_lookup_big γ _ _ (.own 1) $$ hi hv
  imod hs $$ %zs %hz hi hv with ⟨%aw,%mw,%l₂,%ha,%hw,hi,hv,hs⟩
  iapply sim_src_TExist (aw,mw)
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssert _ π _ _ ha
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist l₂
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssert _ π _ _ hw
  iapply sim_gen_spec_bind_bind
  ihave %hm := memUR_lookup_big γ _ _ (.own 1) $$ hi hv
  iapply sim_src_TAssert _ π _ _ hm
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with ⟨%w,%mw',hs⟩
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist (w,mw')
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with hs
  iapply sim_gen_spec_bind_ret
  iapply sim_src_TAssume
  iintro %hm'
  dsimp only at hm'
  subst mw'
  iapply sim_gen_expr_None
  imod hs $$ hi hv with hs
  iapply ih $$ %() hs

end SpecProofs

section PseudoProofs
open DimSum.ITree (itree Ret)
variable {GF : BundledGFunctors.{2,2,2}}
local bi (IProp GF)
local notation "Handler" I:arg ts:arg =>
  DSHandler (GF := GF) true ts (mtrans (pseudorec_mod_lang (GF := GF) I RecVal))
local notation "Tok" I:arg h:arg => pseudorec_token (GF := GF) I h
local notation "Inv" I:arg h:arg => pseudorec_inv (GF := GF) I h
local notation "Own" I:arg => pseudorec_own (GF := GF) I
local notation "HeapAt" I:arg h:arg =>
  ins_inv_t (n := pseudorec_heapN) (INV := pseudorec_inv (GF := GF) I) I h
local notation "HeapInv" I:arg => pseudorec_ins (GF := GF) I
local notation "GS" c:arg =>
  PseudoGS.pseudogs_ins_globalg (self := PseudoRecGS.pseudorec_pseudoGS (self := c))

-- The pin generalizes both nested Hotpot contexts (372, 926). Only the inner
-- one determines the handler, state interpretation and proof rules.
@[rocq_alias dimsum.examples.iris.echo.echo_progs.sim_echo_rw_pseudo]
theorem sim_echo_rw_pseudo [_ambient : DimsumGS GF] [DimsumGS GF] {S : Type}
    {heapI : InState HeapState S} [ConstantG GF heapUR] [rc : PseudoRecGS GF heapI]
    (π : Handler heapI Src) (Φ : itree (pseudoE RecEvent S) RecVal → IProp GF) (vs : List RecVal) (h : HeapState)
    (_hr : rc.pseudorec_fns !! ι"read" = none) (_hw : rc.pseudorec_fns !! ι"write" = none) :
    ⊢ Tok heapI h -∗
      (⌜vs = []⌝ -∗ |~[- @ π]~> bi_loop ({{ (loop : Unit → IProp GF) _,
        iprop(∃ l h, Inv heapI h ∗ (∃ v, l ↦[Own heapI] v) ∗
          (HeapAt heapI h -∗ (∃ v, l ↦[Own heapI] v) -∗
            WP (rec_call heapI false (read_into_heap l) ι"read" [ValNum 0,ValLoc l (),ValNum 1]) @ π
            {{ t, ∃ r v h', ⌜t = Ret r⌝ ∗ HeapAt heapI h' ∗ l ↦[Own heapI] v ∗
              (∀ z, ⌜v = ValNum z⌝ -∗ Inv heapI h' -∗ l ↦[Own heapI] v -∗
                |~[- @ π]~> ∃ l h, Inv heapI h ∗ l ↦[Own heapI] v ∗
                (HeapAt heapI h -∗ WP (rec_call heapI false Eq ι"write" [ValNum 0,ValLoc l (),ValNum 1]) @ π
                {{ t, ∃ r h', ⌜t = Ret r⌝ ∗ HeapAt heapI h' ∗
                  (Inv heapI h' -∗ l ↦[Own heapI] v -∗ |~[- @ π]~> loop ()) }})) }})) }}) ()) -∗
      SRC (echo_rw_pseudo heapI true vs) @ π {{ Φ }} := by
  unfold echo_rw_pseudo ins_inv_t
  simp only [ite_true]
  iintro ht hw
  iapply sim_gen_itree_bind
  iapply sim_src_assume _ π
  iintro %he
  iapply sim_gen_itree_norm
  imod hw $$ %he with hw
  iapply bi_loop_ind_fixed (fun _ : Unit => iprop(∀ h, Tok heapI h -∗ SRC _ @ π {{ Φ }})) _ $$ [] %() hw %h ht
  iintro !> %loop %u #ih ⟨%l,%hr,hi,⟨%v,hv⟩,hw⟩ %h₀ ht
  conv => rhs; arg -2; rw [ITree.unfold_forever]
  iapply sim_gen_itree_bind
  iapply sim_gen_itree_bind
  iapply sim_src_rec_scramble_heap π h₀ hr $$ ht
  iintro ht
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  iapply sim_src_demonic Loc π _ l
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  iapply sim_src_rec_valid π hr _ l v $$ ht hi hv
  iintro ht hi hv
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  ihave hw := hw $$ [ht hi] [hv]
  · iframe
  · iexists v
    iexact hv
  iapply sim_gen_expr_wand $$ hw
  iintro %t ⟨%r,%v',%hr',%he,⟨ht,hi⟩,hv,hw⟩
  subst t
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  iapply sim_gen_rec_load_strong π hr' l v' $$ ht hi hv
  iintro ht hi hv
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  iapply sim_src_assume _ π
  iintro %hz
  obtain ⟨z,rfl⟩ := hz
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  iapply sim_gen_expr_None
  imod hw $$ %z %rfl hi hv with ⟨%l',%hw',hi,hv,hw⟩
  iapply sim_src_rec_scramble_heap π hr' hw' $$ ht
  iintro ht
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  iapply sim_src_demonic Loc π _ l'
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  iapply sim_src_rec_valid π hw' _ l' (ValNum z) $$ ht hi hv
  iintro ht hi hv
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  iapply sim_gen_rec_load_strong π hw' l' (ValNum z) $$ ht hi hv
  iintro ht hi hv
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  iapply sim_src_assert (ValNum z = ValNum z) π _ rfl
  iapply sim_gen_itree_norm
  ihave hw := hw $$ [ht hi]
  · iframe
  iapply sim_gen_expr_wand $$ hw
  iintro %t ⟨%r,%h',%he,⟨ht,hi⟩,hw⟩
  subst t
  iapply sim_gen_itree_norm
  iapply sim_gen_Tau Src _ π
  simp only [ts_ord_later]
  imod hw $$ hi hv with hw
  iapply ih $$ %() hw %h' ht

@[rocq_alias dimsum.examples.iris.echo.echo_progs.sim_putc_buf_pseudo]
theorem sim_putc_buf_pseudo [_ambient : DimsumGS GF] [DimsumGS GF] {S : Type}
    {heapI : InState HeapState S} [ConstantG GF heapUR] [rc : PseudoRecGS GF heapI]
    {bufI : InState (List Int) S} {bufN : Namespace}
    [hb : InStateG GF (p := (GS rc).ins_global_pre) bufI bufN (fun _ => iprop(True))]
    (π : Handler heapI Tgt) (Φ : itree (pseudoE RecEvent S) RecVal → IProp GF) (z : Int) (buf : List Int) :
    ⊢ ins_token (ig := GS rc) (n := bufN) (INV := fun _ => iprop(True)) bufI buf -∗
      (∀ b : Bool, if b then
        iprop(HeapInv heapI ∗
          (∀ l, HeapInv heapI -∗ ([∗map] k ↦ v ∈ array l ((z :: buf).map ValNum), k ↦[Own heapI] v) -∗
            WP (rec_call heapI false (fun _ _ => True) ι"write" [ValNum 0,ValLoc l (),ValNum (z :: buf).length]) @ π
            {{ t, ∃ v, ⌜t = Ret v⌝ ∗ HeapInv heapI ∗
              ([∗map] k ↦ v ∈ array l ((z :: buf).map ValNum), k ↦[Own heapI] v) ∗
              (ins_token (ig := GS rc) (n := bufN) (INV := fun _ => iprop(True)) bufI [] -∗
                HeapInv heapI -∗ Φ (Ret (ValNum 0))) }}))
      else iprop(ins_token (ig := GS rc) (n := bufN) (INV := fun _ => iprop(True)) bufI (z :: buf) -∗
        Φ (Ret (ValNum 0)))) -∗
      TGT (putc_buf_pseudo heapI bufI [ValNum z]) @ π {{ Φ }} := by
  iintro ht hw
  unfold putc_buf_pseudo
  iapply sim_gen_itree_bind
  iapply sim_tgt_angelic Int π _ z
  imodintro
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  iapply sim_tgt_assume ([ValNum z] = [ValNum z]) π _ rfl
  imodintro
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  iapply sim_gen_getInS (hi := hb) bufI bufN _ Tgt π _ buf $$ ht
  iintro ht
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  iapply sim_gen_setInS (hi := hb) bufI bufN _ Tgt π _ buf (z :: buf) $$ ht
  iintro ht
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  iapply sim_tgt_demonic Bool π
  iintro %b !>
  iapply sim_gen_itree_norm
  cases b
  · ihave hw := hw $$ %false
    simp only [Bool.false_eq_true,ite_false]
    iapply sim_gen_expr_stop
    iapply hw $$ ht
  ihave hw := hw $$ %true
  simp only [ite_true]
  icases hw with ⟨hi,hw⟩
  iapply sim_gen_itree_bind
  iapply sim_gen_rec_alloc π (z :: buf).length $$ hi
  iintro %l %hl hi hb'
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  icases zero_block_array l (z :: buf).length hl $$ hb' with ⟨-,hv⟩
  have hd := array_dom_eq l (List.replicate (Int.toNat (z :: buf).length) (ValNum 0))
    ((z :: buf).map ValNum) (by rw [List.length_map,List.length_replicate,Int.toNat_natCast])
  iapply sim_gen_rec_store_big _ _ _ hd $$ hi hv
  iintro hi hv
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  ihave hw := hw $$ %l hi hv
  iapply sim_gen_expr_wand $$ hw
  iintro %t ⟨%v,%he,hi,-,hw⟩
  subst t
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  iapply sim_gen_setInS (hi := hb) bufI bufN _ Tgt π _ (z :: buf) [] $$ ht
  iintro ht
  iapply sim_gen_itree_norm
  iapply sim_gen_expr_stop
  iapply hw $$ ht hi

@[rocq_alias dimsum.examples.iris.echo.echo_progs.sim_putc_pseudo]
theorem sim_putc_pseudo [_ambient : DimsumGS GF] [DimsumGS GF] {S : Type}
    {heapI : InState HeapState S} [ConstantG GF heapUR] [rc : PseudoRecGS GF heapI]
    (π : Handler heapI Tgt) (Φ : itree (pseudoE RecEvent S) RecVal → IProp GF) (z : Int) :
    ⊢ HeapInv heapI -∗
      (∀ l, HeapInv heapI -∗ l ↦[Own heapI] (ValNum z) -∗
        WP (rec_call heapI false (fun _ _ => True) ι"write" [ValNum 0,ValLoc l (),ValNum 1]) @ π
        {{ t, ∃ v, ⌜t = Ret v⌝ ∗ HeapInv heapI ∗ l ↦[Own heapI] (ValNum z) ∗
          (HeapInv heapI -∗ Φ (Ret (ValNum 0))) }}) -∗
      TGT (putc_pseudo heapI [ValNum z]) @ π {{ Φ }} := by
  iintro hi hw
  unfold putc_pseudo
  iapply sim_gen_itree_bind
  iapply sim_tgt_angelic Int π _ z
  imodintro
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  iapply sim_tgt_assume ([ValNum z] = [ValNum z]) π _ rfl
  imodintro
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  iapply sim_gen_rec_alloc π 1 $$ hi
  iintro %l %hl hi hb
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  icases zero_block_array l 1 hl $$ hb with ⟨-,hv⟩
  rw [show List.replicate (Int.toNat 1) (ValNum 0) = [ValNum 0] from rfl,array_singleton]
  icases (bigSepM_insert (get?_empty l)).mp $$ hv with ⟨hv,-⟩
  iapply sim_gen_rec_store (ValNum z) l (ValNum 0) $$ hi hv
  iintro hi hv
  iapply sim_gen_itree_norm
  iapply sim_gen_itree_bind
  ihave hw := hw $$ %l hi hv
  iapply sim_gen_expr_wand $$ hw
  iintro %t ⟨%v,%he,hi,-,hw⟩
  subst t
  iapply sim_gen_itree_norm
  iapply sim_gen_expr_stop
  iapply hw $$ hi

end PseudoProofs

end EchoProgs

end DimSum.Examples
