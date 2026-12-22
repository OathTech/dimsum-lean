/-
DimSum, dimsum_examples/iris/echo/echo_progs.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Examples.Iris.Pseudo
public import DimSum.Examples.Iris.Asm
public import DimSum.Examples.Iris.Rec
public import DimSum.Examples.Iris.RecToAsm
public import DimSum.Examples.RecToAsm2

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
local notation "Handler" => DSHandler GF true ts (mtrans RecLang)

@[rocq_alias dimsum.examples.iris.echo.echo_progs.echo_hoare]
def echo_hoare (π : Handler) : IProp GF :=
  {{[es _, ⌜es = []⌝ ∗
    bi_loop (fun (loop : Unit → IProp GF) _ =>
      {{[es ret, ⌜es = []⌝ ∗ ret ()]}} ι"getc" @ π
      {{[_ v, {{[es ret, ⌜es = [Val v]⌝ ∗ ret ()]}} ι"putc" @ π {{[_ _, loop ()]}}]}}) ()]}}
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
local notation "Target" => DSHandler GF true Tgt (mtrans RecLang)

private theorem echo_bind_let (π : Target) (s : Ident) (a e : RecExpr) (Φ : RecExpr → IProp GF) :
    ⊢ TGT a @ π {{ x, TGT (LetE s x e) @ π {{ Φ }} }} -∗ TGT (LetE s a e) @ π {{ Φ }} :=
  sim_gen_expr_bind (Λ := RecLang) [LetECtx s e] a π Φ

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
    iapply echo_bind_let π
    iapply h
    isplit
    · ipureintro; rfl
    iintro %v h
    iapply sim_gen_rec_LetE π
    imodintro
    simp only [subst,subst_mapArgs,List.map_cons,List.map_nil,ite_true,ite_eq_left (show ι"c" ≠ ι"_" by decide)]
    iapply echo_bind_let π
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
private theorem echo_cell (l : Loc) (v : RecVal) :
    ([∗map] k ↦ w ∈ array l [v], k ↦ w) ⊣⊢ l ↦ v := by
  rw [array_singleton]
  exact bigSepM_singleton

omit [DimsumGS GF] in
private theorem echo_open_cell (l : Loc) (hl : l.2 = 0) :
    l.1 ↦∗ zero_block 1 ⊢ l.1 ⤚ FiniteMap.dom_set (zero_block 1) ∗ l ↦ ValNum 0 := by
  iintro hb
  icases zero_block_array l 1 hl $$ hb with ⟨hd,hl⟩
  rw [show List.replicate (Int.toNat 1) (ValNum 0) = [ValNum 0] from rfl]
  iframe hd
  iapply (echo_cell l (ValNum 0)).mp
  iexact hl

omit [DimsumGS GF] in
private theorem echo_close_cell (l : Loc) (v : RecVal) (hl : l.2 = 0) :
    ⊢ l.1 ⤚ FiniteMap.dom_set (zero_block 1) -∗ l ↦ v -∗ l.1 ↦? FiniteMap.dom_set (zero_block 1) := by
  iintro hd hv
  iapply heapUR_ptsto_uninit_block rec_heap_own l 1 hl $$ hd
  rw [show seqZ 0 1 = [0] from rfl,bigSepL_singleton.to_eq,offset_loc_0]
  iexists v
  iexact hv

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
  icases echo_open_cell l hl $$ hb with ⟨hd,hv⟩
  simp only [List.map_cons,List.map_nil,subst_l,subst,subst_mapArgs,ite_true,
    ite_eq_left (show ι"l" ≠ ι"c" by decide)]
  iapply echo_bind_let π
  iapply hr
  iexists l,[ValNum 0]
  isplit
  · ipureintro; rfl
  isplitl [hv]
  · iapply (echo_cell _ _).mpr $$ hv
  isplit
  · ipureintro; rfl
  iintro %v ⟨%zs,hv,%hs,hw⟩
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp (show zs.length = 1 by omega)
  simp only [List.map_cons,List.map_nil]
  ihave hv := (echo_cell _ _).mp $$ hv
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
    iapply echo_close_cell l _ hl $$ hd hv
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
  icases echo_open_cell l hl $$ hb with ⟨hd,hv⟩
  simp only [List.map_cons,List.map_nil,subst_l,subst,subst_mapArgs,ite_true,
    ite_eq_left (show ι"l" ≠ ι"_" by decide),ite_eq_left (show ι"c" ≠ ι"_" by decide),
    ite_eq_right (show ι"c" ≠ ι"l" by decide)]
  iapply echo_bind_let π
  iapply sim_gen_rec_Store π _ l () (ValNum 0) (ValNum z) $$ hv
  iintro hv !>
  iapply sim_gen_rec_LetE π
  imodintro
  simp only [subst,subst_mapArgs,List.map_nil,List.map_cons]
  iapply echo_bind_let π
  iapply hw
  iexists l
  isplit
  · ipureintro; rfl
  isplitl [hv]
  · iapply (echo_cell _ _).mpr $$ hv
  iintro %v ⟨%vs,hv,%he,hΦ⟩
  obtain ⟨v',rfl⟩ := List.length_eq_one_iff.mp he.symm
  ihave hv := (echo_cell _ _).mp $$ hv
  iapply sim_gen_rec_LetE π
  imodintro
  simp only [ite_self,subst]
  iapply sim_gen_expr_stop
  iexists ValNum 0
  isplit
  · ipureintro; rfl
  isplitl [hd hv]
  · iapply bigSepL2_singleton.mpr
    iapply echo_close_cell l _ hl $$ hd hv
  iintro -
  iapply hΦ
  itrivial

end RecProofs

section AsmProofs
variable [AsmGS GF]
local notation "AsmLang" => asm_mod_lang (GF := GF)
local notation "Target" => DSHandler GF true Tgt (mtrans AsmLang)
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
  · learn_reg_list! [PC]
  iframe hpc
  iintro !> %rs1 %hp1 hpc
  rw [hp1.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 1 getc_body_addr _ (Amov ROne (RegisterOp SP)) getc_body_instrs (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply sim_gen_asm_WriteReg
  isplit
  · learn_reg_list! [SP]
  iframe hr1
  iintro !> %rs7 %hp7 hr1
  rw [hp7.1]
  iapply sim_gen_asm_WriteReg
  isplit
  · learn_reg_list! [PC]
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
  · learn_reg_list! [PC]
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
  · learn_reg_list! [PC]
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
  · learn_reg_list! [PC,RZero,ROne,RTwo,REight,SP]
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
  · learn_reg_list! [PC]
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
  · learn_reg_list! [PC]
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
  · learn_reg_list! [PC]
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
  · learn_reg_list! [PC]
  iframe hpc
  iintro !> %rs2 %hp2 hpc
  rw [hp2.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 2 putc_body_addr _ (Amov ROne (RegisterOp SP)) putc_body_instrs (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply sim_gen_asm_WriteReg
  isplit
  · learn_reg_list! [SP]
  iframe hr1
  iintro !> %rs7 %hp7 hr1
  rw [hp7.1]
  iapply sim_gen_asm_WriteReg
  isplit
  · learn_reg_list! [PC]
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
  · learn_reg_list! [PC]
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
  · learn_reg_list! [PC]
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
  · learn_reg_list! [PC,RZero,ROne,RTwo,REight,SP]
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
  · learn_reg_list! [PC]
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
  · learn_reg_list! [PC]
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
  · learn_reg_list! [PC,RZero,ROne,RTwo,REight,LR]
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
  · learn_reg_list! [PC]
  iframe hpc
  iintro !> %rs2 %hp2 hpc
  rw [hp2.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 2 read_addr _ (Aret) [Amov REight NR_READ,Asyscall,Aret] (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr]
  iapply sim_gen_asm_WriteReg
  isplit
  · learn_reg_list! [LR]
  iframe hpc
  iintro !> %rs3 %hp3 hpc
  rw [hp3.1]
  iapply he
  iexists addr,(vs.length : Int),NR_READ
  iframe

end AsmProofs

end Machine

end EchoProgs

end DimSum.Examples
