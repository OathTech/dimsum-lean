/-
DimSum, dimsum_examples/asm.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
public import DimSum.Link
public import DimSum.Prepost
public import DimSum.IOMod

/-! Assembly microinstructions, operational rules, closure and linking. -/

@[expose] public section

namespace DimSum.Examples

open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap
universe s

/-! ## Instructions, states and events (5–60) -/

@[rocq_alias dimsum.examples.asm.syscall_arg_regs]
def syscall_arg_regs : List Ident :=
  [Ident.ofString "R0",Ident.ofString "R1",
    Ident.ofString "R2",Ident.ofString "R3",
    Ident.ofString "R4",Ident.ofString "R5",
    Ident.ofString "R6",Ident.ofString "R7",
    Ident.ofString "R8"]

@[rocq_alias dimsum.examples.asm.extract_syscall_args]
def extract_syscall_args (rs : GMap Ident Int) : List Int :=
  syscall_arg_regs.map fun r => rs !!! r

@[rocq_alias dimsum.examples.asm.asm_instr_elem]
inductive AsmInstrElem where
  | WriteReg (r : Ident) (f : GMap Ident Int → Int)
  | ReadMem (r₁ r₂ : Ident) (f : Int → Int)
  | WriteMem (r₁ r₂ : Ident) (f : Int → Int)
  | Syscall

attribute [rocq_alias dimsum.examples.asm.WriteReg] AsmInstrElem.WriteReg
attribute [rocq_alias dimsum.examples.asm.ReadMem] AsmInstrElem.ReadMem
attribute [rocq_alias dimsum.examples.asm.WriteMem] AsmInstrElem.WriteMem
attribute [rocq_alias dimsum.examples.asm.Syscall] AsmInstrElem.Syscall
export AsmInstrElem (WriteReg ReadMem WriteMem Syscall)

@[rocq_alias dimsum.examples.asm.asm_instr]
abbrev asm_instr := List AsmInstrElem

@[rocq_alias dimsum.examples.asm.asm_run_state]
inductive AsmRunState where
  | ARunning (i : asm_instr)
  | AWaiting
  | AWaitingSyscall (i : asm_instr)
  | AHalted

attribute [rocq_alias dimsum.examples.asm.ARunning] AsmRunState.ARunning
attribute [rocq_alias dimsum.examples.asm.AWaiting] AsmRunState.AWaiting
attribute [rocq_alias dimsum.examples.asm.AWaitingSyscall] AsmRunState.AWaitingSyscall
attribute [rocq_alias dimsum.examples.asm.AHalted] AsmRunState.AHalted
export AsmRunState (ARunning AWaiting AWaitingSyscall AHalted)

@[rocq_alias dimsum.examples.asm.asm_state]
structure AsmState : Type s where
  asm_cur_instr : AsmRunState
  asm_regs : GMap Ident Int
  asm_mem : GMap Int (Option Int)
  asm_instrs : GMap Int asm_instr

attribute [rocq_alias dimsum.examples.asm.AsmState] AsmState.mk
attribute [rocq_alias dimsum.examples.asm.asm_cur_instr] AsmState.asm_cur_instr
attribute [rocq_alias dimsum.examples.asm.asm_regs] AsmState.asm_regs
attribute [rocq_alias dimsum.examples.asm.asm_mem] AsmState.asm_mem
attribute [rocq_alias dimsum.examples.asm.asm_instrs] AsmState.asm_instrs
export AsmState (asm_cur_instr asm_regs asm_mem asm_instrs)

@[rocq_alias dimsum.examples.asm.asm_state_inhabited]
instance asm_state_inhabited : Inhabited AsmState.{s} := ⟨⟨AWaiting,∅,∅,∅⟩⟩

@[rocq_alias dimsum.examples.asm.asm_init]
def asm_init (ins : GMap Int asm_instr) : AsmState.{s} := ⟨AWaiting,∅,∅,ins⟩

@[rocq_alias dimsum.examples.asm.asm_ev]
inductive AsmEvent where
  | EAJump (regs : GMap Ident Int) (mem : GMap Int (Option Int))
  | EASyscallCall (args : List Int) (mem : GMap Int (Option Int))
  | EASyscallRet (ret : Int) (mem : GMap Int (Option Int))

attribute [rocq_alias dimsum.examples.asm.EAJump] AsmEvent.EAJump
attribute [rocq_alias dimsum.examples.asm.EASyscallCall] AsmEvent.EASyscallCall
attribute [rocq_alias dimsum.examples.asm.EASyscallRet] AsmEvent.EASyscallRet
export AsmEvent (EAJump EASyscallCall EASyscallRet)

@[rocq_alias dimsum.examples.asm.asm_ev_inhabited]
instance asm_ev_inhabited : Inhabited AsmEvent := ⟨EAJump default default⟩

@[rocq_alias dimsum.examples.asm.asm_event]
abbrev asm_event := io_event AsmEvent

/-! ## Steps (62–111) -/

@[rocq_alias dimsum.examples.asm.asm_step]
inductive asm_step : AsmState.{s} → Option asm_event → (AsmState.{s} → Prop) → Prop where
  | SWriteReg {regs instrs r f es mem} :
      asm_step ⟨ARunning (WriteReg r f :: es),regs,mem,instrs⟩ none
        (· = ⟨ARunning es,<[r := f regs]>regs,mem,instrs⟩)
  | SReadMem {regs instrs r₁ r₂ f es mem} :
      asm_step ⟨ARunning (ReadMem r₁ r₂ f :: es),regs,mem,instrs⟩ none (fun σ => ∃ v,
        mem !! f (regs !!! r₂) = some v ∧ σ = match v with
          | some v' => ⟨ARunning es,<[r₁ := v']>regs,mem,instrs⟩
          | none => ⟨AHalted,regs,mem,instrs⟩)
  | SWriteMem {regs instrs r₁ r₂ f es mem} :
      asm_step ⟨ARunning (WriteMem r₁ r₂ f :: es),regs,mem,instrs⟩ none (fun σ => ∃ mv,
        mem !! f (regs !!! r₂) = some mv ∧ σ = match mv with
          | some _ => ⟨ARunning es,regs,<[f (regs !!! r₂) := some (regs !!! r₁)]>mem,instrs⟩
          | none => ⟨AHalted,regs,mem,instrs⟩)
  | SSyscallCall {regs instrs es mem} :
      asm_step ⟨ARunning (Syscall :: es),regs,mem,instrs⟩
        (¡(EASyscallCall (extract_syscall_args regs) mem))
        (· = ⟨AWaitingSyscall es,regs,mem,instrs⟩)
  | SSyscallRet {regs instrs es mem mem' ret} :
      asm_step ⟨AWaitingSyscall es,regs,mem,instrs⟩ (¿(EASyscallRet ret mem'))
        (· = ⟨ARunning es,<[Ident.ofString "R0" := ret]>regs,mem',instrs⟩)
  | SJumpInternal {regs instrs pc es mem} :
      regs !!! Ident.ofString "PC" = pc → instrs !! pc = some es →
      asm_step ⟨ARunning [],regs,mem,instrs⟩ none (· = ⟨ARunning es,regs,mem,instrs⟩)
  | SJumpExternal {regs instrs pc mem} :
      regs !!! Ident.ofString "PC" = pc → instrs !! pc = none →
      asm_step ⟨ARunning [],regs,mem,instrs⟩ (¡(EAJump regs mem)) (· = ⟨AWaiting,regs,mem,instrs⟩)
  | SRecvJump {regs regs' instrs pc es mem mem'} :
      regs' !!! Ident.ofString "PC" = pc → instrs !! pc = some es →
      asm_step ⟨AWaiting,regs,mem,instrs⟩ (¿(EAJump regs' mem'))
        (· = ⟨ARunning [],regs',mem',instrs⟩)

attribute [rocq_alias dimsum.examples.asm.SWriteReg] asm_step.SWriteReg
attribute [rocq_alias dimsum.examples.asm.SReadMem] asm_step.SReadMem
attribute [rocq_alias dimsum.examples.asm.SWriteMem] asm_step.SWriteMem
attribute [rocq_alias dimsum.examples.asm.SSyscallCall] asm_step.SSyscallCall
attribute [rocq_alias dimsum.examples.asm.SSyscallRet] asm_step.SSyscallRet
attribute [rocq_alias dimsum.examples.asm.SJumpInternal] asm_step.SJumpInternal
attribute [rocq_alias dimsum.examples.asm.SJumpExternal] asm_step.SJumpExternal
attribute [rocq_alias dimsum.examples.asm.SRecvJump] asm_step.SRecvJump
export asm_step (SWriteReg SReadMem SWriteMem SSyscallCall SSyscallRet SJumpInternal SJumpExternal SRecvJump)

@[rocq_alias dimsum.examples.asm.asm_trans, instance_reducible]
def asm_trans : ModTrans.{s,0} asm_event := ⟨asm_step⟩

@[rocq_alias dimsum.examples.asm.asm_mod]
abbrev asm_mod (ins : GMap Int asm_instr) : Module.{s,0} asm_event := ⟨asm_trans,asm_init ins⟩

@[rocq_alias dimsum.examples.asm.asm_vis_no_all]
instance asm_vis_no_all : VisNoAng asm_trans.{s} where
  vis_no_all _ _ _ hs := by
    cases hs <;> exact ⟨_,fun _ => Iff.rfl⟩

/-! ## Implementation and specification step rules (113–293) -/

@[rocq_alias dimsum.examples.asm.asm_step_WriteReg_i]
instance asm_step_WriteReg_i (r : Ident) (f : GMap Ident Int → Int)
    (es : asm_instr) (rs : GMap Ident Int) (ins : GMap Int asm_instr) (mem : GMap Int (Option Int)) :
    TStepI asm_trans.{s} ⟨ARunning (WriteReg r f :: es),rs,mem,ins⟩
      (fun G => G true none (fun G' => G' ⟨ARunning es,<[r := f rs]>rs,mem,ins⟩)) where
  tstepi_proof _ hg := by
    apply steps_impl_step_end
    intro k Q hs
    cases hs
    refine ⟨true,_,hg,id,?_⟩
    exact fun _ h => ⟨_,rfl,h⟩

@[rocq_alias dimsum.examples.asm.asm_step_WriteReg_s]
instance asm_step_WriteReg_s (r : Ident) (f : GMap Ident Int → Int)
    (es : asm_instr) (rs : GMap Ident Int) (ins : GMap Int asm_instr) (mem : GMap Int (Option Int)) :
    TStepS asm_trans.{s} ⟨ARunning (WriteReg r f :: es),rs,mem,ins⟩
      (fun G => G none (fun G' => G' ⟨ARunning es,<[r := f rs]>rs,mem,ins⟩)) where
  tsteps_proof _ hg := by
    refine ⟨_,_,hg,?_⟩
    intro G' h
    apply steps_spec_step_end asm_trans _ _ _ _ SWriteReg
    rintro _ rfl
    exact h

@[rocq_alias dimsum.examples.asm.asm_step_ReadMem_i]
instance asm_step_ReadMem_i (r₁ r₂ : Ident) (f : Int → Int)
    (es : asm_instr) (rs : GMap Ident Int) (ins : GMap Int asm_instr) (mem : GMap Int (Option Int)) :
    TStepI asm_trans.{s} ⟨ARunning (ReadMem r₁ r₂ f :: es),rs,mem,ins⟩
      (fun G => G true none (fun G' => ∃ mv,
      mem !! f (rs !!! r₂) = some mv ∧ G' (match mv with
        | some v => ⟨ARunning es,<[r₁ := v]>rs,mem,ins⟩
        | none => ⟨AHalted,rs,mem,ins⟩))) where
  tstepi_proof _ hg := by
    apply steps_impl_step_end
    intro k Q hs
    cases hs
    refine ⟨true,_,hg,id,?_⟩
    rintro G' ⟨mv,hm,h⟩
    exact ⟨_,⟨mv,hm,rfl⟩,h⟩

@[rocq_alias dimsum.examples.asm.asm_step_ReadMem_s]
instance asm_step_ReadMem_s (r₁ r₂ : Ident) (f : Int → Int)
    (es : asm_instr) (rs : GMap Ident Int) (ins : GMap Int asm_instr) (mem : GMap Int (Option Int)) :
    TStepS asm_trans.{s} ⟨ARunning (ReadMem r₁ r₂ f :: es),rs,mem,ins⟩
      (fun G => G none (fun G' => ∀ mv,
      mem !! f (rs !!! r₂) = some mv → G' (match mv with
        | some v => ⟨ARunning es,<[r₁ := v]>rs,mem,ins⟩
        | none => ⟨AHalted,rs,mem,ins⟩))) where
  tsteps_proof _ hg := by
    refine ⟨_,_,hg,?_⟩
    intro G' h
    apply steps_spec_step_end asm_trans _ _ _ _ SReadMem
    rintro _ ⟨mv,hm,rfl⟩
    exact h mv hm

@[rocq_alias dimsum.examples.asm.asm_step_WriteMem_i]
instance asm_step_WriteMem_i (r₁ r₂ : Ident) (f : Int → Int)
    (es : asm_instr) (rs : GMap Ident Int) (ins : GMap Int asm_instr) (mem : GMap Int (Option Int)) :
    TStepI asm_trans.{s} ⟨ARunning (WriteMem r₁ r₂ f :: es),rs,mem,ins⟩
      (fun G => G true none (fun G' => ∃ mv,
      mem !! f (rs !!! r₂) = some mv ∧ G' (match mv with
        | some _ => ⟨ARunning es,rs,<[f (rs !!! r₂) := some (rs !!! r₁)]>mem,ins⟩
        | none => ⟨AHalted,rs,mem,ins⟩))) where
  tstepi_proof _ hg := by
    apply steps_impl_step_end
    intro k Q hs
    cases hs
    refine ⟨true,_,hg,id,?_⟩
    rintro G' ⟨mv,hm,h⟩
    exact ⟨_,⟨mv,hm,rfl⟩,h⟩

@[rocq_alias dimsum.examples.asm.asm_step_WriteMem_s]
instance asm_step_WriteMem_s (r₁ r₂ : Ident) (f : Int → Int)
    (es : asm_instr) (rs : GMap Ident Int) (ins : GMap Int asm_instr) (mem : GMap Int (Option Int)) :
    TStepS asm_trans.{s} ⟨ARunning (WriteMem r₁ r₂ f :: es),rs,mem,ins⟩
      (fun G => G none (fun G' => ∀ mv,
      mem !! f (rs !!! r₂) = some mv → G' (match mv with
        | some _ => ⟨ARunning es,rs,<[f (rs !!! r₂) := some (rs !!! r₁)]>mem,ins⟩
        | none => ⟨AHalted,rs,mem,ins⟩))) where
  tsteps_proof _ hg := by
    refine ⟨_,_,hg,?_⟩
    intro G' h
    apply steps_spec_step_end asm_trans _ _ _ _ SWriteMem
    rintro _ ⟨mv,hm,rfl⟩
    exact h mv hm

@[rocq_alias dimsum.examples.asm.asm_step_Syscall_call_i]
instance asm_step_Syscall_call_i
    (es : asm_instr) (rs : GMap Ident Int) (ins : GMap Int asm_instr) (mem : GMap Int (Option Int)) :
    TStepI asm_trans.{s} ⟨ARunning (Syscall :: es),rs,mem,ins⟩
      (fun G => G true (¡(EASyscallCall (extract_syscall_args rs) mem)) (fun G' => G' ⟨AWaitingSyscall es,rs,mem,ins⟩)) where
  tstepi_proof _ hg := by
    apply steps_impl_step_end
    intro k Q hs
    cases hs
    refine ⟨true,_,hg,id,?_⟩
    exact fun _ h => ⟨_,rfl,h⟩

@[rocq_alias dimsum.examples.asm.asm_step_Syscall_call_s]
instance asm_step_Syscall_call_s
    (es : asm_instr) (rs : GMap Ident Int) (ins : GMap Int asm_instr) (mem : GMap Int (Option Int)) :
    TStepS asm_trans.{s} ⟨ARunning (Syscall :: es),rs,mem,ins⟩
      (fun G => G (¡(EASyscallCall (extract_syscall_args rs) mem)) (fun G' => G' ⟨AWaitingSyscall es,rs,mem,ins⟩)) where
  tsteps_proof _ hg := by
    refine ⟨_,_,hg,?_⟩
    intro G' h
    apply steps_spec_step_end asm_trans _ _ _ _ SSyscallCall
    rintro _ rfl
    exact h

@[rocq_alias dimsum.examples.asm.asm_step_Syscall_ret_i]
instance asm_step_Syscall_ret_i
    (es : asm_instr) (rs : GMap Ident Int) (ins : GMap Int asm_instr) (mem : GMap Int (Option Int)) :
    TStepI asm_trans.{s} ⟨AWaitingSyscall es,rs,mem,ins⟩
      (fun G => ∀ ret mem', G true (¿(EASyscallRet ret mem')) (fun G' => G' ⟨ARunning es,<[Ident.ofString "R0" := ret]>rs,mem',ins⟩)) where
  tstepi_proof _ hg := by
    apply steps_impl_step_end
    intro k Q hs
    cases hs
    refine ⟨true,_,hg _ _,id,?_⟩
    exact fun _ h => ⟨_,rfl,h⟩

@[rocq_alias dimsum.examples.asm.asm_step_Syscall_ret_s]
instance asm_step_Syscall_ret_s
    (es : asm_instr) (rs : GMap Ident Int) (ins : GMap Int asm_instr) (mem : GMap Int (Option Int)) :
    TStepS asm_trans.{s} ⟨AWaitingSyscall es,rs,mem,ins⟩
      (fun G => ∃ ret mem', G (¿(EASyscallRet ret mem')) (fun G' => G' ⟨ARunning es,<[Ident.ofString "R0" := ret]>rs,mem',ins⟩)) where
  tsteps_proof _ hg := by
    obtain ⟨ret,mem',hg⟩ := hg
    refine ⟨_,_,hg,?_⟩
    intro G' h
    apply steps_spec_step_end asm_trans _ _ _ _ SSyscallRet
    rintro _ rfl
    exact h

@[rocq_alias dimsum.examples.asm.asm_step_Jump_i]
instance asm_step_Jump_i (rs : GMap Ident Int) (ins : GMap Int asm_instr) (mem : GMap Int (Option Int)) :
    TStepI asm_trans.{s} ⟨ARunning [],rs,mem,ins⟩ (fun G =>
      ∀ pc, rs !!! Ident.ofString "PC" = pc →
        match ins !! pc with
        | some i => G true none (fun G' => G' ⟨ARunning i,rs,mem,ins⟩)
        | none => G true (¡(EAJump rs mem)) (fun G' => G' ⟨AWaiting,rs,mem,ins⟩)) where
  tstepi_proof _ hg := by
    apply steps_impl_step_end
    intro k Q hs
    inv_all/= @m_step <;> specialize_hyps
    all_goals
      rename_i hi
      rw [hi] at hg
      exact ⟨true,_,hg,id,fun _ h => ⟨_,rfl,h⟩⟩

@[rocq_alias dimsum.examples.asm.asm_step_Jump_s]
instance asm_step_Jump_s (rs : GMap Ident Int) (ins : GMap Int asm_instr) (mem : GMap Int (Option Int)) :
    TStepS asm_trans.{s} ⟨ARunning [],rs,mem,ins⟩ (fun G =>
      ∃ pc, rs !!! Ident.ofString "PC" = pc ∧
        match ins !! pc with
        | some i => G none (fun G' => G' ⟨ARunning i,rs,mem,ins⟩)
        | none => G (¡(EAJump rs mem)) (fun G' => G' ⟨AWaiting,rs,mem,ins⟩)) where
  tsteps_proof _ hg := by
    obtain ⟨pc,he,hg⟩ := hg
    cases hi : ins !! pc with
    | some i =>
      rw [hi] at hg
      exact ⟨_,_,hg,fun G' h => steps_spec_step_end asm_trans _ G' _ _
        (SJumpInternal he hi) (by rintro _ rfl; exact h)⟩
    | none =>
      rw [hi] at hg
      exact ⟨_,_,hg,fun G' h => steps_spec_step_end asm_trans _ G' _ _
        (SJumpExternal he hi) (by rintro _ rfl; exact h)⟩

@[rocq_alias dimsum.examples.asm.asm_step_AWaiting_i]
instance asm_step_AWaiting_i (rs : GMap Ident Int) (ins : GMap Int asm_instr)
    (mem : GMap Int (Option Int)) :
    TStepI asm_trans.{s} ⟨AWaiting,rs,mem,ins⟩ (fun G =>
      ∀ pc i rs' mem', rs' !!! Ident.ofString "PC" = pc → ins !! pc = some i →
        G true (¿(EAJump rs' mem')) (fun G' => G' ⟨ARunning [],rs',mem',ins⟩)) where
  tstepi_proof _ hg := by
    apply steps_impl_step_end
    intro k Q hs
    cases hs with
    | SRecvJump he hi => exact ⟨true,_,hg _ _ _ _ he hi,id,fun _ h => ⟨_,rfl,h⟩⟩

@[rocq_alias dimsum.examples.asm.asm_step_AWaiting_s]
instance asm_step_AWaiting_s (rs : GMap Ident Int) (mem : GMap Int (Option Int))
    (ins : GMap Int asm_instr) :
    TStepS asm_trans.{s} ⟨AWaiting,rs,mem,ins⟩ (fun G =>
      ∃ pc i rs' mem', rs' !!! Ident.ofString "PC" = pc ∧ ins !! pc = some i ∧
        G (¿(EAJump rs' mem')) (fun G' => G' ⟨ARunning [],rs',mem',ins⟩)) where
  tsteps_proof _ hg := by
    obtain ⟨pc,i,rs',mem',he,hi,hg⟩ := hg
    exact ⟨_,_,hg,fun G' h => steps_spec_step_end asm_trans _ G' _ _
      (SRecvJump he hi) (by rintro _ rfl; exact h)⟩

@[rocq_alias dimsum.examples.asm.asm_step_AHalted_i]
instance asm_step_AHalted_i (rs : GMap Ident Int) (ins : GMap Int asm_instr) (mem : GMap Int (Option Int)) :
    TStepI asm_trans.{s} ⟨AHalted,rs,mem,ins⟩ (fun _ => True) where
  tstepi_proof _ _ := by
    apply steps_impl_step_end
    intro k Q hs
    cases hs

/-! ## Closing (295–326) -/

@[rocq_alias dimsum.examples.asm.asm_closed_event]
inductive AsmClosedEvent where
  | EACStart (rs : GMap Ident Int) (mem : GMap Int (Option Int))
  | EACSyscallCall (args : List Int) (mem : GMap Int (Option Int))
  | EACSyscallRet (ret : Int) (mem : GMap Int (Option Int))

attribute [rocq_alias dimsum.examples.asm.EACStart] AsmClosedEvent.EACStart
attribute [rocq_alias dimsum.examples.asm.EACSyscallCall] AsmClosedEvent.EACSyscallCall
attribute [rocq_alias dimsum.examples.asm.EACSyscallRet] AsmClosedEvent.EACSyscallRet
export AsmClosedEvent (EACStart EACSyscallCall EACSyscallRet)

@[rocq_alias dimsum.examples.asm.asm_closed_pre]
def asm_closed_pre (e : AsmClosedEvent) (started : Bool) : Prepost.{0} (AsmEvent × Bool) Unit :=
  if started then
    match e with
    | EACSyscallRet ret mem => pp_end (EASyscallRet ret mem,true)
    | _ => pp_prop False (pp_quant fun e' => pp_end e')
  else
    match e with
    | EACStart rs mem => pp_end (EAJump rs mem,true)
    | _ => pp_prop False (pp_quant fun e' => pp_end e')

@[rocq_alias dimsum.examples.asm.asm_closed_post]
def asm_closed_post (e : AsmEvent) (started : Bool) : Prepost.{0} (AsmClosedEvent × Bool) Unit :=
  match e with
  | EASyscallCall args mem => pp_end (EACSyscallCall args mem,started)
  | _ => pp_prop False (pp_quant fun e' => pp_end e')

@[rocq_alias dimsum.examples.asm.asm_closed_mod]
abbrev asm_closed_mod (m : Module asm_event) : Module (io_event AsmClosedEvent) :=
  prepost_mod asm_closed_pre asm_closed_post m false iprop(True)

/-! ## Syntactic and semantic linking (328–392) -/

@[rocq_alias dimsum.examples.asm.asm_syn_link]
def asm_syn_link (ins₁ ins₂ : GMap Int asm_instr) : GMap Int asm_instr :=
  PartialMap.union ins₁ ins₂

@[rocq_alias dimsum.examples.asm.asm_ctx_refines]
def asm_ctx_refines (insi inss : GMap Int asm_instr) : Prop :=
  ∀ c, trefines (asm_closed_mod (asm_mod.{s} (asm_syn_link insi c)))
    (asm_closed_mod (asm_mod.{s} (asm_syn_link inss c)))

@[rocq_alias dimsum.examples.asm.asm_link_filter]
def asm_link_filter (ins₁ ins₂ : GSet Int) : LinkRel AsmEvent (Option SeqProductSide) :=
  fun p a e p' a' e' ok => e' = e ∧ ok = true ∧
    match e with
    | EAJump rs _ =>
        a = none ∧ a' = none ∧
        p' = (if rs !!! Ident.ofString "PC" ∈ ins₁ then some SPLeft
              else if rs !!! Ident.ofString "PC" ∈ ins₂ then some SPRight else none) ∧
        p ≠ p'
    | EASyscallCall _ _ => a = none ∧ a' = p ∧ p' = none ∧ p ≠ none
    | EASyscallRet _ _ => a = p' ∧ a' = none ∧ p' ≠ none ∧ p = none

@[rocq_alias dimsum.examples.asm.asm_link_filterF]
def asm_link_filterF (ins₁ ins₂ : GSet Int) (p : SeqProductCase)
    (a : Option SeqProductSide) (e : AsmEvent) :
    Option ((SeqProductCase × Option SeqProductSide) × AsmEvent) :=
  match e with
  | EAJump rs _ => do
    let p' := if rs !!! Ident.ofString "PC" ∈ ins₁ then some SPLeft
              else if rs !!! Ident.ofString "PC" ∈ ins₂ then some SPRight else none
    guard (a = none)
    guard (p' ≠ p)
    return ((p',none),e)
  | EASyscallCall _ _ => do
    guard (a = none)
    guard (p ≠ none)
    return ((none,p),e)
  | EASyscallRet _ _ => do
    guard (a ≠ none)
    guard (p = none)
    return ((a,none),e)

@[rocq_alias dimsum.examples.asm.asm_linking_det]
instance asm_linking_det (ins₁ ins₂ : GSet Int) : LinkingFunctional (asm_link_filter ins₁ ins₂) where
  linkFunctionalF := asm_link_filterF ins₁ ins₂
  linkFunctionalRel p a e p' a' e' ok := by
    cases e <;> simp only [asm_link_filter,asm_link_filterF,guard]
    all_goals (repeat' split) <;> simp_all [failure] <;> grind

@[rocq_alias dimsum.examples.asm.asm_link_trans]
abbrev asm_link_trans (ins₁ ins₂ : GSet Int) (m₁ m₂ : ModTrans asm_event) : ModTrans asm_event :=
  link_trans (asm_link_filter ins₁ ins₂) m₁ m₂

@[rocq_alias dimsum.examples.asm.asm_link]
abbrev asm_link (ins₁ ins₂ : GSet Int) (m₁ m₂ : Module asm_event) : Module asm_event :=
  ⟨asm_link_trans ins₁ ins₂ m₁.m_trans m₂.m_trans,
    (((MLFRun none,none),m₁.m_init),m₂.m_init)⟩

@[rocq_alias dimsum.examples.asm.asm_link_trefines]
theorem asm_link_trefines (m₁ m₁' m₂ m₂' : Module.{s,0} asm_event) (ins₁ ins₂ : GSet Int)
    [VisNoAng m₁.m_trans] [VisNoAng m₂.m_trans] :
    trefines m₁ m₁' → trefines m₂ m₂' →
    trefines (asm_link ins₁ ins₂ m₁ m₂) (asm_link ins₁ ins₂ m₁' m₂') :=
  link_mod_trefines (asm_link_filter ins₁ ins₂) m₁ m₂ m₁' m₂' none

/-! ## Comparing syntactic and semantic linking (394–536) -/

@[rocq_alias dimsum.examples.asm.asm_link_inv]
def asm_link_inv (ins₁ ins₂ : GMap Int asm_instr) (σ₁ : AsmState.{s})
    (σ₂ : ((LinkCase.{s,0} AsmEvent × Option SeqProductSide) × AsmState.{s}) × AsmState.{s}) : Prop :=
  let ⟨i₁,rs₁,mem₁,ins₁'⟩ := σ₁
  let (((c,a),⟨il,rsl,meml,insl⟩),⟨ir,rsr,memr,insr⟩) := σ₂
  ins₁' = asm_syn_link ins₁ ins₂ ∧ insl = ins₁ ∧ insr = ins₂ ∧ a = none ∧
    match c with
    | MLFRun (some SPLeft) =>
      ∃ i, i₁ = ARunning i ∧ il = i₁ ∧ rsl = rs₁ ∧ meml = mem₁ ∧ ir = AWaiting
    | MLFRun (some SPRight) =>
      ∃ i, i₁ = ARunning i ∧ ir = i₁ ∧ rsr = rs₁ ∧ memr = mem₁ ∧ il = AWaiting
    | MLFRun none => i₁ = AWaiting ∧ ir = AWaiting ∧ il = AWaiting
    | _ => False

private theorem asm_syn_lookup (l r : GMap Int asm_instr) (pc : Int) :
    asm_syn_link l r !! pc = (l !! pc).orElse (fun _ => r !! pc) :=
  get?_union (m₁ := l) (m₂ := r) (k := pc)

private abbrev asmPair (l r : GMap Int asm_instr) : ModTrans.{s,0} asm_event :=
  asm_link_trans (FiniteMap.dom_set l) (FiniteMap.dom_set r) asm_trans.{s} asm_trans.{s}

private abbrev synLoop (l r : GMap Int asm_instr) (n : Ordinal.{s}) :=
  ∀ j x y, j ⊆ n → asm_link_inv l r x y → x ⪯{asm_trans,asmPair l r,j,true} y

private abbrev semLoop (l r : GMap Int asm_instr) (n : Ordinal.{s}) :=
  ∀ j x y, j ⊆ n → asm_link_inv l r y x → x ⪯{asmPair l r,asm_trans,j,true} y

private theorem synLeftJump (l r : GMap Int asm_instr) (n : Ordinal.{s})
    (loop : synLoop l r n) (rs rs₀ : GMap Ident Int) (mem mem₀ : GMap Int (Option Int)) :
    ⟨ARunning [],rs,mem,asm_syn_link l r⟩ ⪯{asm_trans,asmPair l r,n,false}
      (((MLFRun (some SPLeft),none),⟨ARunning [],rs,mem,l⟩),⟨AWaiting,rs₀,mem₀,r⟩) := by
  tstep_i
  intro pc hpc
  subst pc
  rw [asm_syn_lookup]
  cases hl : l !! (rs !!! Ident.ofString "PC") with
  | some i =>
    tstep_s
    refine ⟨_,rfl,?_⟩
    rw [hl]
    exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,i,rfl,rfl,rfl,rfl,rfl⟩
  | none =>
    cases hr : r !! (rs !!! Ident.ofString "PC") with
    | some i =>
      tstep_s
      refine ⟨_,rfl,?_⟩
      rw [hl]
      refine ⟨some SPRight,none,EAJump rs mem,true,?_,?_⟩
      · simp only [asm_link_filter,mem_dom_set,hl,hr]
        simp
      simp only [link_to_case,ite_true]
      tstep_s
      refine ⟨_,i,rs,mem,rfl,hr,rfl,?_⟩
      tstep_s
      refine ⟨_,rfl,?_⟩
      rw [hr]
      exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,i,rfl,rfl,rfl,rfl,rfl⟩
    | none =>
      tstep_s
      refine ⟨_,rfl,?_⟩
      rw [hl]
      refine ⟨none,none,EAJump rs mem,true,?_,rfl,?_⟩
      · simp only [asm_link_filter,mem_dom_set,hl,hr]
        simp
      exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem asm_disjoint_r {l r : GMap Int asm_instr} (hd : l ##ₘ r)
    {pc : Int} {i} (hl : l !! pc = some i) : r !! pc = none := by
  specialize hd pc
  cases hr : r !! pc with
  | none => rfl
  | some _ => simp [hl,hr] at hd

private theorem synRightJump (l r : GMap Int asm_instr) (hd : l ##ₘ r) (n : Ordinal.{s})
    (loop : synLoop l r n) (rs rs₀ : GMap Ident Int) (mem mem₀ : GMap Int (Option Int)) :
    ⟨ARunning [],rs,mem,asm_syn_link l r⟩ ⪯{asm_trans,asmPair l r,n,false}
      (((MLFRun (some SPRight),none),⟨AWaiting,rs₀,mem₀,l⟩),⟨ARunning [],rs,mem,r⟩) := by
  tstep_i
  intro pc hpc
  subst pc
  rw [asm_syn_lookup]
  cases hl : l !! (rs !!! Ident.ofString "PC") with
  | some i =>
    have hr := asm_disjoint_r hd hl
    tstep_s
    refine ⟨_,rfl,?_⟩
    rw [hr]
    refine ⟨some SPLeft,none,EAJump rs mem,true,?_,?_⟩
    · simp only [asm_link_filter,mem_dom_set,hl]
      simp
    simp only [link_to_case,ite_true]
    tstep_s
    refine ⟨_,i,rs,mem,rfl,hl,rfl,?_⟩
    tstep_s
    refine ⟨_,rfl,?_⟩
    rw [hl]
    exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,i,rfl,rfl,rfl,rfl,rfl⟩
  | none =>
    cases hr : r !! (rs !!! Ident.ofString "PC") with
    | some i =>
      tstep_s
      refine ⟨_,rfl,?_⟩
      rw [hr]
      exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,i,rfl,rfl,rfl,rfl,rfl⟩
    | none =>
      tstep_s
      refine ⟨_,rfl,?_⟩
      rw [hr]
      refine ⟨none,none,EAJump rs mem,true,?_,rfl,?_⟩
      · simp only [asm_link_filter,mem_dom_set,hl,hr]
        simp
      exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem synLeft (l r : GMap Int asm_instr) (n : Ordinal.{s})
    (loop : synLoop l r n) (i : asm_instr) (rs rs₀ : GMap Ident Int) (mem mem₀ : GMap Int (Option Int)) :
    ⟨ARunning i,rs,mem,asm_syn_link l r⟩ ⪯{asm_trans,asmPair l r,n,false}
      (((MLFRun (some SPLeft),none),⟨ARunning i,rs,mem,l⟩),⟨AWaiting,rs₀,mem₀,r⟩) := by
  cases i with
  | nil => exact synLeftJump l r n loop rs rs₀ mem mem₀
  | cons op es =>
    cases op with
    | WriteReg =>
      tstep_both
      tstep_s
      tend
      exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,es,rfl,rfl,rfl,rfl,rfl⟩
    | ReadMem | WriteMem =>
      tstep_both
      tstep_s
      intro mv hm
      tend
      refine ⟨mv,hm,?_⟩
      cases mv with
      | some _ => exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,es,rfl,rfl,rfl,rfl,rfl⟩
      | none => tstep_i
    | Syscall =>
      tstep_both
      tstep_s
      refine ⟨none,some SPLeft,EASyscallCall (extract_syscall_args rs) mem,true,
        ⟨rfl,rfl,rfl,rfl,rfl,by simp⟩,tnil,.cons .nil,?_⟩
      tend
      simp only [link_to_case,ite_true]
      tstep_both
      intro ret mem'
      tstep_s
      refine ⟨EASyscallRet ret mem',SPLeft,none,EASyscallRet ret mem',true,
        ⟨rfl,rfl,rfl,rfl,by simp,rfl⟩,tnil,.cons .nil,?_⟩
      simp only [link_to_case,ite_true]
      tstep_s
      refine ⟨ret,mem',rfl,?_⟩
      tend
      exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,es,rfl,rfl,rfl,rfl,rfl⟩

private theorem synRight (l r : GMap Int asm_instr) (hd : l ##ₘ r) (n : Ordinal.{s})
    (loop : synLoop l r n) (i : asm_instr) (rs rs₀ : GMap Ident Int) (mem mem₀ : GMap Int (Option Int)) :
    ⟨ARunning i,rs,mem,asm_syn_link l r⟩ ⪯{asm_trans,asmPair l r,n,false}
      (((MLFRun (some SPRight),none),⟨AWaiting,rs₀,mem₀,l⟩),⟨ARunning i,rs,mem,r⟩) := by
  cases i with
  | nil => exact synRightJump l r hd n loop rs rs₀ mem mem₀
  | cons op es =>
    cases op with
    | WriteReg =>
      tstep_both
      tstep_s
      tend
      exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,es,rfl,rfl,rfl,rfl,rfl⟩
    | ReadMem | WriteMem =>
      tstep_both
      tstep_s
      intro mv hm
      tend
      refine ⟨mv,hm,?_⟩
      cases mv with
      | some _ => exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,es,rfl,rfl,rfl,rfl,rfl⟩
      | none => tstep_i
    | Syscall =>
      tstep_both
      tstep_s
      refine ⟨none,some SPRight,EASyscallCall (extract_syscall_args rs) mem,true,
        ⟨rfl,rfl,rfl,rfl,rfl,by simp⟩,tnil,.cons .nil,?_⟩
      tend
      simp only [link_to_case,ite_true]
      tstep_both
      intro ret mem'
      tstep_s
      refine ⟨EASyscallRet ret mem',SPRight,none,EASyscallRet ret mem',true,
        ⟨rfl,rfl,rfl,rfl,by simp,rfl⟩,tnil,.cons .nil,?_⟩
      simp only [link_to_case,ite_true]
      tstep_s
      refine ⟨ret,mem',rfl,?_⟩
      tend
      exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,es,rfl,rfl,rfl,rfl,rfl⟩

private theorem synWait (l r : GMap Int asm_instr) (n : Ordinal.{s})
    (loop : synLoop l r n) (rs rsl rsr : GMap Ident Int) (mem meml memr : GMap Int (Option Int)) :
    ⟨AWaiting,rs,mem,asm_syn_link l r⟩ ⪯{asm_trans,asmPair l r,n,false}
      (((MLFRun none,none),⟨AWaiting,rsl,meml,l⟩),⟨AWaiting,rsr,memr,r⟩) := by
  tstep_i
  intro pc i rs' mem' hp hi
  subst pc
  rw [asm_syn_lookup] at hi
  tstep_s
  cases hl : l !! (rs' !!! Ident.ofString "PC") with
  | some j =>
    refine ⟨EAJump rs' mem',SPLeft,none,EAJump rs' mem',true,?_,rfl,?_⟩
    · simp only [asm_link_filter,mem_dom_set,hl]
      simp
    simp only [link_to_case,ite_true]
    tstep_s
    exact ⟨_,j,rs',mem',rfl,hl,rfl,loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,[],rfl,rfl,rfl,rfl,rfl⟩⟩
  | none =>
    rw [hl,Option.orElse] at hi
    refine ⟨EAJump rs' mem',SPRight,none,EAJump rs' mem',true,?_,rfl,?_⟩
    · simp only [asm_link_filter,mem_dom_set,hl,hi]
      simp
    simp only [link_to_case,ite_true]
    tstep_s
    exact ⟨_,i,rs',mem',rfl,hi,rfl,loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,[],rfl,rfl,rfl,rfl,rfl⟩⟩

@[rocq_alias dimsum.examples.asm.asm_syn_link_refines_link]
theorem asm_syn_link_refines_link (l r : GMap Int asm_instr) (hd : l ##ₘ r) :
    trefines (asm_mod.{s} (asm_syn_link l r))
      (asm_link (FiniteMap.dom_set l) (FiniteMap.dom_set r) (asm_mod.{s} l) (asm_mod.{s} r)) := by
  apply tsim_implies_trefines
  intro n
  refine tsim_remember (fun _ => asm_link_inv l r) _ _ _ _
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (fun _ _ _ _ _ => id) ?_
  rintro j _ loop ⟨i,rs,mem,ins⟩ ⟨⟨⟨c,a⟩,⟨il,rsl,meml,insl⟩⟩,⟨ir,rsr,memr,insr⟩⟩ h
  simp only [asm_link_inv] at h
  obtain ⟨rfl,rfl,rfl,rfl,h⟩ := h
  cases c with
  | MLFRecv | MLFUb => contradiction
  | MLFRun p =>
    rcases p with _ | (_ | _)
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact synWait _ _ j loop rs rsl rsr mem meml memr
    · obtain ⟨es,rfl,rfl,rfl,rfl,rfl⟩ := h
      exact synLeft _ _ j loop es _ _ _ _
    · obtain ⟨es,rfl,rfl,rfl,rfl,rfl⟩ := h
      exact synRight _ _ hd j loop es _ _ _ _

private theorem semLeftJump (l r : GMap Int asm_instr) (n : Ordinal.{s})
    (loop : semLoop l r n) (rs rs₀ : GMap Ident Int) (mem mem₀ : GMap Int (Option Int)) :
    (((MLFRun (some SPLeft),none),⟨ARunning [],rs,mem,l⟩),⟨AWaiting,rs₀,mem₀,r⟩) ⪯{asmPair l r,asm_trans,n,false}
      ⟨ARunning [],rs,mem,asm_syn_link l r⟩ := by
  tstep_i
  intro pc hp
  subst pc
  cases hl : l !! (rs !!! Ident.ofString "PC") with
  | some i =>
    tstep_s
    refine ⟨_,rfl,?_⟩
    rw [asm_syn_lookup,hl]
    exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,i,rfl,rfl,rfl,rfl,rfl⟩
  | none =>
    rintro p a e ok ⟨rfl,rfl,_,rfl,rfl,_⟩ _
    tstep_s
    refine ⟨_,rfl,?_⟩
    rw [asm_syn_lookup,hl]
    cases hr : r !! (rs !!! Ident.ofString "PC") with
    | some i =>
      simp only [mem_dom_set,hl,hr,Option.isSome_some,Option.isSome_none,
        Bool.false_eq_true,ite_false,ite_true,link_to_case]
      tstep_i
      intro pc es rs' mem' hpc hi he
      cases he
      subst pc
      rw [hr] at hi
      cases hi
      tstep_i
      intro pc hp
      subst pc
      rw [hr]
      exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,i,rfl,rfl,rfl,rfl,rfl⟩
    | none =>
      simp only [mem_dom_set,hl,hr,Option.isSome_none,Bool.false_eq_true,ite_false]
      exact ⟨rfl,loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

private theorem semRightJump (l r : GMap Int asm_instr) (hd : l ##ₘ r) (n : Ordinal.{s})
    (loop : semLoop l r n) (rs rs₀ : GMap Ident Int) (mem mem₀ : GMap Int (Option Int)) :
    (((MLFRun (some SPRight),none),⟨AWaiting,rs₀,mem₀,l⟩),⟨ARunning [],rs,mem,r⟩) ⪯{asmPair l r,asm_trans,n,false}
      ⟨ARunning [],rs,mem,asm_syn_link l r⟩ := by
  tstep_i
  intro pc hp
  subst pc
  cases hr : r !! (rs !!! Ident.ofString "PC") with
  | some i =>
    have hl := asm_disjoint_r (disjoint_comm hd) hr
    tstep_s
    refine ⟨_,rfl,?_⟩
    rw [asm_syn_lookup,hl,hr]
    exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,i,rfl,rfl,rfl,rfl,rfl⟩
  | none =>
    rintro p a e ok ⟨rfl,rfl,_,rfl,rfl,_⟩ _
    tstep_s
    refine ⟨_,rfl,?_⟩
    rw [asm_syn_lookup,hr]
    cases hl : l !! (rs !!! Ident.ofString "PC") with
    | some i =>
      simp only [mem_dom_set,hl,Option.isSome_some,ite_true,link_to_case]
      tstep_i
      intro pc es rs' mem' hpc hi he
      cases he
      subst pc
      rw [hl] at hi
      cases hi
      tstep_i
      intro pc hp
      subst pc
      rw [hl]
      exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,i,rfl,rfl,rfl,rfl,rfl⟩
    | none =>
      simp only [mem_dom_set,hl,hr,Option.isSome_none,Bool.false_eq_true,ite_false]
      exact ⟨rfl,loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

private theorem semLeft (l r : GMap Int asm_instr) (n : Ordinal.{s})
    (loop : semLoop l r n) (i : asm_instr) (rs rs₀ : GMap Ident Int) (mem mem₀ : GMap Int (Option Int)) :
    (((MLFRun (some SPLeft),none),⟨ARunning i,rs,mem,l⟩),⟨AWaiting,rs₀,mem₀,r⟩) ⪯{asmPair l r,asm_trans,n,false}
      ⟨ARunning i,rs,mem,asm_syn_link l r⟩ := by
  cases i with
  | nil => exact semLeftJump l r n loop rs rs₀ mem mem₀
  | cons op es =>
    cases op with
    | WriteReg =>
      tstep_both
      tstep_s
      tend
      exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,es,rfl,rfl,rfl,rfl,rfl⟩
    | ReadMem | WriteMem =>
      tstep_both
      tstep_s
      intro mv hm
      tend
      refine ⟨mv,hm,?_⟩
      cases mv with
      | some _ => exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,es,rfl,rfl,rfl,rfl,rfl⟩
      | none => tstep_i
    | Syscall =>
      tstep_both
      rintro p a e ok ⟨rfl,rfl,_,rfl,rfl,_⟩ _
      tstep_s
      refine ⟨tnil,.cons .nil,?_⟩
      tend
      simp only [link_to_case,ite_true]
      tstep_both
      intro e p a e' ok hr
      cases e with
      | EAJump => simp [asm_link_filter] at hr
      | EASyscallCall => simp [asm_link_filter] at hr
      | EASyscallRet ret mem' =>
        obtain ⟨rfl,rfl,h,rfl,_,_⟩ := hr
        cases h
        tstep_s
        refine ⟨ret,mem',tnil,.cons .nil,?_⟩
        tend
        simp only [link_to_case,ite_true]
        tstep_i
        intro ret' mem'' he
        cases he
        exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,es,rfl,rfl,rfl,rfl,rfl⟩

private theorem semRight (l r : GMap Int asm_instr) (hd : l ##ₘ r) (n : Ordinal.{s})
    (loop : semLoop l r n) (i : asm_instr) (rs rs₀ : GMap Ident Int) (mem mem₀ : GMap Int (Option Int)) :
    (((MLFRun (some SPRight),none),⟨AWaiting,rs₀,mem₀,l⟩),⟨ARunning i,rs,mem,r⟩) ⪯{asmPair l r,asm_trans,n,false}
      ⟨ARunning i,rs,mem,asm_syn_link l r⟩ := by
  cases i with
  | nil => exact semRightJump l r hd n loop rs rs₀ mem mem₀
  | cons op es =>
    cases op with
    | WriteReg =>
      tstep_both
      tstep_s
      tend
      exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,es,rfl,rfl,rfl,rfl,rfl⟩
    | ReadMem | WriteMem =>
      tstep_both
      tstep_s
      intro mv hm
      tend
      refine ⟨mv,hm,?_⟩
      cases mv with
      | some _ => exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,es,rfl,rfl,rfl,rfl,rfl⟩
      | none => tstep_i
    | Syscall =>
      tstep_both
      rintro p a e ok ⟨rfl,rfl,_,rfl,rfl,_⟩ _
      tstep_s
      refine ⟨tnil,.cons .nil,?_⟩
      tend
      simp only [link_to_case,ite_true]
      tstep_both
      intro e p a e' ok hr
      cases e with
      | EAJump => simp [asm_link_filter] at hr
      | EASyscallCall => simp [asm_link_filter] at hr
      | EASyscallRet ret mem' =>
        obtain ⟨rfl,rfl,h,rfl,_,_⟩ := hr
        cases h
        tstep_s
        refine ⟨ret,mem',tnil,.cons .nil,?_⟩
        tend
        simp only [link_to_case,ite_true]
        tstep_i
        intro ret' mem'' he
        cases he
        exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,es,rfl,rfl,rfl,rfl,rfl⟩

private theorem semWait (l r : GMap Int asm_instr) (n : Ordinal.{s})
    (loop : semLoop l r n) (rs rsl rsr : GMap Ident Int) (mem meml memr : GMap Int (Option Int)) :
    (((MLFRun none,none),⟨AWaiting,rsl,meml,l⟩),⟨AWaiting,rsr,memr,r⟩) ⪯{asmPair l r,asm_trans,n,false}
      ⟨AWaiting,rs,mem,asm_syn_link l r⟩ := by
  tstep_i
  intro e p a e' ok hr
  cases e with
  | EASyscallCall | EASyscallRet => simp [asm_link_filter] at hr
  | EAJump rs' mem' =>
    obtain ⟨rfl,rfl,_,rfl,hp,_⟩ := hr
    tstep_s
    simp only [mem_dom_set] at hp
    cases hl : l !! (rs' !!! Ident.ofString "PC") with
    | some i =>
      simp only [hl,Option.isSome_some,ite_true] at hp
      cases hp
      refine ⟨_,i,rs',mem',rfl,?_,rfl,?_⟩
      · rw [asm_syn_lookup,hl]
        rfl
      simp only [link_to_case,ite_true]
      tstep_i
      intro pc es rs'' mem'' hpc hi he
      cases he
      exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,[],rfl,rfl,rfl,rfl,rfl⟩
    | none =>
      cases h : r !! (rs' !!! Ident.ofString "PC") with
      | none => simp only [hl,h,Option.isSome_none,Bool.false_eq_true,ite_false,reduceCtorEq] at hp
      | some i =>
        simp only [hl,h,Option.isSome_none,Bool.false_eq_true,ite_false,Option.isSome_some,ite_true] at hp
        cases hp
        refine ⟨_,i,rs',mem',rfl,?_,rfl,?_⟩
        · rw [asm_syn_lookup,hl,h]
          rfl
        simp only [link_to_case,ite_true]
        tstep_i
        intro pc es rs'' mem'' hpc hi he
        cases he
        exact loop n _ _ (o_le.refl _) ⟨rfl,rfl,rfl,rfl,[],rfl,rfl,rfl,rfl,rfl⟩

@[rocq_alias dimsum.examples.asm.asm_link_refines_syn_link]
theorem asm_link_refines_syn_link (l r : GMap Int asm_instr) (hd : l ##ₘ r) :
    trefines (asm_link (FiniteMap.dom_set l) (FiniteMap.dom_set r) (asm_mod.{s} l) (asm_mod.{s} r))
      (asm_mod.{s} (asm_syn_link l r)) := by
  apply tsim_implies_trefines
  intro n
  refine tsim_remember (mi := asmPair l r) (ms := asm_trans) (fun _ x y => asm_link_inv l r y x) _ _ _ _
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (fun _ _ _ _ _ => id) ?_
  rintro j _ loop ⟨⟨⟨c,a⟩,⟨il,rsl,meml,insl⟩⟩,⟨ir,rsr,memr,insr⟩⟩ ⟨i,rs,mem,ins⟩ h
  simp only [asm_link_inv] at h
  obtain ⟨rfl,rfl,rfl,rfl,h⟩ := h
  cases c with
  | MLFRecv | MLFUb => contradiction
  | MLFRun p =>
    rcases p with _ | (_ | _)
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact semWait _ _ j loop rs rsl rsr mem meml memr
    · obtain ⟨es,rfl,rfl,rfl,rfl,rfl⟩ := h
      exact semLeft _ _ j loop es _ _ _ _
    · obtain ⟨es,rfl,rfl,rfl,rfl,rfl⟩ := h
      exact semRight _ _ hd j loop es _ _ _ _

@[rocq_alias dimsum.examples.asm.asm_trefines_implies_ctx_refines]
theorem asm_trefines_implies_ctx_refines (insi inss : GMap Int asm_instr)
    (hdom : (FiniteMap.dom_set insi : GSet Int) = FiniteMap.dom_set inss)
    (href : trefines (asm_mod.{s} insi) (asm_mod.{s} inss)) : asm_ctx_refines.{s} insi inss := by
  intro c
  have trim (m : GMap Int asm_instr) :
      asm_syn_link m c = asm_syn_link m (PartialMap.difference c m) :=
    map_difference_union_r m c
  rw [trim insi,trim inss]
  apply prepost_mod_trefines
  refine trefines.trans (asm_syn_link_refines_link _ _ (map_disjoint_difference_r' insi c)) ?_
  refine trefines.trans ?_ (asm_link_refines_syn_link _ _ (map_disjoint_difference_r' inss c))
  have he : PartialMap.difference c insi = PartialMap.difference c inss :=
    map_difference_eq_dom_L c insi inss hdom
  rw [hdom,he]
  exact asm_link_trefines _ _ _ _ _ _ href (trefines.refl _)

/-! ## Properties of the linker (538–595) -/

@[rocq_alias dimsum.examples.asm.asm_link_comm]
theorem asm_link_comm (l r : GSet Int) (m₁ m₂ : Module.{s,0} asm_event) (hd : l ## r) :
    trefines (asm_link l r m₁ m₂) (asm_link r l m₂ m₁) := by
  refine link_comm.{0,0,s,0} (fun _ a b => b = a.map sp_opp)
    (asm_link_filter l r) (asm_link_filter r l) m₁ m₂ none none rfl ?_
  rintro p a e p' a' e' ok b ⟨rfl,rfl,h⟩ rfl
  refine ⟨_,⟨rfl,rfl,?_⟩,rfl⟩
  cases e' with
  | EAJump rs mem =>
    obtain ⟨rfl,rfl,rfl,hp⟩ := h
    refine ⟨rfl,rfl,?_,?_⟩
    · by_cases hl : rs !!! Ident.ofString "PC" ∈ l
      · have hr := not_elem_of_disjoint _ _ _ hl hd
        rw [ite_eq_left hl,ite_eq_right hr,ite_eq_left hl]
        rfl
      · rw [ite_eq_right hl,ite_eq_right hl]
        split <;> rfl
    · intro he
      apply hp
      have rev (x : SeqProductCase) : (x.map sp_opp).map sp_opp = x := by
        rcases x with _ | (_ | _) <;> rfl
      exact (rev _).symm.trans ((congrArg (Option.map sp_opp) he).trans (rev _))
  | EASyscallCall =>
    obtain ⟨rfl,rfl,rfl,hp⟩ := h
    exact ⟨rfl,rfl,rfl,by simpa using hp⟩
  | EASyscallRet =>
    obtain ⟨rfl,rfl,hp,rfl⟩ := h
    exact ⟨rfl,rfl,by simpa using hp,rfl⟩

@[rocq_alias dimsum.examples.asm.PC_to_link_assoc_side]
def PC_to_link_assoc_side (l m r : GSet Int) (pc : Int) : Option LinkAssocSide :=
  if pc ∈ l then some LALeft else
  if pc ∈ m then some LAMiddle else
  if pc ∈ r then some LARight else none

section Assoc

private abbrev asmAssocInv (la : Option LinkAssocSide) (s1 s2 s3 s4 : SeqProductCase) :=
  ∃ c, (la ≠ none → c = none) ∧ s1 = la_side_to_sp_side LA_1_23 c ∧
    s2 = la_side_to_sp_side LA_23 c ∧ s3 = la_side_to_sp_side LA_12_3 c ∧
    s4 = la_side_to_sp_side LA_12 c

local notation "side" => la_side_to_sp_side

private theorem asmProjNone (t : LinkAssocLinker) : side t none = none := by cases t <;> rfl

private theorem asmFirstNone {la c : Option LinkAssocSide} (hi : la ≠ none → c = none)
    (h : side (la_side_to_fst_1_23 la) c = none) : c = none := by
  by_cases he : la = none
  · subst la
    rcases c with _ | (_ | _ | _) <;> first | rfl | contradiction
  exact hi he

private theorem asmFirstSame {la la' : Option LinkAssocSide}
    (h : side (la_side_to_fst_12_3 la) la = side (la_side_to_fst_12_3 la) la') :
    la = la' := by
  rcases la with _ | (_ | _ | _) <;> rcases la' with _ | (_ | _ | _) <;> first | rfl | contradiction

private theorem asmSel (t : LinkAssocLinker) (c : Option LinkAssocSide) :
    la_sel_state t (side LA_1_23 c) (side LA_23 c) (side LA_12_3 c) (side LA_12 c) =
      side t c := by cases t <;> rfl

private theorem asmSelRev (la c : Option LinkAssocSide) (t : LinkAssocLinker) :
    la_sel_state_rev la t (side (la_side_to_fst_1_23 la) c) (side (la_side_to_fst_12_3 la) c)
      (side (la_side_to_snd_1_23 la) c) (side (la_side_to_snd_12_3 la) c) = side t c := by
  rcases la with _ | (_ | _ | _) <;> cases t <;> rfl

variable (l m r : GSet Int)

private def asmAssocL : LinkAssocLinker → GSet Int
  | LA_1_23 | LA_12 => l
  | LA_23 => m
  | LA_12_3 => l ∪ m

private def asmAssocR : LinkAssocLinker → GSet Int
  | LA_1_23 => m ∪ r
  | LA_23 | LA_12_3 => r
  | LA_12 => m

private abbrev asmR (t : LinkAssocLinker) :=
  asm_link_filter (asmAssocL l m t) (asmAssocR m r t)

private def asmRoute (la c : Option LinkAssocSide) (e : AsmEvent)
    (la' c' : Option LinkAssocSide) : Prop :=
  match e with
  | EAJump rs _ => c = none ∧ c' = none ∧
      la' = PC_to_link_assoc_side l m r (rs !!! Ident.ofString "PC") ∧ la ≠ la'
  | EASyscallCall _ _ => c = none ∧ c' = la ∧ la' = none ∧ la ≠ none
  | EASyscallRet _ _ => c = la' ∧ c' = none ∧ la' ≠ none ∧ la = none

variable (hlm : l ## m) (hlr : l ## r) (hmr : m ## r)
include hlm hlr hmr in
private theorem asmAssocPC (t : LinkAssocLinker) (pc : Int) :
    side t (PC_to_link_assoc_side l m r pc) =
      if pc ∈ asmAssocL l m t then some SPLeft
      else if pc ∈ asmAssocR m r t then some SPRight else none := by
  by_cases hl : pc ∈ l
  · have hm := not_elem_of_disjoint _ _ _ hl hlm
    have hr := not_elem_of_disjoint _ _ _ hl hlr
    cases t <;> simp [PC_to_link_assoc_side,asmAssocL,asmAssocR,la_side_to_sp_side,hl,hm,hr]
  by_cases hm : pc ∈ m
  · have hr := not_elem_of_disjoint _ _ _ hm hmr
    cases t <;> simp [PC_to_link_assoc_side,asmAssocL,asmAssocR,la_side_to_sp_side,hl,hm,hr]
  cases t <;> by_cases hr : pc ∈ r <;>
    simp [PC_to_link_assoc_side,asmAssocL,asmAssocR,la_side_to_sp_side,hl,hm,hr]

include hlm hlr hmr in
private theorem asmAssocFrom (la c : Option LinkAssocSide) (e : AsmEvent) (p s : SeqProductCase)
    (hi : la ≠ none → c = none)
    (h : asmR l m r (la_side_to_fst_1_23 la) (side (la_side_to_fst_1_23 la) la)
      (side (la_side_to_fst_1_23 la) c) e p s e true) :
    ∃ la' c', asmRoute l m r la c e la' c' ∧
      side (la_side_to_fst_1_23 la) la' = p ∧ side (la_side_to_fst_1_23 la) c' = s := by
  obtain ⟨_,_,h⟩ := h
  cases e with
  | EAJump rs mem =>
    obtain ⟨hc,rfl,rfl,hp⟩ := h
    rw [← asmAssocPC l m r hlm hlr hmr] at hp
    exact ⟨_,none,⟨asmFirstNone hi hc,rfl,rfl,fun he => hp (congrArg _ he)⟩,
      asmAssocPC l m r hlm hlr hmr _ _,asmProjNone _⟩
  | EASyscallCall =>
    obtain ⟨hc,rfl,rfl,hp⟩ := h
    exact ⟨none,la,⟨asmFirstNone hi hc,rfl,rfl,fun he => hp (by subst la; rfl)⟩,asmProjNone _,rfl⟩
  | EASyscallRet =>
    obtain ⟨hc,rfl,hp,he⟩ := h
    have he' : la = none := by
      rcases la with _ | (_ | _ | _) <;> first | rfl | contradiction
    exact ⟨c,none,⟨rfl,rfl,fun h => hp (hc.symm.trans (h ▸ asmProjNone _)),he'⟩,hc,asmProjNone _⟩

variable {l m r} {la c la' c' : Option LinkAssocSide} {e : AsmEvent}

private theorem asmAssocNext (h : asmRoute l m r la c e la' c') :
    la ≠ la' ∧ (la' ≠ none → c' = none) := by
  cases e <;> simp only [asmRoute] at h <;> grind

include hlm hlr hmr in
private theorem asmAssocTo (t : LinkAssocLinker) (h : asmRoute l m r la c e la' c')
    (hp : side t la ≠ side t la') :
    asmR l m r t (side t la) (side t c) e (side t la') (side t c') e true := by
  refine ⟨rfl,rfl,?_⟩
  cases e with
  | EAJump =>
    obtain ⟨rfl,rfl,rfl,_⟩ := h
    exact ⟨asmProjNone _,asmProjNone _,asmAssocPC l m r hlm hlr hmr _ _,hp⟩
  | EASyscallCall =>
    obtain ⟨rfl,rfl,rfl,_⟩ := h
    rw [asmProjNone] at hp
    exact ⟨asmProjNone _,rfl,asmProjNone _,hp⟩
  | EASyscallRet =>
    obtain ⟨rfl,rfl,_,rfl⟩ := h
    rw [asmProjNone] at hp
    exact ⟨rfl,asmProjNone _,Ne.symm hp,asmProjNone _⟩

include hlm hlr hmr in
private theorem asmAssocWrap (t : LinkAssocLinker) (h : asmRoute l m r la c e la' c') :
    la_wrap_R (asmR l m r t) (side t la') (side t la) (side t c) e
      (side t la') (side t c') e true := by
  unfold la_wrap_R
  split
  · rename_i he
    replace he := of_decide_eq_true he
    refine ⟨he,?_,rfl,rfl⟩
    cases e <;> simp only [asmRoute] at h <;> grind
  · rename_i he
    exact asmAssocTo hlm hlr hmr t h fun he' => he (decide_eq_true he')

private theorem asmAssocUnique {L R : GSet Int} {src dst a p b : SeqProductCase}
    {e e' : AsmEvent} {ok : Bool}
    (h : la_wrap_R (asm_link_filter L R) dst src a e' p b e ok)
    {b₀} (h₀ : la_wrap_R (asm_link_filter L R) dst src a e dst b₀ e true) :
    e' = e ∧ dst = p ∧ ok = true ∧ b = b₀ := by
  unfold la_wrap_R at h h₀
  split at h
  · rename_i he
    rw [ite_eq_left he] at h₀
    exact ⟨h.2.2.1.symm,h₀.1.symm.trans h.1,h.2.2.2,h.2.1.trans h₀.2.1.symm⟩
  rename_i he
  rw [ite_eq_right he] at h₀
  have he' := h.1
  subst e'
  rw [linkFunctionalRel (asm_link_filter L R)] at h h₀
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj (h.2.symm.trans h₀.2))).1
  exact ⟨rfl,rfl,h.1,rfl⟩

@[rocq_alias dimsum.examples.asm.asm_link_assoc1]
theorem asm_link_assoc1 (l m r mr lm : GSet Int) (m₁ m₂ m₃ : Module.{s,0} asm_event)
    [VisNoAng m₁.m_trans] [VisNoAng m₂.m_trans] [VisNoAng m₃.m_trans]
    (hlm : l ## m) (hlr : l ## r) (hmr : m ## r) (h₁ : lm = l ∪ m) (h₂ : mr = m ∪ r) :
    trefines (asm_link l mr m₁ (asm_link m r m₂ m₃))
      (asm_link lm r (asm_link l m m₁ m₂) m₃) := by
  subst lm mr
  refine link_assoc1.{0,0,s} (asmR l m r) asmAssocInv m₁ m₂ m₃ none none none none
    (fun _ _ _ _ _ _ _ _ h => h.1.symm) ⟨none,fun _ => rfl,rfl,rfl,rfl,rfl⟩ ?_
  rintro la p _ _ _ _ a e e' ok
  dsimp only
  rintro ⟨c,hi,rfl,rfl,rfl,rfl⟩ h
  rw [asmSel] at h
  have he := h.1
  have hok := h.2.1
  subst e' ok
  obtain ⟨la',c',hv,rfl,rfl⟩ := asmAssocFrom l m r hlm hlr hmr la c e p a hi h
  obtain ⟨hne,hc'⟩ := asmAssocNext hv
  refine ⟨la',side (la_side_to_fst_12_3 la) c',rfl,rfl,?_,?_⟩
  · rw [asmSel]
    exact asmAssocTo hlm hlr hmr _ hv (fun he => hne (asmFirstSame he))
  intro q b e' ok hr
  rw [asmSel] at hr
  obtain ⟨rfl,rfl,rfl,rfl⟩ := asmAssocUnique hr (asmAssocWrap hlm hlr hmr _ hv)
  refine ⟨side (la_side_to_snd_12_3 la) c',rfl,rfl,?_,c',hc',?_⟩
  · rw [asmSel]
    exact asmAssocWrap hlm hlr hmr _ hv
  simp only [asmSelRev,and_self]

end Assoc

/-! ## I/O discipline (597–617) -/

@[rocq_alias dimsum.examples.asm.asm_mod_respectfulIO]
instance asm_mod_respectfulIO (ins : GMap Int asm_instr) : RespectfulIO (asm_mod.{s} ins) where
  respectfulIO := by
    apply tsim_implies_trefines
    intro n
    refine io_proof_recv.{s,0} asm_trans (asm_init ins) (fun σ =>
      match σ.asm_cur_instr with
      | AWaiting | AWaitingSyscall _ => True
      | _ => False) n trivial ?_ ?_
    · intro σ k P hr hs
      cases hs <;> first | contradiction | exact ⟨_,rfl,by rintro _ rfl; exact id⟩
    intro σ k P hr hs
    cases hs with
    | SSyscallRet | SRecvJump => exact False.elim (hr trivial)
    | SJumpExternal | SSyscallCall => exact .inr ⟨_,rfl,by rintro _ rfl; trivial⟩
    | SWriteReg | SJumpInternal => exact .inl ⟨rfl,by rintro _ rfl; exact id⟩
    | SReadMem | SWriteMem =>
      refine .inl ⟨rfl,?_⟩
      rintro _ ⟨v,_,rfl⟩
      cases v <;> exact id

/-! ## Deeply embedded assembly (619–760) -/

@[rocq_alias dimsum.examples.asm.asm_operand]
inductive AsmOperand where
  | RegisterOp (r : Ident)
  | ImmediateOp (z : Int)

attribute [rocq_alias dimsum.examples.asm.RegisterOp] AsmOperand.RegisterOp
attribute [rocq_alias dimsum.examples.asm.ImmediateOp] AsmOperand.ImmediateOp
export AsmOperand (RegisterOp ImmediateOp)

instance : Coe Int AsmOperand := ⟨ImmediateOp⟩
instance : Coe Ident AsmOperand := ⟨RegisterOp⟩

@[rocq_alias dimsum.examples.asm.op_lookup]
def op_lookup (rs : GMap Ident Int) : AsmOperand → Int
  | RegisterOp r => rs !!! r
  | ImmediateOp z => z

@[rocq_alias dimsum.examples.asm.deep_asm_instr]
inductive DeepAsmInstr where
  | Amov (rd : Ident) (o : AsmOperand)
  | Aadd (rd r₁ : Ident) (o : AsmOperand)
  | Amul (rd r₁ : Ident) (o : AsmOperand)
  | Aseq (rd r₁ : Ident) (o : AsmOperand)
  | Asle (rd r₁ : Ident) (o : AsmOperand)
  | Aslt (rd r₁ : Ident) (o : AsmOperand)
  | Aload (r r₁ : Ident) (o₂ : Int)
  | Astore (r r₁ : Ident) (o₂ : Int)
  | Abranch (abs : Bool) (o : AsmOperand)
  | Abranch_eq (abs : Bool) (od : AsmOperand) (r₁ : Ident) (o : AsmOperand)
  | Abranch_link (abs : Bool) (o : AsmOperand)
  | Aret
  | Asyscall

attribute [rocq_alias dimsum.examples.asm.Amov] DeepAsmInstr.Amov
attribute [rocq_alias dimsum.examples.asm.Aadd] DeepAsmInstr.Aadd
attribute [rocq_alias dimsum.examples.asm.Amul] DeepAsmInstr.Amul
attribute [rocq_alias dimsum.examples.asm.Aseq] DeepAsmInstr.Aseq
attribute [rocq_alias dimsum.examples.asm.Asle] DeepAsmInstr.Asle
attribute [rocq_alias dimsum.examples.asm.Aslt] DeepAsmInstr.Aslt
attribute [rocq_alias dimsum.examples.asm.Aload] DeepAsmInstr.Aload
attribute [rocq_alias dimsum.examples.asm.Astore] DeepAsmInstr.Astore
attribute [rocq_alias dimsum.examples.asm.Abranch] DeepAsmInstr.Abranch
attribute [rocq_alias dimsum.examples.asm.Abranch_eq] DeepAsmInstr.Abranch_eq
attribute [rocq_alias dimsum.examples.asm.Abranch_link] DeepAsmInstr.Abranch_link
attribute [rocq_alias dimsum.examples.asm.Aret] DeepAsmInstr.Aret
attribute [rocq_alias dimsum.examples.asm.Asyscall] DeepAsmInstr.Asyscall
export DeepAsmInstr (Amov Aadd Amul Aseq Asle Aslt Aload Astore Abranch Abranch_eq Abranch_link Aret Asyscall)

local notation "PC" => Ident.ofString "PC"
local notation "LR" => Ident.ofString "R30"
local notation "nextPC" => WriteReg PC (fun rs => rs !!! PC + 1)

@[rocq_alias dimsum.examples.asm.deep_to_asm_instr]
def deep_to_asm_instr : DeepAsmInstr → asm_instr
  | Amov rd o => [WriteReg rd (fun rs => op_lookup rs o), nextPC]
  | Aadd rd r₁ o => [WriteReg rd (fun rs => rs !!! r₁ + op_lookup rs o), nextPC]
  | Amul rd r₁ o => [WriteReg rd (fun rs => rs !!! r₁ * op_lookup rs o), nextPC]
  | Aseq rd r₁ o => [WriteReg rd (fun rs => bool_to_Z (decide (rs !!! r₁ = op_lookup rs o))), nextPC]
  | Asle rd r₁ o => [WriteReg rd (fun rs => bool_to_Z (decide (rs !!! r₁ ≤ op_lookup rs o))), nextPC]
  | Aslt rd r₁ o => [WriteReg rd (fun rs => bool_to_Z (decide (rs !!! r₁ < op_lookup rs o))), nextPC]
  | Aload r r₁ o₂ => [ReadMem r r₁ (fun v => v + o₂), nextPC]
  | Astore r r₁ o₂ => [WriteMem r r₁ (fun v => v + o₂), nextPC]
  | Abranch abs o => [WriteReg PC (fun rs => if abs then op_lookup rs o else rs !!! PC + op_lookup rs o)]
  | Abranch_eq abs od r₁ o => [WriteReg PC (fun rs =>
      if rs !!! r₁ = op_lookup rs o then
        if abs then op_lookup rs od else rs !!! PC + op_lookup rs od
      else rs !!! PC + 1)]
  | Abranch_link abs o => [WriteReg LR (fun rs => rs !!! PC + 1),
      WriteReg PC (fun rs => if abs then op_lookup rs o else rs !!! PC + op_lookup rs o)]
  | Aret => [WriteReg PC (fun rs => rs !!! LR)]
  | Asyscall => [Syscall, nextPC]

@[rocq_alias dimsum.examples.asm.deep_to_asm_instrs]
def deep_to_asm_instrs (s : Int) (di : List DeepAsmInstr) : GMap Int asm_instr :=
  FiniteMap.map_seqZ s (di.map deep_to_asm_instr)

@[rocq_alias dimsum.examples.asm.deep_to_asm_instrs_nil]
theorem deep_to_asm_instrs_nil (pc : Int) : deep_to_asm_instrs pc [] = ∅ :=
  map_seqZ_nil pc

@[rocq_alias dimsum.examples.asm.deep_to_asm_instrs_cons]
theorem deep_to_asm_instrs_cons (pc : Int) (di : DeepAsmInstr) (dins : List DeepAsmInstr) :
    deep_to_asm_instrs pc (di :: dins) =
      <[pc := deep_to_asm_instr di]> deep_to_asm_instrs (pc + 1) dins :=
  map_seqZ_cons pc _ _

@[rocq_alias dimsum.examples.asm.deep_to_asm_instrs_app]
theorem deep_to_asm_instrs_app (pc : Int) (dins₁ dins₂ : List DeepAsmInstr) :
    deep_to_asm_instrs pc (dins₁ ++ dins₂) =
      PartialMap.union (deep_to_asm_instrs pc dins₁) (deep_to_asm_instrs (pc + dins₁.length) dins₂) := by
  induction dins₁ generalizing pc with
  | nil =>
    rw [List.nil_append,deep_to_asm_instrs_nil,List.length_nil,show ((0 : Nat) : Int) = 0 by rfl,Int.add_zero]
    exact union_empty_left.symm
  | cons x xs ih =>
    rw [List.cons_append,deep_to_asm_instrs_cons,deep_to_asm_instrs_cons,ih]
    rw [show pc + (List.length (x :: xs) : Int) = pc + 1 + xs.length by
      simp only [List.length_cons]
      omega]
    exact union_insert_left

@[rocq_alias dimsum.examples.asm.deep_to_asm_instrs_is_Some]
theorem deep_to_asm_instrs_is_Some (a : Int) (dins : List DeepAsmInstr) (pc : Int) :
    (deep_to_asm_instrs a dins !! pc).isSome ↔ a ≤ pc ∧ pc < a + dins.length := by
  rw [deep_to_asm_instrs,lookup_map_seqZ_is_Some,List.length_map]

@[rocq_alias dimsum.examples.asm.deep_to_asm_instrs_Some]
theorem deep_to_asm_instrs_Some (a : Int) (dins : List DeepAsmInstr) (pc : Int) (i : asm_instr)
    (hi : deep_to_asm_instrs a dins !! pc = some i) : a ≤ pc ∧ pc < a + dins.length :=
  (deep_to_asm_instrs_is_Some a dins pc).mp (Option.isSome_of_eq_some hi)

@[rocq_alias dimsum.examples.asm.deep_to_asm_instrs_subseteq_range]
theorem deep_to_asm_instrs_subseteq_range (a₁ : Int) (di₁ : List DeepAsmInstr)
    (a₂ : Int) (di₂ : List DeepAsmInstr)
    (h : deep_to_asm_instrs a₁ di₁ ⊆ deep_to_asm_instrs a₂ di₂) :
    (a₂ ≤ a₁ ∧ a₁ + di₁.length ≤ a₂ + di₂.length) ∨ di₁.length = 0 := by
  by_cases h₀ : di₁.length = 0
  · exact .inr h₀
  have both (i : Int) (hi : a₁ ≤ i ∧ i < a₁ + di₁.length) : a₂ ≤ i ∧ i < a₂ + di₂.length := by
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ((deep_to_asm_instrs_is_Some _ _ _).mpr hi)
    exact deep_to_asm_instrs_Some _ _ _ x (h _ _ hx)
  have hl := both a₁ (by omega)
  have hr := both (a₁ + di₁.length - 1) (by omega)
  omega

@[rocq_alias dimsum.examples.asm.deep_to_asm_instrs_cons_inv]
theorem deep_to_asm_instrs_cons_inv (pc : Int) (di : DeepAsmInstr)
    (dins : List DeepAsmInstr) (ins : GMap Int asm_instr)
    (h : deep_to_asm_instrs pc (di :: dins) ⊆ ins) :
    ins !! pc = some (deep_to_asm_instr di) ∧ deep_to_asm_instrs (pc + 1) dins ⊆ ins := by
  rw [deep_to_asm_instrs_cons] at h
  refine ⟨h _ _ (get?_insert_eq rfl),PartialMap.subset_trans (subset_insert ?_) h⟩
  rw [deep_to_asm_instrs,lookup_map_seqZ_None]
  omega

@[rocq_alias dimsum.examples.asm.deep_to_asm_instrs_lookup_nat]
theorem deep_to_asm_instrs_lookup_nat (n : Nat) (a pc : Int) (dins : List DeepAsmInstr)
    (h : pc = a + n) :
    deep_to_asm_instrs a dins !! pc = dins[n]?.map deep_to_asm_instr := by
  subst pc
  rw [deep_to_asm_instrs,lookup_map_seqZ,ite_eq_left (by omega : a ≤ a + n),
    show (a + n - a).toNat = n by omega,List.getElem?_map]

meta section
open DimSum.StepInput Lean Meta Elab Tactic

/-- Only the current instruction selects the step. Leave the register
function and the remainder of the instruction list intact. -/
def exposeAsmStep (s : Expr) : MetaM Expr := do
  let st ← constructorHead s
  if !st.isAppOf ``AsmState.mk then return s
  changeArg st 0 fun run => do
    let c ← constructorHead run
    if !c.isAppOf ``ARunning then return c
    changeArg c 0 fun is => do
      let xs ← constructorHead is
      if !xs.isAppOf ``List.cons then return xs
      changeArg xs 1 constructorHead

elab_rules : tactic
  | `(tactic| prepare_step $side:ident) =>
    prepare side.getId.eraseMacroScopes ``asm_trans exposeAsmStep

end
end DimSum.Examples
