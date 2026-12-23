/-
DimSum, dimsum_examples/compiler/codegen.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
import DimSum.Examples.Asm
public import DimSum.Examples.RecToAsm2
public import DimSum.Examples.Compiler.Monad
public import DimSum.Examples.Compiler.LinearRec
public import DimSum.Stdpp.Dedup

/-! Generating Asm for Linear Rec and verifying the emitted instructions. -/

@[expose] public section

namespace DimSum.Examples

open scoped CompilerRun

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS
local stepindex Nat
attribute [local instance] default_rec_label_params
local prefix:max "ι" => Ident.ofString
universe u

namespace cr2a_codegen

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.error]
inductive Error
  | UnknownFunction (f : Ident)
  | UnboundVariable (v : Ident)
  | AllocationTooLarge (n : Nat)
  | AssertionFailed (s : Ident)
  | TooManyArgs

attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.UnknownFunction] Error.UnknownFunction
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.UnboundVariable] Error.UnboundVariable
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.AllocationTooLarge] Error.AllocationTooLarge
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.AssertionFailed] Error.AssertionFailed
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.TooManyArgs] Error.TooManyArgs
export Error (UnknownFunction UnboundVariable AllocationTooLarge AssertionFailed TooManyArgs)

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.variable_registers]
def variable_registers : List Ident :=
  [ι"R19", ι"R20", ι"R21", ι"R22", ι"R23", ι"R24", ι"R25", ι"R26", ι"R27", ι"R28", ι"R29"]

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.place]
inductive Place
  | PReg (r : Ident)
  | PStack (slot : Nat)

attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.PReg] Place.PReg
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.PStack] Place.PStack
export Place (PReg PStack)

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.statics_offset]
def statics_offset {A : Type _} (statics : List (A × Int)) (i : Nat) : Int :=
  sum_listZ_with Prod.snd (statics.take i)

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.statics_offset_app_forget]
theorem statics_offset_app_forget {A : Type _} (s₁ s₂ : List (A × Int)) (i : Nat)
    (h : i ≤ s₁.length) : statics_offset (s₁ ++ s₂) i = statics_offset s₁ i := by
  rw [statics_offset,List.take_append_of_le_length h]; rfl

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.statics_offset_app_length]
theorem statics_offset_app_length {A : Type _} (s₁ s₂ : List (A × Int)) :
    statics_offset (s₁ ++ s₂) (s₁.length + s₂.length) =
      statics_offset s₁ s₁.length + statics_offset s₂ s₂.length := by
  rw [← List.length_append,statics_offset,statics_offset,statics_offset,
    List.take_length,List.take_length,List.take_length,sum_listZ_with_app]

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.statics_offset_ge_0]
theorem statics_offset_ge_0 {A : Type _} (statics : List (A × Int)) (i : Nat)
    (h : ∀ z ∈ statics.map Prod.snd, 0 ≤ z) : 0 ≤ statics_offset statics i := by
  unfold statics_offset
  induction statics generalizing i with
  | nil => simp [sum_listZ_with]
  | cons p ps ih =>
    cases i with
    | zero => exact Int.le_refl _
    | succ i =>
      exact Int.add_nonneg (h p.2 (by simp)) (ih i fun z hz => h z (List.mem_cons_of_mem _ hz))

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.statics_offset_ext]
theorem statics_offset_ext {A : Type _} (i : Nat) (s₁ s₂ : List (A × Int))
    (h : s₁.map Prod.snd = s₂.map Prod.snd) : statics_offset s₁ i = statics_offset s₂ i := by
  unfold statics_offset
  induction s₁ generalizing s₂ i with
  | nil => cases s₂ <;> simp_all
  | cons p ps ih =>
    cases s₂ with
    | nil => cases h
    | cons q qs =>
      obtain ⟨he,h⟩ := List.cons.inj h
      cases i with
      | zero => rfl
      | succ i => simp only [List.take_succ_cons, sum_listZ_with, he, ih i qs h]

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.state]
structure CGState where
  State ::
  s_f2i : GMap Ident Int
  s_statics_base : Int
  s_stacksize : Nat
  s_places : GMap Ident Place
  s_saved_registers : List (Ident × Nat)
  s_sp_above : Bool

attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.State] CGState.State
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.s_f2i] CGState.s_f2i
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.s_statics_base] CGState.s_statics_base
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.s_stacksize] CGState.s_stacksize
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.s_places] CGState.s_places
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.s_saved_registers] CGState.s_saved_registers
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.s_sp_above] CGState.s_sp_above
export CGState (State s_f2i s_statics_base s_stacksize s_places s_saved_registers s_sp_above)

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.s_stack_places]
def s_stack_places (s : GMap Ident Place) : List Nat :=
  (Stdpp.map_to_list s).filterMap fun (_, p) => match p with
    | PStack slot => some slot
    | PReg _ => none

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.s_stack_places_insert]
theorem s_stack_places_insert (s : GMap Ident Place) (a : Ident) (p : Place) (h : s !! a = none) :
    (s_stack_places (<[a := p]>s)).Perm
      ((match p with | PStack slot => [slot] | PReg _ => []) ++ s_stack_places s) := by
  unfold s_stack_places
  refine (List.Perm.filterMap _ (Stdpp.map_to_list_insert h)).trans ?_
  cases p <;> exact .refl _

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.initial_state]
def initial_state (f2i : GMap Ident Int) (statics_base : Int) : CGState :=
  State f2i statics_base 0 ∅ [] true

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.M]
abbrev M := compiler_monad CGState (list_compiler_monoid DeepAsmInstr) Error

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.alloc_stack]
def alloc_stack (sz : Nat) : M Nat := do
  let s ← cget
  cassert (AssertionFailed ι"alloc_stack: s_sp_above is not true") (s.s_sp_above = true)
  cassert (AllocationTooLarge sz) ((sz : Int) ≤ GUARD_PAGE_SIZE)
  cappend [Aload ι"R17" ι"SP" (- ((s.s_stacksize : Int) + sz))]
  let _ ← cput {s with s_stacksize := s.s_stacksize + sz}
  pure s.s_stacksize

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.move_sp]
def move_sp (above : Bool) : M Unit := do
  let s ← cget
  cassert (AssertionFailed ι"move_sp: already at the right place") (s.s_sp_above ≠ above)
  cappend [Aadd ι"SP" ι"SP" (ImmediateOp (if s.s_sp_above then -(s.s_stacksize : Int) else s.s_stacksize))]
  let _ ← cput {s with s_sp_above := above}
  pure ()

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.stack_offset]
def stack_offset (slot : Nat) : M Int := do
  let s ← cget
  pure ((if s.s_sp_above then 0 else (s.s_stacksize : Int)) - slot - 1)

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.read_stack]
def read_stack (r : Ident) (slot : Nat) : M Unit := do
  let o ← stack_offset slot
  cappend [Aload r ι"SP" o]
  pure ()

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.write_stack]
def write_stack (r : Ident) (slot : Nat) : M Unit := do
  let o ← stack_offset slot
  cappend [Astore r ι"SP" o]
  pure ()

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.clear_mem]
def clear_mem (r : Ident) (sz : Int) : M Unit := do
  cappend [Amov ι"R1" (ImmediateOp 0)]
  let _ ← cmap (seqZ 0 sz) 0 (fun _ o => cappend [Astore ι"R1" r o])
  pure ()

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.read_var]
def read_var (r v : Ident) : M Unit := do
  let s ← cget
  let p ← cassert_opt (UnboundVariable v) (s.s_places !! v)
  match p with
  | PReg r' => cappend [Amov r r']
  | PStack slot => read_stack r slot

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.write_var]
def write_var (r v : Ident) : M Unit := do
  let s ← cget
  let p ← cassert_opt (UnboundVariable v) (s.s_places !! v)
  match p with
  | PReg r' => cappend [Amov r' r]
  | PStack slot => write_stack r slot

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.save_r30]
def save_r30 : M Unit := do
  let slot ← alloc_stack 1
  write_stack ι"R30" slot
  let s ← cget
  let _ ← cput {s with s_saved_registers := (ι"R30",slot) :: s.s_saved_registers}
  pure ()

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.allocate_places]
def allocate_places : List Ident → List Ident → M Unit
  | [], _ => pure ()
  | n::ns, [] => do
    let slot ← alloc_stack 1
    let s ← cget
    let _ ← cput {s with s_places := <[n := PStack slot]>s.s_places}
    allocate_places ns []
  | n::ns, r::regs => do
    let slot ← alloc_stack 1
    write_stack r slot
    let s ← cget
    let _ ← cput {s with s_places := <[n := PReg r]>s.s_places,
                         s_saved_registers := (r,slot) :: s.s_saved_registers}
    allocate_places ns regs

-- Keep reduction of long allocation runs within Lean's default recursion depth.
@[cbv_eval] theorem alloc_saved (ns regs : List Ident) (n r : Ident)
    (ft : GMap Ident Int) (a : Int) (k : Nat) (ps : GMap Ident Place) (saved : List (Ident × Nat)) :
    allocate_places (n::ns) (r::regs) (State ft a k ps saved true) =
      let res := allocate_places ns regs
        (State ft a (k+1) (<[n := PReg r]>ps) ((r,k)::saved) true)
      CResult (A := list_compiler_monoid DeepAsmInstr) res.c_state
        (Aload ι"R17" ι"SP" (-((k : Int) + 1)) ::
          Astore r ι"SP" (0 - (k : Int) - 1) :: res.c_prog)
        res.c_result := by
  rw [allocate_places]
  rfl

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.initialize_args]
def initialize_args (args : List Ident) : M Unit := do
  let _ ← cmap args 0 fun n a => do
    let r ← cassert_opt TooManyArgs args_registers[n]?
    write_var r a
  pure ()

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.initialize_locals]
def initialize_locals (vars : List (Ident × Int)) : M Unit := do
  let _ ← cmap vars 0 fun _ a => do
    let s ← cget
    cassert (AssertionFailed ι"Not above") (s.s_sp_above = true)
    let o ← alloc_stack a.2.toNat
    cappend [Aadd ι"R0" ι"SP" (ImmediateOp (-(o + a.2)))]
    clear_mem ι"R0" a.2
    write_var ι"R0" a.1
  pure ()

-- Earlier statics take priority even when several have the same name.
@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.initialize_statics]
def initialize_statics (base : Int) : List (Ident × Int) → M Unit
  | sv::statics => do
    initialize_statics (base + sv.2) statics
    cappend [Amov ι"R0" base]
    write_var ι"R0" sv.1
  | [] => pure ()

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.restore_callee_save_registers]
def restore_callee_save_registers : M Unit := do
  let s ← cget
  let _ ← cmap s.s_saved_registers 0 fun _ p => read_stack p.1 p.2
  pure ()

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.translate_val]
def translate_val : StaticVal → M Int
  | StaticValNum z => pure z
  | StaticValBool b => pure (bool_to_Z b)
  | StaticValFn f => do
    let s ← cget
    let a ← cassert_opt (UnknownFunction f) (s.s_f2i !! f)
    pure a

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.read_var_val]
def read_var_val (r : Ident) : VarVal → M Unit
  | VVal v => do
    let vv ← translate_val v
    cappend [Amov r (ImmediateOp vv)]
  | VVar v => read_var r v

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.translate_args]
def translate_args (n : Nat) (vs : List VarVal) : M Unit := do
  let _ ← cmap vs n fun n a => do
    let r ← cassert_opt TooManyArgs args_registers[n]?
    read_var_val r a
  pure ()

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.translate_lexpr_op]
def translate_lexpr_op : LExprOp → M Unit
  | LVarVal v => read_var_val ι"R0" v
  | LBinOp v₁ op v₂ => do
    read_var_val ι"R1" v₁
    read_var_val ι"R2" v₂
    match op with
    | AddOp | OffsetOp => cappend [Aadd ι"R0" ι"R1" ι"R2"]
    | EqOp => cappend [Aseq ι"R0" ι"R1" ι"R2"]
    | LeOp => cappend [Asle ι"R0" ι"R1" ι"R2"]
    | LtOp => cappend [Aslt ι"R0" ι"R1" ι"R2"]
  | LLoad v₁ => do
    read_var_val ι"R1" v₁
    cappend [Aload ι"R0" ι"R1" 0]
  | LStore v₁ v₂ => do
    read_var_val ι"R1" v₁
    read_var_val ι"R0" v₂
    cappend [Astore ι"R0" ι"R1" 0]
  | LCall v vs => do
    read_var_val ι"R9" v
    translate_args 0 vs
    cappend [Abranch_link true ι"R9"]

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.translate_lexpr]
def translate_lexpr : LExpr → M Unit
  | LLetE v e₁ e => do
    translate_lexpr_op e₁
    write_var ι"R0" v
    translate_lexpr e
  | LIf e₁ e₂ e₃ => do
    translate_lexpr_op e₁
    let s ← cget
    let p₂ ← cscope (translate_lexpr e₂)
    let _ ← cput s
    let p₃ ← cscope (translate_lexpr e₃)
    let _ ← cput s
    cappend [Abranch_eq false (ImmediateOp (2 + (p₂.2.length : Int))) ι"R0" (ImmediateOp 0)]
    cappend p₂.2
    cappend [Abranch false (ImmediateOp (1 + (p₃.2.length : Int)))]
    cappend p₃.2
  | LEnd e => translate_lexpr_op e

-- Compute the operation and assignment before descending into the remaining lets.
@[cbv_eval] theorem translate_let (v : Ident) (op : LExprOp) (e : LExpr) (s : CGState) :
    translate_lexpr (LLetE v op e) s =
      let step : M Unit := do
        translate_lexpr_op op
        write_var ι"R0" v
      let p := step s
      match p.c_result with
      | CError err => CResult p.c_state p.c_prog (CError err)
      | CSuccess _ =>
        let res := translate_lexpr e p.c_state
        CResult res.c_state ((list_compiler_monoid DeepAsmInstr).cm_comp p.c_prog res.c_prog)
          res.c_result := by
  rw [translate_lexpr]
  simp only [Bind.bind, Stdpp.MBind.mbind]
  cases (translate_lexpr_op op s).c_result
  · cases (write_var ι"R0" v (translate_lexpr_op op s).c_state).c_result <;>
      simp [list_compiler_monoid,List.append_assoc]
  · rfl

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.pass]
def pass (args : List Ident) (vars statics : List (Ident × Int)) (e : LExpr) : M Unit := do
  let ns := remove_dups (args ++ (statics.map Prod.fst ++
    (vars.map Prod.fst ++ assigned_vars (lexpr_to_expr e))))
  let s ← cget
  save_r30
  allocate_places ns variable_registers
  initialize_args args
  initialize_locals vars
  initialize_statics s.s_statics_base statics
  move_sp false
  translate_lexpr e
  move_sp true
  restore_callee_save_registers
  cappend [Aret]

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.test_fn_expr]
def test_fn_expr : LExpr :=
  LLetE ι"r" (LBinOp (VVar ι"a") AddOp (VVar ι"b"))
    (LLetE ι"r" (LBinOp (VVar ι"r") AddOp (VVar ι"c"))
      (LEnd (LBinOp (VVar ι"a") AddOp (VVar ι"r"))))

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.test_fn]
def test_fn : FnDef :=
  ⟨[ι"a",ι"b"], [(ι"s",42)], [(ι"c",1)], lexpr_to_expr test_fn_expr, lexpr_is_static _⟩

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.test2_fn_expr]
def test2_fn_expr : LExpr :=
  LIf (LVarVal (VVar ι"a"))
    (LIf (LVarVal (VVar ι"b")) (LEnd (LVarVal (VVal (StaticValNum 1))))
      (LEnd (LVarVal (VVal (StaticValNum 2)))))
    (LIf (LVarVal (VVar ι"b")) (LEnd (LVarVal (VVal (StaticValNum 3))))
      (LEnd (LVarVal (VVal (StaticValNum 4)))))

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.test2_fn]
def test2_fn : FnDef :=
  ⟨[ι"a",ι"b"], [], [], lexpr_to_expr test2_fn_expr, lexpr_is_static _⟩

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.test3_fn_expr]
def test3_fn_expr : LExpr :=
  LLetE ι"r" (LCall (VVal (StaticValFn ι"test3")) [VVar ι"a", VVal (StaticValNum 1)])
    (LEnd (LVarVal (VVar ι"r")))

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.test3_fn]
def test3_fn : FnDef :=
  ⟨[ι"a",ι"b"], [], [], lexpr_to_expr test3_fn_expr, lexpr_is_static _⟩

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.ProofFixedValues]
class ProofFixedValues where
  pf_sp : Int
  pf_ins : GMap Int asm_instr
  pf_fns : GMap Ident FnDef
  pf_cs : List RecToAsmStackItem
  pf_rsold : GMap Ident Int
  pf_f2i : GMap Ident Int
  pf_statics_base : Int

attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.Build_ProofFixedValues] ProofFixedValues.mk
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.pf_sp] ProofFixedValues.pf_sp
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.pf_ins] ProofFixedValues.pf_ins
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.pf_fns] ProofFixedValues.pf_fns
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.pf_cs] ProofFixedValues.pf_cs
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.pf_rsold] ProofFixedValues.pf_rsold
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.pf_f2i] ProofFixedValues.pf_f2i
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.pf_statics_base] ProofFixedValues.pf_statics_base
export ProofFixedValues (pf_sp pf_ins pf_fns pf_cs pf_rsold pf_f2i pf_statics_base)

noncomputable section proof
variable [pf : ProofFixedValues]
local bi (UPred rec_to_asmUR)

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.stack_slot]
def stack_slot (sz slot : Nat) (v : Int) : UPred rec_to_asmUR :=
  iprop(⌜slot < sz⌝ ∗ (pf_sp - (slot : Int) - 1) ↦m (some v))

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.stack_slot_uninit]
def stack_slot_uninit (sz : Nat) (slots : List Nat) : UPred rec_to_asmUR :=
  iprop([∗list] s ∈ slots, ∃ v, stack_slot sz s v)

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.stack_slot_uninit_to_uninit]
theorem stack_slot_uninit_to_uninit (slots : List Nat) (sz : Nat) :
    let adrs := slots.map (fun slot : Nat => pf_sp - (slot : Int) - 1);
    ⊢ stack_slot_uninit sz slots -∗
      ⌜∀ a ∈ adrs, pf_sp - (sz : Int) ≤ a ∧ a < pf_sp⌝ ∗
        [∗list] a ∈ adrs, ∃ v, a ↦m (some v) := by
  dsimp only
  iintro h
  iinduction slots generalizing h with
  | nil =>
    isplit
    · ipureintro; simp
    simp only [List.map_nil, bigSepL_nil.to_eq]
    itrivial
  | cons s slots ih =>
    simp only [stack_slot_uninit,List.map_cons,bigSepL_cons.to_eq,stack_slot]
    icases h with ⟨⟨%v,%hs,hv⟩,h⟩
    ihave ⟨%ha,ht⟩ := ih $$ h
    isplit
    · ipureintro
      intro a h
      rcases List.mem_cons.mp h with rfl | h
      · omega
      exact ha a h
    iframe ht
    iexists v
    iexact hv

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.cr2a_regs_inv]
def cr2a_regs_inv (s : CGState) (lr rs : GMap Ident Int) : UPred rec_to_asmUR :=
  iprop(⌜pf_rsold !!! ι"SP" = pf_sp⌝ ∗
    ⌜rs !!! ι"SP" = (if s.s_sp_above then pf_sp else pf_sp - (s.s_stacksize : Int))⌝ ∗
    ⌜map_scramble touched_registers lr rs⌝ ∗
    ⌜s.s_f2i = pf_f2i⌝ ∗ ⌜s.s_statics_base = pf_statics_base⌝)

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.cr2a_inv]
def cr2a_inv (s : CGState) (lr rs : GMap Ident Int) (mem : GMap Int (Option Int)) (h : HeapState) :
    UPred rec_to_asmUR :=
  iprop(∃ ssz, r2a_mem_inv (pf_sp - (s.s_stacksize : Int)) ssz mem ∗
    r2a_heap_inv h ∗ cr2a_regs_inv s lr rs)

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.stack_slot_lookup]
theorem stack_slot_lookup (slot : Nat) (v : Int) (mem : GMap Int (Option Int)) (sp : Int)
    (ssz sz : Nat) :
    ⊢ stack_slot sz slot v -∗ r2a_mem_inv sp ssz mem -∗
      ⌜mem !! (pf_sp - (slot : Int) - 1) = some (some v)⌝ := by
  unfold stack_slot
  iintro ⟨-,hv⟩ hm
  iapply r2a_mem_lookup _ _ _ _ _ $$ hm hv

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.stack_slot_mono]
theorem stack_slot_mono (sz sz' slot : Nat) (v : Int) (h : sz ≤ sz') :
    ⊢ stack_slot sz slot v -∗ stack_slot sz' slot v := by
  unfold stack_slot
  iintro ⟨%hs,hv⟩
  iframe
  ipureintro
  exact Nat.lt_of_lt_of_le hs h

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.cr2a_regs_inv_mono_insert]
theorem cr2a_regs_inv_mono_insert (rs : GMap Ident Int) (s : CGState) (r : Ident) (lr : GMap Ident Int) (v : Int)
    (hr : r ∈ touched_registers ∧ r ≠ ι"SP") :
    ⊢ cr2a_regs_inv s lr rs -∗ cr2a_regs_inv s lr (<[r := v]>rs) := by
  unfold cr2a_regs_inv
  rw [lookup_total_insert_ne _ _ _ _ hr.2, map_scramble_insert_r_in _ _ _ _ _ hr.1]
  iintro h; iexact h

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.cr2a_regs_inv_mono_insert_l]
theorem cr2a_regs_inv_mono_insert_l (rs : GMap Ident Int) (s : CGState) (r : Ident) (lr : GMap Ident Int) (v : Int)
    (hr : r ∈ touched_registers ∧ r ≠ ι"SP") :
    ⊢ cr2a_regs_inv s lr (<[r := v]>rs) -∗ cr2a_regs_inv s lr rs := by
  unfold cr2a_regs_inv
  rw [lookup_total_insert_ne _ _ _ _ hr.2]
  iintro ⟨hsp,hs,%hm,hf,ha⟩
  iframe
  ipureintro
  exact Trans.trans hm ((map_scramble_insert_l_in _ _ _ _ _ hr.1).mpr (map_scramble_eq _ _))

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.cr2a_places_inv]
def cr2a_places_inv (sz : Nat) (ps : GMap Ident Place) (sr : List (Ident × Nat)) (vs : GMap Ident RecVal) (rs : GMap Ident Int) :
    UPred rec_to_asmUR :=
  iprop(([∗map] n ↦ p ∈ ps, ∃ av,
    (match vs !! n with | some v => r2a_val_rel v av | none => iprop(True)) ∗
    (match p with
      | PReg r => iprop(⌜r ∈ variable_registers⌝ ∗ ⌜rs !!! r = av⌝ ∗ ⌜r ∈ sr.map Prod.fst⌝)
      | PStack slot => stack_slot sz slot av)) ∗
    ([∗list] r ∈ sr, stack_slot sz r.2 (pf_rsold !!! r.1)) ∗
    ⌜sr.map Prod.fst ⊆ ι"R30" :: variable_registers⌝ ∗
    ⌜∀ v ∈ variable_registers, v ∈ sr.map Prod.fst ∨ pf_rsold !!! v = rs !!! v⌝ ∗
    ⌜∀ v₁ v₂ r, ps !! v₁ = some (PReg r) → ps !! v₂ = some (PReg r) → v₁ = v₂⌝)

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.cr2a_places_inv_mono_rs]
theorem cr2a_places_inv_mono_rs (rs : GMap Ident Int) (ps : GMap Ident Place) (sr : List (Ident × Nat)) (vs : GMap Ident RecVal)
    (rs' : GMap Ident Int) (sz : Nat) (hp : map_preserved variable_registers rs rs') :
    ⊢ cr2a_places_inv sz ps sr vs rs -∗ cr2a_places_inv sz ps sr vs rs' := by
  unfold cr2a_places_inv
  iintro ⟨hp,hs,hsub,%hv,hi⟩
  iframe hs hsub hi
  isplitl [hp]
  · iapply bigSepM_impl $$ hp
    iintro !> %k %p %hk ⟨%av,ha,hp⟩
    iexists av
    iframe ha
    cases p with
    | PStack => iexact hp
    | PReg r =>
      simp only
      icases hp with ⟨%hr,%he,%hs⟩
      rw [← map_preserved_elem_of_eq _ _ _ _ hr hp]
      ipureintro
      exact ⟨hr,he,hs⟩
  ipureintro
  intro v h
  rw [← map_preserved_elem_of_eq _ _ _ _ h hp]
  exact hv v h

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.cr2a_places_inv_mono_sz]
theorem cr2a_places_inv_mono_sz (sz sz' : Nat) (rs : GMap Ident Int) (ps : GMap Ident Place) (sr : List (Ident × Nat)) (vs : GMap Ident RecVal)
    (h : sz ≤ sz') :
    ⊢ cr2a_places_inv sz ps sr vs rs -∗ cr2a_places_inv sz' ps sr vs rs := by
  unfold cr2a_places_inv
  iintro ⟨hp,hs,hsub,hv,hi⟩
  iframe hsub hv hi
  isplitl [hp]
  · iapply bigSepM_impl $$ hp
    iintro !> %k %p %hk ⟨%av,ha,hp⟩
    iexists av
    iframe ha
    cases p with
    | PReg => iexact hp
    | PStack slot =>
      simp only
      iapply stack_slot_mono _ _ slot av h $$ hp
  iapply bigSepL_impl $$ hs
  iintro !> %i %p %hpi hp
  iapply stack_slot_mono _ _ _ _ h $$ hp

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.sim]
def sim (n : Ordinal.{u}) (b : Bool) (dins : List DeepAsmInstr) (e : RecExpr) (s : CGState) (rs : GMap Ident Int) (h h' : HeapState) :
    UPred rec_to_asmUR :=
  iprop(∀ (mem : GMap Int (Option Int)) (lr : GMap Ident Int) (rf : UPred rec_to_asmUR),
    ⌜deep_to_asm_instrs (rs !!! ι"PC") dins ⊆ pf_ins⌝ -∗
    rf -∗ r2a_f2i_incl s.s_f2i (FiniteMap.dom_set pf_ins) -∗ cr2a_inv s lr rs mem h' -∗
    iSat_end
      ((⟨ARunning [],rs,mem,pf_ins⟩ : AsmState) ⪯{asm_trans, rec_to_asm_trans (FiniteMap.dom_set pf_ins) s.s_f2i rec_trans, n, b}
        ((SMProg,Rec e h () pf_fns),((PPInside,R2A pf_cs lr),uPred_shrink rf))))

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.to_sim]
theorem to_sim (n : Ordinal.{u}) (b : Bool) (dins : List DeepAsmInstr) (e : RecExpr) (s : CGState) (rs : GMap Ident Int) (h h' : HeapState) :
    sim n b dins e s rs h h' ⊢ sim n b dins e s rs h h' := .rfl

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.sim_mono_s]
theorem sim_mono_s (n : Ordinal.{u}) (b : Bool) (dins : List DeepAsmInstr) (e : RecExpr) (s s' : CGState) (rs : GMap Ident Int) (h h' : HeapState) :
    ⊢ (∀ lr mem, cr2a_inv s lr rs mem h' -∗
      ⌜s'.s_f2i = s.s_f2i⌝ ∗ cr2a_inv s' lr rs mem h' ∗ sim n b dins e s' rs h h') -∗
      sim n b dins e s rs h h' := by
  unfold sim
  iintro hc %mem %lr %rf %hins hrf hf hi
  ihave ⟨%he,hi,hc⟩ := hc $$ %lr %mem hi
  rw [← he]
  iapply hc $$ %mem %lr %rf %hins hrf hf hi

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.sim_mono_b]
theorem sim_mono_b (n : Ordinal.{u}) (b : Bool) (dins : List DeepAsmInstr) (e : RecExpr) (s : CGState) (rs : GMap Ident Int) (h h' : HeapState) :
    sim n b dins e s rs h h' ⊢ sim n true dins e s rs h h' := by
  unfold sim
  iintro hc %mem %lr %rf %hins hrf hf hi
  iSatStop hs
  apply tsim_mono_b _ _ _ _ b
  iSatStart hs
  unfold iSat_end
  iapply hc $$ %mem %lr %rf %hins hrf hf hi

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.sim_get_sp]
theorem sim_get_sp (s : CGState) (p : List DeepAsmInstr) (b : Bool) (n : Ordinal.{u}) (rs : GMap Ident Int) (e : RecExpr) (h h' : HeapState) :
    ⊢ (⌜rs !!! ι"SP" = (if s.s_sp_above then pf_sp else pf_sp - (s.s_stacksize : Int))⌝ -∗
      sim n b p e s rs h h') -∗ sim n b p e s rs h h' := by
  unfold sim cr2a_inv cr2a_regs_inv
  iintro hc %mem %lr %rf %hins hrf hf ⟨%sz,hm,hh,hsp,%he,hrest⟩
  iapply hc $$ %he %mem %lr %rf %hins hrf hf
  iexists sz
  iframe
  ipureintro
  exact he

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.sim_f2i_incl]
theorem sim_f2i_incl (n : Ordinal.{u}) (b : Bool) (dins : List DeepAsmInstr) (e : RecExpr) (s : CGState) (rs : GMap Ident Int) (h h' : HeapState) :
    (r2a_f2i_incl s.s_f2i (FiniteMap.dom_set pf_ins) -∗ sim n b dins e s rs h h') ⊢
    sim n b dins e s rs h h' := by
  unfold sim
  iintro hc %mem %lr %rf %hins hrf #hf hi
  iapply hc $$ hf %mem %lr %rf %hins hrf hf hi

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.sim_alloc_shared]
theorem sim_alloc_shared (n : Ordinal.{u}) (b : Bool) (p : List DeepAsmInstr) (e : RecExpr) (s : CGState) (rs : GMap Ident Int) (h h' : HeapState) (sz : Int) (l : Loc) (a : Int)
    (hf : heap_is_fresh h' l) :
    ⊢ ([∗list] j ∈ seqZ a sz, j ↦m (some 0)) -∗
      (r2a_shared l.1 a -∗ sim n b p e s rs h (heap_alloc h' l sz)) -∗ sim n b p e s rs h h' := by
  unfold sim cr2a_inv
  iintro ha hc %mem %lr %rf %hins hrf hf ⟨%ssz,hm,hh,hr⟩
  iSatStop hs
  iSatStartBupd hs
  imod r2a_heap_alloc_shared h' l a sz hf $$ hh ha with ⟨hl,hh⟩
  imodintro
  unfold iSat_end
  iapply hc $$ hl %mem %lr %rf %hins hrf hf
  iexists ssz
  iframe

private theorem simWriteReg (r : Ident) (F : GMap Ident Int → Int) (d : DeepAsmInstr)
    (n : Ordinal.{u}) (b : Bool) (p' : List DeepAsmInstr) (e : RecExpr)
    (rs : GMap Ident Int) (s : CGState) (h h' : HeapState)
    (hd : deep_to_asm_instr d = [WriteReg r F, WriteReg ι"PC" (fun m => m !!! ι"PC" + 1)])
    (hr : r ∈ touched_registers ∧ r ≠ ι"SP" ∧ r ≠ ι"PC") :
    ⊢ sim n true p' e s (<[ι"PC" := rs !!! ι"PC" + 1]>(<[r := F rs]>rs)) h h' -∗
      sim n b (d :: p') e s rs h h' := by
  unfold sim cr2a_inv
  iintro hc %mem %lr %rf %hins hrf hf ⟨%ssz,hm,hh,hr⟩
  iSatStop hs
  tstep_i
  rintro _ rfl
  obtain ⟨hcode,hrest⟩ := deep_to_asm_instrs_cons_inv _ _ _ _ hins
  rw [hcode,hd]
  tstep_i
  tstep_i
  rw [lookup_total_insert_ne _ _ _ _ hr.2.2]
  simp only [option_trace,Bool.true_or]
  iSatStart hs
  unfold iSat_end
  iapply hc $$ %mem %lr %rf %_ hrf hf
  · rw [lookup_total_insert_eq]; exact hrest
  iexists ssz
  iframe hm hh
  iapply cr2a_regs_inv_mono_insert _ _ ι"PC" _ _ (by decide)
  iapply cr2a_regs_inv_mono_insert _ _ r _ _ ⟨hr.1,hr.2.1⟩ $$ hr

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.sim_Amov]
theorem sim_Amov (r : Ident) (o : AsmOperand) (n : Ordinal.{u}) (b : Bool) (p' : List DeepAsmInstr) (e : RecExpr)
    (rs : GMap Ident Int) (s : CGState) (h h' : HeapState)
    (hr : r ∈ touched_registers ∧ r ≠ ι"SP" ∧ r ≠ ι"PC") :
    ⊢ sim n true p' e s (<[ι"PC" := rs !!! ι"PC" + 1]>(<[r := op_lookup rs o]>rs)) h h' -∗
      sim n b (Amov r o :: p') e s rs h h' :=
  simWriteReg r (fun m => op_lookup m o) _ _ _ _ _ _ _ _ _ rfl hr

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.sim_Aadd]
theorem sim_Aadd (rd r₁ : Ident) (o : AsmOperand) (n : Ordinal.{u}) (b : Bool) (p' : List DeepAsmInstr) (e : RecExpr)
    (rs : GMap Ident Int) (s : CGState) (h h' : HeapState)
    (hr : rd ∈ touched_registers ∧ rd ≠ ι"SP" ∧ rd ≠ ι"PC") :
    ⊢ sim n true p' e s (<[ι"PC" := rs !!! ι"PC" + 1]>(<[rd := rs !!! r₁ + op_lookup rs o]>rs)) h h' -∗
      sim n b (Aadd rd r₁ o :: p') e s rs h h' :=
  simWriteReg rd (fun m => m !!! r₁ + op_lookup m o) _ _ _ _ _ _ _ _ _ rfl hr

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.sim_Astore]
theorem sim_Astore (r r₁ : Ident) (o : Int) (n : Ordinal.{u}) (b : Bool) (p' : List DeepAsmInstr) (e : RecExpr)
    (rs : GMap Ident Int) (s : CGState) (h h' : HeapState) (a v : Int)
    (he : rs !!! r₁ = a - o) :
    ⊢ a ↦m (some v) -∗
      (a ↦m (some (rs !!! r)) -∗ sim n true p' e s (<[ι"PC" := rs !!! ι"PC" + 1]>rs) h h') -∗
      sim n b (Astore r r₁ o :: p') e s rs h h' := by
  unfold sim cr2a_inv
  iintro ha hc %mem %lr %rf %hins hrf hf ⟨%ssz,hm,hh,hr⟩
  iSatStop hs
  tstep_i
  rintro _ rfl
  obtain ⟨hcode,hrest⟩ := deep_to_asm_instrs_cons_inv _ _ _ _ hins
  rw [hcode,deep_to_asm_instr]
  iSatStart hs
  ihave %hv := r2a_mem_lookup a (some v) mem _ ssz $$ hm ha
  iSatStop hs
  tstep_i
  rw [he,Int.sub_add_cancel]
  refine ⟨some v,hv,?_⟩
  tstep_i
  simp only [option_trace,Bool.true_or]
  iSatStartBupd hs
  imod r2a_mem_update (rs !!! r) a (some v) mem _ ssz $$ hm ha with ⟨hm,ha⟩
  imodintro
  unfold iSat_end
  iapply hc $$ ha %_ %lr %rf %_ hrf hf
  · rw [lookup_total_insert_eq]; exact hrest
  iexists ssz
  iframe hm hh
  iapply cr2a_regs_inv_mono_insert _ _ ι"PC" _ _ (by decide) $$ hr

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.sim_Var]
theorem sim_Var (s : CGState) (p : List DeepAsmInstr) (b : Bool) (n : Ordinal.{u}) (rs : GMap Ident Int) (h h' : HeapState) (e : RecExpr) (K : List ExprEctx)
    (v : Ident) [hf : RecExprFill e K (Var v)] :
    ⊢ sim n b p e s rs h h' := by
  rw [hf.rec_expr_fill_proof]
  unfold sim
  iintro %mem %lr %rf %hins hrf hf hi
  iSatStop
  tstep_s

section Stack

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.move_sp_correct]
theorem move_sp_correct (s s' : CGState) (p p' : List DeepAsmInstr) (r : Unit) (n : Ordinal.{u}) (b : Bool)
    (e : RecExpr) (rs : GMap Ident Int) (ab : Bool) (h h' : HeapState)
    (hr : crun s (move_sp ab) = CResult s' p (CSuccess r)) :
    ⊢ (∀ pc' sp', ⌜s' = {s with s_sp_above := ab}⌝ -∗
        sim n true p' e s' (<[ι"PC" := pc']>(<[ι"SP" := sp']>rs)) h h') -∗
      sim n b (p ++ p') e s rs h h' := by
  simp [move_sp, Bind.bind, Pure.pure, _root_.and_assoc] at hr
  obtain ⟨hne, rfl, rfl⟩ := hr
  iintro hc
  iapply sim_get_sp
  iintro %hsp
  unfold sim cr2a_inv
  iintro %mem %lr %rf %hins hrf hf ⟨%sz,hm,hh,hr⟩
  iSatStop hs
  tstep_i
  rintro _ rfl
  obtain ⟨hcode,hrest⟩ := deep_to_asm_instrs_cons_inv _ _ _ _ hins
  rw [hcode,deep_to_asm_instr]
  tstep_i
  tstep_i
  simp (disch := decide) only [lookup_total_insert_ne,option_trace,Bool.true_or,op_lookup]
  iSatStart hs
  unfold iSat_end
  iapply hc $$ %_ %_ %rfl %mem %lr %rf %_ hrf hf
  · rw [lookup_total_insert_eq]; exact hrest
  iexists sz
  iframe hm hh
  iapply cr2a_regs_inv_mono_insert _ _ ι"PC" _ _ (by decide)
  unfold cr2a_regs_inv
  icases hr with ⟨%h₁,%h₂,%h₃,%h₄,%h₅⟩
  ipureintro
  rw [lookup_total_insert_eq,map_scramble_insert_r_in _ _ _ _ _ (by decide)]
  refine ⟨h₁,?_,h₃,h₄,h₅⟩
  dsimp only
  rw [hsp]
  cases ab <;> cases ha : s.s_sp_above <;> simp [ha] at hne ⊢
  omega

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.alloc_stack_correct]
theorem alloc_stack_correct (s s' : CGState) (p p' : List DeepAsmInstr) (r : Nat) (n : Ordinal.{u}) (b : Bool)
    (e : RecExpr) (rs : GMap Ident Int) (h h' : HeapState) (sz : Nat)
    (hr : crun s (alloc_stack sz) = CResult s' p (CSuccess r)) (hn : 0 < (sz : Int)) :
    ⊢ (∀ pc' r17', ⌜s' = {s with s_stacksize := s.s_stacksize + sz}⌝ -∗
        ⌜r = s.s_stacksize⌝ -∗
        r2a_mem_uninit (pf_sp - (s.s_stacksize : Int) - sz) sz -∗
        sim n true p' e s' (<[ι"PC" := pc']>(<[ι"R17" := r17']>rs)) h h') -∗
      sim n b (p ++ p') e s rs h h' := by
  simp [alloc_stack, Bind.bind, Pure.pure, _root_.and_assoc] at hr
  obtain ⟨hab, hguard, rfl, rfl, rfl⟩ := hr
  iintro hc
  iapply sim_get_sp
  iintro %hsp
  unfold sim cr2a_inv
  iintro %mem %lr %rf %hins hrf hf ⟨%ssz,hm,hh,hregs⟩
  iSatStop hs
  tstep_i
  rintro _ rfl
  obtain ⟨hcode,hrest⟩ := deep_to_asm_instrs_cons_inv _ _ _ _ hins
  rw [hcode,deep_to_asm_instr]
  iSatStart hs
  ihave %hex := r2a_mem_exists sz _ ssz mem ⟨hn,hguard⟩ $$ hm
  obtain ⟨mv,hv⟩ := hex
  iSatStop hs
  tstep_i
  rw [hsp, ite_eq_left hab, ← Int.sub_eq_add_neg, ← Int.sub_sub]
  refine ⟨mv,hv,?_⟩
  cases mv with
  | none => tstep_i
  | some v =>
    tstep_i
    simp (disch := decide) only [lookup_total_insert_ne,option_trace,Bool.true_or]
    iSatStartBupd hs
    imod r2a_mem_alloc sz _ ssz mem v hv ⟨Int.le_of_lt hn,hguard⟩ $$ hm with ⟨%_,hm,ha⟩
    imodintro
    unfold iSat_end
    iapply hc $$ %_ %v %rfl %rfl ha %mem %lr %rf %_ hrf hf
    · rw [lookup_total_insert_eq]; exact hrest
    iexists (ssz - (sz : Int).toNat)
    simp only [Int.natCast_add, Int.sub_sub]
    iframe hm hh
    iapply cr2a_regs_inv_mono_insert _ _ ι"PC" _ _ (by decide)
    iapply cr2a_regs_inv_mono_insert _ _ ι"R17" _ _ (by decide)
    unfold cr2a_regs_inv
    simp only [hab,ite_true]
    iexact hregs

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.alloc_stack_correct_slot]
theorem alloc_stack_correct_slot (s s' : CGState) (p p' : List DeepAsmInstr) (r : Nat) (n : Ordinal.{u}) (b : Bool)
    (e : RecExpr) (rs : GMap Ident Int) (h h' : HeapState)
    (hr : crun s (alloc_stack 1) = CResult s' p (CSuccess r)) :
    ⊢ (∀ v pc' r17', ⌜s' = {s with s_stacksize := s.s_stacksize + 1}⌝ -∗
        ⌜r = s.s_stacksize⌝ -∗ stack_slot (s.s_stacksize + 1) s.s_stacksize v -∗
        sim n true p' e s' (<[ι"PC" := pc']>(<[ι"R17" := r17']>rs)) h h') -∗
      sim n b (p ++ p') e s rs h h' := by
  iintro hc
  iapply alloc_stack_correct s s' p p' r n b e rs h h' 1 hr (by decide)
  iintro %pc %w %he %hv ha
  unfold r2a_mem_uninit
  simp only [Int.natCast_one,show ∀ a, seqZ a 1 = [a] from fun a => by
    simp [seqZ],bigSepL_cons.to_eq]
  icases ha with ⟨⟨%v,hv⟩,-⟩
  iapply hc $$ %v %pc %w %he %hv
  unfold stack_slot
  iframe
  ipureintro
  omega

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.read_stack_correct]
theorem read_stack_correct (s s' : CGState) (p p' : List DeepAsmInstr) (r : Ident) (res : Unit) (b : Bool)
    (n : Ordinal.{u}) (slot : Nat) (rs : GMap Ident Int) (v : Int) (e : RecExpr) (h h' : HeapState) (sz : Nat)
    (hr : crun s (read_stack r slot) = CResult s' p (CSuccess res))
    (ht : r ∈ touched_registers ∧ r ≠ ι"SP" ∧ r ≠ ι"PC") :
    ⊢ stack_slot sz slot v -∗
      (⌜s' = s⌝ -∗ stack_slot sz slot v -∗
        sim n true p' e s' (<[ι"PC" := rs !!! ι"PC" + (p.length : Int)]>(<[r := v]>rs)) h h') -∗
      sim n b (p ++ p') e s rs h h' := by
  unfold read_stack stack_offset at hr
  iintro hv hc
  simp [Bind.bind, Pure.pure, _root_.and_assoc] at hr
  obtain ⟨rfl, rfl⟩ := hr
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
  iapply sim_get_sp
  iintro %hsp
  unfold sim cr2a_inv
  iintro %mem %lr %rf %hins hrf hf ⟨%ssz,hm,hh,hregs⟩
  iSatStop hs
  tstep_i
  rintro _ rfl
  obtain ⟨hcode,hrest⟩ := deep_to_asm_instrs_cons_inv _ _ _ _ hins
  rw [hcode,deep_to_asm_instr]
  iSatStart hs
  ihave %hv := stack_slot_lookup slot v mem _ ssz sz $$ hv hm
  iSatStop hs
  tstep_i
  refine ⟨some v,?_,?_⟩
  · rw [hsp]
    refine Eq.trans (congrArg (fun a : Int => mem !! a) ?_) hv
    split <;> omega
  tstep_i
  rw [lookup_total_insert_ne _ _ _ _ ht.2.2]
  simp only [option_trace,Bool.true_or]
  iSatStart hs
  unfold iSat_end
  iapply hc $$ %trivial hv %mem %lr %rf %_ hrf hf
  · rw [lookup_total_insert_eq]; exact hrest
  iexists ssz
  iframe hm hh
  iapply cr2a_regs_inv_mono_insert _ _ ι"PC" _ _ (by decide)
  iapply cr2a_regs_inv_mono_insert _ _ _ _ _ ⟨ht.1,ht.2.1⟩ $$ hregs

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.write_stack_correct]
theorem write_stack_correct (s s' : CGState) (p p' : List DeepAsmInstr) (r : Ident) (res : Unit) (b : Bool)
    (n : Ordinal.{u}) (slot : Nat) (rs : GMap Ident Int) (v : Int) (e : RecExpr) (h h' : HeapState) (sz : Nat)
    (hr : crun s (write_stack r slot) = CResult s' p (CSuccess res)) :
    ⊢ stack_slot sz slot v -∗
      (⌜s' = s⌝ -∗ stack_slot sz slot (rs !!! r) -∗
        sim n true p' e s' (<[ι"PC" := rs !!! ι"PC" + (p.length : Int)]>rs) h h') -∗
      sim n b (p ++ p') e s rs h h' := by
  unfold write_stack stack_offset at hr
  unfold stack_slot
  iintro ⟨hb,hv⟩ hc
  simp [Bind.bind, Pure.pure, _root_.and_assoc] at hr
  obtain ⟨rfl, rfl⟩ := hr
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
  iapply sim_get_sp
  iintro %hsp
  iapply sim_Astore r ι"SP" _ n b p' e rs _ h h' _ v _ $$ hv
  · rw [hsp]
    split <;> omega
  iintro hv
  iapply hc $$ %trivial
  iframe

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.clear_mem_correct_inv]
theorem clear_mem_correct_inv (s s' : CGState) (p p' : List DeepAsmInstr) (r : Ident) (res : List Unit)
    (n : Ordinal.{u}) (rs : GMap Ident Int) (e : RecExpr) (h h' : HeapState) (sz a : Int)
    (hr : crun s (cmap (E := Error) (A := list_compiler_monoid DeepAsmInstr)
      (seqZ 0 sz) 0 (fun _ o => cappend [Astore ι"R1" r o])) = CResult s' p (CSuccess res))
    (he : rs !!! r = a) (h₁ : rs !!! ι"R1" = 0) (hn : r ≠ ι"PC" ∧ r ≠ ι"R1") :
    ⊢ r2a_mem_uninit a sz -∗
      (∀ rs', ⌜s' = s⌝ -∗ ⌜map_scramble [ι"PC"] rs rs'⌝ -∗
        ([∗list] j ∈ seqZ a sz, j ↦m (some 0)) -∗ sim n true p' e s' rs' h h') -∗
      sim n true (p ++ p') e s rs h h' := by
  unfold r2a_mem_uninit
  rw [← show (seqZ 0 sz).map (a + ·) = seqZ a sz from fmap_add_seqZ0 a sz]
  generalize seqZ 0 sz = l at *
  induction l generalizing rs p res with
  | nil =>
    simp [cmap] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    iintro ha hc
    rw [List.nil_append]
    iapply hc $$ %rs %rfl %(map_scramble_eq _ _)
    simp only [List.map_nil,bigSepL_nil.to_eq]
    itrivial
  | cons o os ih =>
    rw [cmap] at hr
    simp only [List.map_cons,bigSepL_cons.to_eq]
    iintro ⟨⟨%v,hv⟩,ha⟩ hc
    subst a
    simp [_root_.and_assoc] at hr
    obtain ⟨_, q, ⟨_, _, vals, heq, rfl, rfl, rfl⟩, rfl⟩ := hr
    simp only [List.cons_append]
    iapply sim_Astore ι"R1" r o n true _ e rs s h h' (rs !!! r + o) v (by omega) $$ hv
    iintro hv
    iapply ih q vals (<[ι"PC" := rs !!! ι"PC" + 1]>rs)
      (lookup_total_insert_ne _ _ _ _ (Ne.symm hn.1)) ((lookup_total_insert_ne _ _ _ _ (by decide)).trans h₁)
      (by rw [cmap_S]; exact heq) $$ ha
    iintro %rs' %hs %hm ha
    iapply hc $$ %rs' %hs %_
    · refine Trans.trans (r := map_scramble [ι"PC"]) ?_ hm
      rw [map_scramble_insert_r_in _ _ _ _ _ (by decide)]
      exact map_scramble_eq _ _
    rw [h₁]
    iframe

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.clear_mem_correct]
theorem clear_mem_correct (s s' : CGState) (p p' : List DeepAsmInstr) (r : Ident) (res : Unit)
    (n : Ordinal.{u}) (rs : GMap Ident Int) (e : RecExpr) (h h' : HeapState) (sz a : Int)
    (hr : crun s (clear_mem r sz) = CResult s' p (CSuccess res))
    (he : rs !!! r = a) (hn : r ≠ ι"PC" ∧ r ≠ ι"R1") :
    ⊢ r2a_mem_uninit a sz -∗
      (∀ rs', ⌜s' = s⌝ -∗ ⌜map_scramble [ι"PC",ι"R1"] rs rs'⌝ -∗
        ([∗list] j ∈ seqZ a sz, j ↦m (some 0)) -∗ sim n true p' e s' rs' h h') -∗
      sim n true (p ++ p') e s rs h h' := by
  subst a
  simp [clear_mem, Bind.bind, Pure.pure, _root_.and_assoc] at hr
  obtain ⟨q, ⟨res, heq⟩, rfl⟩ := hr
  iintro ha hc
  simp only [List.cons_append]
  iapply sim_Amov ι"R1" (ImmediateOp 0) n true _ e rs s h h' (by decide)
  simp only [op_lookup]
  iapply clear_mem_correct_inv s s' q p' r res n _ e h h' sz (rs !!! r) heq
    (by rw [lookup_total_insert_ne _ _ _ _ (Ne.symm hn.1),lookup_total_insert_ne _ _ _ _ (Ne.symm hn.2)])
    (by rw [lookup_total_insert_ne _ _ _ _ (by decide),lookup_total_insert_eq]) hn $$ ha
  iintro %rs' %hs %hm ha
  iapply hc $$ %rs' %hs %_ ha
  refine Trans.trans (r := map_scramble [ι"PC",ι"R1"]) ?_ (map_scramble_mono _ [ι"PC",ι"R1"] _ _ hm (by decide))
  rw [map_scramble_insert_r_in _ _ _ _ _ (by decide),
    map_scramble_insert_r_in _ _ _ _ _ (by decide)]
  exact map_scramble_eq _ _

end Stack

section Variables

omit pf in
private theorem tmpTouched (r : Ident) (rt : r ∈ tmp_registers ∧ r ≠ ι"PC") :
    r ∈ touched_registers ∧ r ≠ ι"SP" ∧ r ≠ ι"PC" :=
  ⟨list_elem_of_weaken tmp_registers touched_registers r rt.1 (by decide),
   fun he => (by decide : ι"SP" ∉ tmp_registers) (he ▸ rt.1), rt.2⟩

omit pf in
private theorem tmpPreserved (rs : GMap Ident Int) (r : Ident) (av pc : Int) (ht : r ∈ tmp_registers) :
    map_preserved variable_registers rs (<[ι"PC" := pc]>(<[r := av]>rs)) := by
  have hn : r ∉ variable_registers := fun h => (List.nodup_append.mp NoDup_touched_registers).2.2
    _ ht _ ((by decide : variable_registers ⊆ saved_registers) h) rfl
  rw [map_preserved_insert_r_not_in _ _ _ _ _ (by decide),
    map_preserved_insert_r_not_in _ _ _ _ _ hn]
  exact map_preserved_eq _ _

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.read_var_correct]
theorem read_var_correct (s s' : CGState) (p p' : List DeepAsmInstr) (r : Ident) (res : Unit)
    (b : Bool) (n : Ordinal.{u}) (rs : GMap Ident Int) (v : Ident) (v' : RecVal) (e : RecExpr) (vs : GMap Ident RecVal) (h h' : HeapState) (sz : Nat)
    (hr : crun s (read_var r v) = CResult s' p (CSuccess res))
    (rt : r ∈ tmp_registers ∧ r ≠ ι"PC") (hv : vs !! v = some v') :
    ⊢ cr2a_places_inv sz s.s_places s.s_saved_registers vs rs -∗
      (∀ pc' av, ⌜s' = s⌝ -∗ r2a_val_rel v' av -∗
        cr2a_places_inv sz s.s_places s.s_saved_registers vs (<[ι"PC" := pc']>(<[r := av]>rs)) -∗
        sim n true p' e s' (<[ι"PC" := pc']>(<[r := av]>rs)) h h') -∗
      sim n b (p ++ p') e s rs h h' := by
  unfold read_var at hr
  iintro hp hc
  simp [Bind.bind, _root_.and_assoc] at hr
  obtain ⟨pl, hpl, heq⟩ := hr
  iunfold cr2a_places_inv at hp
  icases hp with ⟨hp,hrest⟩
  ihave ⟨⟨%av,hv,hl⟩,hp⟩ := (bigSepM_lookup_acc hpl).mp $$ hp
  simp only [hv]
  icases hv with #hv
  cases pl with
  | PReg r' =>
    simp at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [List.singleton_append]
    icases hl with ⟨%hr',%ha,%hs⟩
    iapply sim_Amov r (RegisterOp r') _ _ _ _ _ _ _ _ (tmpTouched r rt)
    rw [op_lookup,ha]
    iapply hc $$ %_ %av %rfl hv
    iapply cr2a_places_inv_mono_rs rs _ _ _ _ sz (tmpPreserved _ r _ _ rt.1)
    unfold cr2a_places_inv
    iframe hrest
    iapply hp
    iexists av
    iframe hv
    ipureintro
    exact ⟨hr',ha,hs⟩
  | PStack slot =>
    dsimp only at heq
    iapply read_stack_correct s s' p p' r res b n slot rs av e h h' sz heq (tmpTouched r rt) $$ hl
    iintro %hs hl
    iapply hc $$ %_ %av %hs hv
    iapply cr2a_places_inv_mono_rs rs _ _ _ _ sz (tmpPreserved _ r _ _ rt.1)
    unfold cr2a_places_inv
    iframe hrest
    iapply hp
    iexists av
    iframe hv hl

omit pf in
private theorem variableTouched (r : Ident) (h : r ∈ variable_registers) :
    r ∈ touched_registers ∧ r ≠ ι"SP" ∧ r ≠ ι"PC" :=
  ⟨list_elem_of_weaken variable_registers touched_registers r h (by decide),
   fun he => (by decide : ι"SP" ∉ variable_registers) (he ▸ h),
   fun he => (by decide : ι"PC" ∉ variable_registers) (he ▸ h)⟩

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.write_var_correct]
theorem write_var_correct (v' : RecVal) (s s' : CGState) (p p' : List DeepAsmInstr) (r : Ident)
    (res : Unit) (b : Bool) (n : Ordinal.{u}) (rs : GMap Ident Int) (v : Ident) (av : Int) (e : RecExpr) (vs : GMap Ident RecVal) (h h' : HeapState) (sz : Nat)
    (hr : crun s (write_var r v) = CResult s' p (CSuccess res)) (he : rs !!! r = av) :
    ⊢ cr2a_places_inv sz s.s_places s.s_saved_registers vs rs -∗ r2a_val_rel v' av -∗
      (∀ rs', ⌜s' = s⌝ -∗ ⌜map_scramble (ι"PC" :: variable_registers) rs rs'⌝ -∗
        cr2a_places_inv sz s.s_places s.s_saved_registers (<[v := v']>vs) rs' -∗
        sim n true p' e s' rs' h h') -∗
      sim n b (p ++ p') e s rs h h' := by
  subst av
  unfold write_var at hr
  iintro hp hv hc
  simp [Bind.bind, _root_.and_assoc] at hr
  obtain ⟨pl, hpl, heq⟩ := hr
  iunfold cr2a_places_inv at hp
  icases hp with ⟨hp,hs,%hsub,%ha,%hb⟩
  ihave ⟨⟨%w,-,hl⟩,hp⟩ := (bigSepM_delete hpl).mp $$ hp
  cases pl with
  | PReg r' =>
    simp at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [List.singleton_append]
    icases hl with ⟨%hr',%hw,%hs⟩
    iapply sim_Amov r' (RegisterOp r) _ _ _ _ _ _ _ _ (variableTouched r' hr')
    rw [op_lookup]
    iapply hc $$ %_ %rfl %_
    · rw [map_scramble_insert_r_in _ _ _ _ _ (by simp),
        map_scramble_insert_r_in _ _ _ _ _ (List.mem_cons_of_mem _ hr')]
      exact map_scramble_eq _ _
    iapply cr2a_places_inv_mono_rs _ _ _ _ _ sz
      ((map_preserved_insert_r_not_in _ _ _ _ _ (by decide)).mpr (map_preserved_eq _ _))
    unfold cr2a_places_inv
    rw [(bigSepM_delete hpl).to_eq]
    iframe hs
    isplitl [hp hv]
    · isplitl [hv]
      · iexists (rs !!! r)
        simp only [get?_insert_eq rfl,lookup_total_insert_eq]
        iframe hv
        ipureintro
        exact ⟨hr',trivial,hs⟩
      iapply bigSepM_impl $$ hp
      iintro !> %k %p %hk ⟨%a,ha,hp⟩
      obtain ⟨hne,hk⟩ := get?_delete_some_iff.mp hk
      iexists a
      rw [get?_insert_ne hne]
      iframe ha
      cases p with
      | PStack => iexact hp
      | PReg r'' =>
        simp only
        icases hp with ⟨%hr'',%he,%hs'⟩
        have hn : r' ≠ r'' := by rintro rfl; exact hne (hb _ _ _ hpl hk)
        ipureintro
        exact ⟨hr'',(lookup_total_insert_ne _ _ _ _ hn).trans he,hs'⟩
    ipureintro
    refine ⟨hsub,?_,hb⟩
    intro u hu
    by_cases h : r' = u
    · exact Or.inl (h ▸ hs)
    rw [lookup_total_insert_ne _ _ _ _ h]
    exact ha u hu
  | PStack slot =>
    dsimp only at heq
    iapply write_stack_correct s s' p p' r res b n slot rs w e h h' sz heq $$ hl
    iintro %he hl
    iapply hc $$ %_ %he %_
    · rw [map_scramble_insert_r_in _ _ _ _ _ (by simp)]
      exact map_scramble_eq _ _
    iapply cr2a_places_inv_mono_rs _ _ _ _ _ sz
      ((map_preserved_insert_r_not_in _ _ _ _ _ (by decide)).mpr (map_preserved_eq _ _))
    unfold cr2a_places_inv
    rw [(bigSepM_delete hpl).to_eq]
    iframe hs
    isplitl [hp hv hl]
    · isplitl [hv hl]
      · iexists (rs !!! r)
        simp only [get?_insert_eq rfl]
        iframe
      iapply bigSepM_impl $$ hp
      iintro !> %k %p %hk hp
      rw [get?_insert_ne (get?_delete_some_iff.mp hk).1]
      iexact hp
    ipureintro
    exact ⟨hsub,ha,hb⟩

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.translate_val_correct]
theorem translate_val_correct (e : RecExpr) (s s' : CGState) (p p' : List DeepAsmInstr) (v : StaticVal)
    (av : Int) (n : Ordinal.{u}) (rs : GMap Ident Int) (h h' : HeapState)
    (hr : crun s (translate_val v) = CResult s' p (CSuccess av)) :
    ⊢ (⌜s = s'⌝ -∗ r2a_val_rel (static_val_to_val v) av -∗ sim n true p' e s' rs h h') -∗
      sim n true (p ++ p') e s rs h h' := by
  iintro hc
  cases v
  · simp [translate_val, Pure.pure] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    rw [List.nil_append,static_val_to_val,r2a_val_rel]
    iapply hc $$ %rfl %rfl
  · simp [translate_val, Pure.pure] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    rw [List.nil_append,static_val_to_val,r2a_val_rel]
    iapply hc $$ %rfl %rfl
  simp [translate_val, Bind.bind, _root_.and_assoc] at hr
  obtain ⟨rfl, hf, rfl⟩ := hr
  simp only [List.nil_append,static_val_to_val,r2a_val_rel]
  iapply sim_f2i_incl
  iintro hf
  iapply hc $$ %trivial
  iapply r2a_f2i_incl_single _ _ _ _ hf $$ hf

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.read_var_val_correct]
theorem read_var_val_correct (e : VarVal) (e' : RecExpr) (s s' : CGState) (p p' : List DeepAsmInstr)
    (n : Ordinal.{u}) (r : Ident) (rs : GMap Ident Int) (sz : Nat) (vs : GMap Ident RecVal) (res : Unit) (h h' : HeapState)
    (K : List ExprEctx) [hf : RecExprFill e' K (subst_map vs (var_val_to_expr e))]
    (hr : crun s (read_var_val r e) = CResult s' p (CSuccess res))
    (rt : r ∈ tmp_registers ∧ r ≠ ι"PC") :
    ⊢ cr2a_places_inv sz s.s_places s.s_saved_registers vs rs -∗
      (∀ pc' av v, ⌜s' = s⌝ -∗ r2a_val_rel v av -∗
        cr2a_places_inv sz s.s_places s.s_saved_registers vs (<[ι"PC" := pc']>(<[r := av]>rs)) -∗
        sim n true p' (expr_fill K (Val v)) s' (<[ι"PC" := pc']>(<[r := av]>rs)) h h') -∗
      sim n true (p ++ p') e' s rs h h' := by
  rw [hf.rec_expr_fill_proof]
  iintro hp hc
  cases e with
  | VVar x =>
    rw [read_var_val] at hr
    simp only [var_val_to_expr,subst_map]
    cases hx : vs !! x with
    | none => iapply sim_Var s _ true n rs h h' (expr_fill K (Var x)) _ x
    | some v =>
      iapply read_var_correct _ _ _ _ _ _ _ n _ x v _ _ _ _ sz hr rt hx $$ hp
      iintro %pc %av %he hv hp
      iapply hc $$ %pc %av %v %he hv hp
  | VVal v =>
    simp [read_var_val, Bind.bind, _root_.and_assoc] at hr
    obtain ⟨_, q, av, heq, rfl, rfl⟩ := hr
    simp only [List.append_assoc,List.singleton_append,var_val_to_expr,subst_map]
    iapply translate_val_correct _ _ _ q _ v av n rs h h' heq
    iintro %he hv
    subst_vars
    iapply sim_Amov r (ImmediateOp av) _ _ _ _ _ _ _ _ (tmpTouched r rt)
    rw [op_lookup]
    iapply hc $$ %_ %av %_ %rfl hv
    iapply cr2a_places_inv_mono_rs rs _ _ _ _ sz (tmpPreserved _ r _ _ rt.1) $$ hp

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.save_r30_correct]
theorem save_r30_correct (s s' : CGState) (p p' : List DeepAsmInstr) (r : Unit) (n : Ordinal.{u}) (b : Bool)
    (e : RecExpr) (rs : GMap Ident Int) (h h' : HeapState) (hr : crun s save_r30 = CResult s' p (CSuccess r))
    (hp : s.s_places = ∅) (hs : s.s_saved_registers = []) (he : pf_rsold = rs) :
    ⊢ (∀ pc' r17' slot,
        ⌜s' = {s with s_stacksize := s.s_stacksize + 1, s_saved_registers := [(ι"R30",slot)] }⌝ -∗
        cr2a_places_inv (s.s_stacksize + 1) ∅ s'.s_saved_registers ∅
          (<[ι"PC" := pc']>(<[ι"R17" := r17']>rs)) -∗
        sim n true p' e s' (<[ι"PC" := pc']>(<[ι"R17" := r17']>rs)) h h') -∗
      sim n b (p ++ p') e s rs h h' := by
  subst rs
  simp [save_r30, Bind.bind, Pure.pure, _root_.and_assoc] at hr
  obtain ⟨s₁, q, slot, ha, t, ⟨s₂, ⟨res, hw⟩, rfl⟩, rfl⟩ := hr
  iintro hc
  simp only [List.append_assoc]
  iapply alloc_stack_correct_slot s s₁ q _ slot _ _ _ _ _ _ ha
  iintro %v %pc %w %he %hz hv
  subst s₁ slot
  iapply write_stack_correct _ s₂ t p' ι"R30" res true n _ _ v _ _ _ _ hw $$ hv
  iintro %he hv
  subst s₂
  simp (disch := decide) only [insert_insert_same,lookup_total_insert_ne,lookup_total_insert_eq,hs,hp]
  unfold sim cr2a_inv cr2a_regs_inv
  iapply hc $$ %_ %w %s.s_stacksize %rfl
  iapply cr2a_places_inv_mono_rs pf_rsold _ _ _ _ _ (tmpPreserved _ ι"R17" _ _ (by decide))
  unfold cr2a_places_inv
  simp only [bigSepM_empty.to_eq,bigSepL_cons.to_eq,bigSepL_nil.to_eq]
  iframe
  ipureintro
  refine ⟨show [ι"R30"] ⊆ ι"R30" :: variable_registers from by decide,fun _ _ => .inr trivial,?_⟩
  intro v₁ v₂ r h₁
  rw [get?_empty] at h₁
  contradiction

end Variables

section Allocation

omit pf in
private theorem uniqueInsert (ps : GMap Ident Place) (x : Ident) (p : Place)
    (hs : ∀ u r, p = PReg r → ps !! u ≠ some (PReg r))
    (hi : ∀ a b r, ps !! a = some (PReg r) → ps !! b = some (PReg r) → a = b) :
    ∀ a b r, (<[x := p]>ps) !! a = some (PReg r) → (<[x := p]>ps) !! b = some (PReg r) → a = b := by
  intro a b r ha hb
  rcases get?_insert_some_iff.mp ha with ⟨rfl,he⟩ | ⟨_,ha⟩ <;>
    rcases get?_insert_some_iff.mp hb with ⟨rfl,he'⟩ | ⟨_,hb⟩
  · rfl
  · exact (hs _ _ he hb).elim
  · exact (hs _ _ he' ha).elim
  · exact hi _ _ _ ha hb

private theorem addSpill (s : CGState) (rs : GMap Ident Int) (x : Ident) (v pc w : Int)
    (hx : s.s_places !! x = none) :
    ⊢ cr2a_places_inv s.s_stacksize s.s_places s.s_saved_registers ∅ rs -∗
      stack_slot (s.s_stacksize + 1) s.s_stacksize v -∗
      cr2a_places_inv (s.s_stacksize + 1) (<[x := PStack s.s_stacksize]>s.s_places)
        s.s_saved_registers ∅ (<[ι"PC" := pc]>(<[ι"R17" := w]>rs)) := by
  iintro hp hv
  iapply cr2a_places_inv_mono_rs rs _ _ _ _ _ (tmpPreserved _ ι"R17" _ _ (by decide))
  ihave hp := cr2a_places_inv_mono_sz _ (s.s_stacksize + 1) _ _ _ _ (Nat.le_succ _) $$ hp
  unfold cr2a_places_inv
  icases hp with ⟨hp,hs,hsub,ha,%hi⟩
  iframe hs hsub ha
  isplitl [hp hv]
  · rw [(bigSepM_insert hx).to_eq]
    iframe hp
    iexists v
    simp only [get?_empty]
    iframe
  ipureintro
  exact uniqueInsert _ _ _ (by intro a r h; cases h) hi

private theorem addRegister (s : CGState) (rs : GMap Ident Int) (x v : Ident) (pc w : Int)
    (hx : s.s_places !! x = none) (hv : v ∈ variable_registers)
    (hne : v ∉ s.s_saved_registers.map Prod.fst) (hu : ∀ u, s.s_places !! u ≠ some (PReg v)) :
    ⊢ cr2a_places_inv s.s_stacksize s.s_places s.s_saved_registers ∅ rs -∗
      stack_slot (s.s_stacksize + 1) s.s_stacksize (rs !!! v) -∗
      cr2a_places_inv (s.s_stacksize + 1) (<[x := PReg v]>s.s_places)
        ((v,s.s_stacksize) :: s.s_saved_registers) ∅ (<[ι"PC" := pc]>(<[ι"R17" := w]>rs)) := by
  iintro hp hv
  iapply cr2a_places_inv_mono_rs rs _ _ _ _ _ (tmpPreserved _ ι"R17" _ _ (by decide))
  ihave hp := cr2a_places_inv_mono_sz _ (s.s_stacksize + 1) _ _ _ _ (Nat.le_succ _) $$ hp
  unfold cr2a_places_inv
  icases hp with ⟨hp,hs,%hsub,%ha,%hi⟩
  simp only [List.map_cons,bigSepL_cons.to_eq]
  isplitl [hp]
  · rw [(bigSepM_insert hx).to_eq]
    isplitr [hp]
    · iexists (rs !!! v)
      simp only [get?_empty]
      isplit
      · itrivial
      ipureintro
      exact ⟨hv,trivial,List.mem_cons_self⟩
    iapply bigSepM_impl $$ hp
    iintro !> %k %p %hk ⟨%a,ha,hp⟩
    iexists a
    iframe ha
    cases p with
    | PStack => iexact hp
    | PReg z =>
      simp only
      icases hp with ⟨%hz,%he,%hm⟩
      ipureintro
      exact ⟨hz,he,List.mem_cons_of_mem _ hm⟩
  rw [(ha v hv).resolve_left hne]
  iframe hv hs
  ipureintro
  refine ⟨list_subseteq_cons_l _ _ _ (List.mem_cons_of_mem _ hv) hsub,?_,?_⟩
  · exact fun u h => (ha u h).imp_left (List.mem_cons_of_mem _)
  exact uniqueInsert _ _ _ (by intro a r h; cases h; exact hu a) hi

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.allocate_places_correct]
theorem allocate_places_correct (s : CGState) (ns vars : List Ident) (s' : CGState) (p p' : List DeepAsmInstr)
    (r : Unit) (n : Ordinal.{u}) (e : RecExpr) (rs : GMap Ident Int) (h h' : HeapState)
    (hr : crun s (allocate_places ns vars) = CResult s' p (CSuccess r))
    (hsub : vars ⊆+ variable_registers)
    (hn : ∀ v ∈ vars, v ∉ s.s_saved_registers.map Prod.fst)
    (hu : ∀ v n, s.s_places !! n = some (PReg v) → v ∉ vars)
    (hd : ns.Nodup) (hf : ∀ x ∈ ns, s.s_places !! x = none)
    (hz : s.s_stacksize = s.s_saved_registers.length + (s_stack_places s.s_places).length) :
    ⊢ cr2a_places_inv s.s_stacksize s.s_places s.s_saved_registers ∅ rs -∗
      (∀ rs', ⌜s.s_places ⊆ s'.s_places⌝ -∗
        ⌜s.s_saved_registers ⊆ s'.s_saved_registers⌝ -∗
        ⌜map_list_included ns s'.s_places⌝ -∗
        ⌜s'.s_stacksize = s'.s_saved_registers.length + (s_stack_places s'.s_places).length⌝ -∗
        ⌜map_scramble [ι"PC",ι"R17"] rs rs'⌝ -∗
        cr2a_places_inv s'.s_stacksize s'.s_places s'.s_saved_registers ∅ rs' -∗
        sim n true p' e s' rs' h h') -∗
      sim n true (p ++ p') e s rs h h' := by
  induction ns generalizing s vars s' p r rs with
  | nil =>
    simp [allocate_places, Pure.pure] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rw [List.nil_append]
    iintro hp hc
    iapply hc $$ %rs %(fun _ _ h => h) %(fun _ h => h) %(map_list_included_nil _)
      %hz %(map_scramble_eq _ _) hp
  | cons x ns ih =>
    obtain ⟨hne,hd⟩ := List.nodup_cons.mp hd
    have hx := hf x List.mem_cons_self
    have next (pl : Place) : ∀ y ∈ ns, (<[x := pl]>s.s_places) !! y = none := by
      intro y hy
      rw [get?_insert_ne (show x ≠ y by rintro rfl; contradiction)]
      exact hf y (List.mem_cons_of_mem _ hy)
    iintro hp hc
    cases vars with
    | nil =>
      simp [allocate_places, Bind.bind, _root_.and_assoc] at hr
      obtain ⟨s₁, a, slot, ha, q, heq, rfl⟩ := hr
      simp only [List.append_assoc]
      iapply alloc_stack_correct_slot s s₁ a _ slot n true e rs h h' ha
      iintro %z %pc %w %he %hz' hz
      subst s₁ slot
      let st := {s with
        s_stacksize := s.s_stacksize + 1
        s_places := <[x := PStack s.s_stacksize]>s.s_places}
      have hlen : st.s_stacksize = st.s_saved_registers.length + (s_stack_places st.s_places).length := by
        dsimp only [st]
        rw [(s_stack_places_insert _ _ _ hx).length_eq]
        simp only [List.singleton_append,List.length_cons]
        omega
      iapply sim_mono_s _ _ _ _ _ st _ _ _
      iintro %lr %mem hi
      isplit
      · ipureintro; rfl
      isplitl [hi]
      · unfold cr2a_inv cr2a_regs_inv
        iexact hi
      iapply ih st [] s' q r _ heq hsub hn (fun _ _ _ h => nomatch h) hd (next _) hlen $$ [hp hz] [hc]
      · iapply addSpill s rs x z pc w hx $$ hp hz
      iintro %rs' %hm %hs %hn' %hz' %hr hp
      iapply hc $$ %rs' %_ %_ %_ %hz' %_ hp
      · exact PartialMap.subset_trans (subset_insert hx) hm
      · exact hs
      · refine map_list_included_cons _ _ _ ?_ hn'
        exact Option.isSome_of_eq_some (hm _ _ (get?_insert_eq rfl))
      · refine Trans.trans (r := map_scramble [ι"PC",ι"R17"]) ?_ hr
        rw [map_scramble_insert_r_in _ _ _ _ _ (by decide),
          map_scramble_insert_r_in _ _ _ _ _ (by decide)]
        exact map_scramble_eq _ _
    | cons v vars =>
      simp [allocate_places, Bind.bind, _root_.and_assoc] at hr
      obtain ⟨s₁, a, slot, ha, _, ⟨s₂, t, ⟨res, hw⟩, q, heq, rfl⟩, rfl⟩ := hr
      simp only [List.append_assoc]
      iapply alloc_stack_correct_slot s s₁ a _ slot n true e rs h h' ha
      iintro %z %pc %w %he %hz' hz
      subst s₁ slot
      obtain ⟨ys,hperm,hsub⟩ := (submseteq_cons_l _ _ _).mp hsub
      have hv := hperm.mem_iff.mpr List.mem_cons_self
      iapply write_stack_correct _ s₂ t _ v res true n _ _ z e h h' _ hw $$ hz
      iintro %he hz
      subst s₂
      have hdv : v ∉ vars := fun h => (List.nodup_cons.mp
        (hperm.nodup_iff.mp (by decide))).1 (hsub.subset h)
      have hvs : vars ⊆+ variable_registers :=
        .trans (.cons v hsub) (Submseteq.iff_subperm.mpr hperm.symm.subperm)
      let st := {s with
        s_stacksize := s.s_stacksize + 1
        s_places := <[x := PReg v]>s.s_places
        s_saved_registers := (v,s.s_stacksize) :: s.s_saved_registers}
      have hn' : ∀ u ∈ vars, u ∉ st.s_saved_registers.map Prod.fst := by
        intro u h
        rw [show st.s_saved_registers = _ :: _ from rfl,List.map_cons,List.mem_cons]
        exact fun h' => h'.elim (fun he => hdv ((show u = v from he) ▸ h)) (hn u (List.mem_cons_of_mem _ h))
      have hu' : ∀ u n, st.s_places !! n = some (PReg u) → u ∉ vars := by
        intro u k hk
        rcases get?_insert_some_iff.mp hk with ⟨_,he⟩ | ⟨_,hk⟩
        · cases he; exact hdv
        · exact fun h => hu u k hk (List.mem_cons_of_mem _ h)
      have hlen : st.s_stacksize = st.s_saved_registers.length + (s_stack_places st.s_places).length := by
        dsimp only [st]
        rw [(s_stack_places_insert _ _ _ hx).length_eq]
        simp only [List.nil_append,List.length_cons]
        omega
      have hreg := variableTouched v hv
      have h17 : ι"R17" ≠ v := fun e => (by decide : ι"R17" ∉ variable_registers) (e.symm ▸ hv)
      rw [lookup_total_insert_ne _ _ _ _ (Ne.symm hreg.2.2),
        lookup_total_insert_ne _ _ _ _ h17,lookup_total_insert_eq]
      iapply sim_mono_s _ _ _ _ _ st _ _ _
      iintro %lr %mem hi
      isplit
      · ipureintro; rfl
      isplitl [hi]
      · unfold cr2a_inv cr2a_regs_inv
        iexact hi
      iapply ih st vars s' q r _ heq hvs hn' hu' hd (next _) hlen $$ [hp hz] [hc]
      · iapply cr2a_places_inv_mono_rs (<[ι"PC" := pc]>(<[ι"R17" := w]>rs)) _ _ _ _ _
          ((map_preserved_insert_r_not_in _ _ _ _ _ (by decide)).mpr (map_preserved_eq _ _))
        iapply addRegister s rs x v pc w hx hv (hn v List.mem_cons_self)
          (fun u hk => hu v u hk List.mem_cons_self) $$ hp hz
      iintro %rs' %hm %hs %hn' %hz' %hr hp
      iapply sim_mono_b _ true _ _ _ _ _ _
      iapply hc $$ %rs' %_ %_ %_ %hz' %_ hp
      · exact PartialMap.subset_trans (subset_insert hx) hm
      · exact fun _ h => hs (List.mem_cons_of_mem _ h)
      · refine map_list_included_cons _ _ _ ?_ hn'
        exact Option.isSome_of_eq_some (hm _ _ (get?_insert_eq rfl))
      · refine Trans.trans (r := map_scramble [ι"PC",ι"R17"]) ?_ hr
        rw [map_scramble_insert_r_in _ _ _ _ _ (by decide),
          map_scramble_insert_r_in _ _ _ _ _ (by decide),
          map_scramble_insert_r_in _ _ _ _ _ (by decide)]
        exact map_scramble_eq _ _

end Allocation

section Init

omit pf in
private theorem absentZip (x : Ident) (xs : List Ident) (vs : List RecVal) (hx : x ∉ xs) :
    (ofList (xs.zip vs) : GMap Ident RecVal) !! x = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro w hw
  obtain ⟨_,h⟩ := (list_to_map_lookup_is_Some (M := GMap Ident) _ _).mp ⟨w,hw⟩
  exact hx (List.of_mem_zip h).1

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.initialize_args_correct]
theorem initialize_args_correct (s : CGState) (xs : List Ident) (s' : CGState) (p p' : List DeepAsmInstr) (r : Unit) (n : Ordinal.{u})
    (e : RecExpr) (rs : GMap Ident Int) (vs : List RecVal) (vm : GMap Ident RecVal) (h h' : HeapState) (sz : Nat)
    (hr : crun s (initialize_args xs) = CResult s' p (CSuccess r))
    (he : xs.length = vs.length) (hd : xs.Nodup) :
    ⊢ r2a_args 0 vs rs -∗ cr2a_places_inv sz s.s_places s.s_saved_registers vm rs -∗
      (∀ rs', ⌜s' = s⌝ -∗ ⌜map_scramble (ι"PC" :: variable_registers) rs rs'⌝ -∗
        cr2a_places_inv sz s'.s_places s'.s_saved_registers (ofList (xs.zip vs) ∪ₘ vm) rs' -∗
        sim n true p' e s' rs' h h') -∗
      sim n true (p ++ p') e s rs h h' := by
  unfold initialize_args at hr
  generalize (0 : Nat) = j at hr ⊢
  induction xs generalizing vs vm s s' p rs j with
  | nil =>
    cases vs with
    | cons => cases he
    | nil =>
      simp [cmap, Bind.bind, Pure.pure, _root_.and_assoc] at hr
      obtain ⟨rfl, rfl⟩ := hr
      iintro - hp hc
      simp only [List.nil_append,List.zip_nil_left,ofList,List.foldr_nil,map_empty_union]
      iapply hc $$ %rs %trivial %(map_scramble_eq _ _) hp
  | cons x xs ih =>
    obtain _|⟨v,vs⟩ := vs
    · cases he
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp hd
    rw [cmap] at hr
    simp [Bind.bind, Pure.pure, _root_.and_assoc] at hr
    obtain ⟨_, s₁, t, res, ⟨arg, hg, hw⟩, q, ⟨_, _, vals, heq, rfl, rfl, rfl⟩, rfl⟩ := hr
    rw [(r2a_args_cons _ _ _ _ _ hg).to_eq]
    iintro ⟨hv,ha⟩ hp hc
    simp only [List.append_assoc]
    iapply write_var_correct v s s₁ t _ arg res true n rs x _ e vm h h' sz hw rfl $$ hp hv
    iintro %rs₁ %hs %hm hp
    subst s₁
    iapply ih s s' q rs₁ vs (<[x := v]>vm) (Nat.succ.inj he) hd (j+1) _ $$ [ha] hp
    · apply (cbind_success _ _ _ _ _ _).mpr
      exact ⟨_,_,_,_,heq,(cret_success _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩,
        (List.append_nil q).symm⟩
    · iapply r2a_args_mono _ _ _ _ _ $$ ha
      apply map_scramble_preserved _ _ _ _ hm
      intro z hz hz'
      have hz' := elem_of_drop z _ args_registers hz'
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (by decide : ι"PC" ∉ args_registers) hz'
      exact (List.nodup_append.mp NoDup_touched_registers).2.2 _
        ((by decide : args_registers ⊆ tmp_registers) hz') _
        ((by decide : variable_registers ⊆ saved_registers) hz) rfl
    iintro %rs₂ %hs %hm' hp
    iapply hc $$ %rs₂ %hs %(Trans.trans hm hm')
    rw [List.zip_cons_cons,ofList_cons,← insert_union_l,
      ← insert_union_r _ _ _ _ (absentZip x xs vs hx)]
    iexact hp

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.initialize_statics_correct]
theorem initialize_statics_correct (s : CGState) (base : Int) (statics : List (Ident × Int))
    (provs : List Prov) (s' : CGState) (p p' : List DeepAsmInstr) (r : Unit) (n : Ordinal.{u})
    (e : RecExpr) (rs : GMap Ident Int) (vm : GMap Ident RecVal) (h h' : HeapState) (sz : Nat)
    (hr : crun s (initialize_statics base statics) = CResult s' p (CSuccess r))
    (he : provs.length = statics.length) :
    ⊢ ([∗list] i ↦ a ∈ provs, r2a_shared a (base + statics_offset statics i)) -∗
      cr2a_places_inv sz s.s_places s.s_saved_registers vm rs -∗
      (∀ rs', ⌜s' = s⌝ -∗ ⌜map_scramble (ι"R0" :: ι"PC" :: variable_registers) rs rs'⌝ -∗
        cr2a_places_inv sz s'.s_places s'.s_saved_registers
          (ofList ((statics.map Prod.fst).zip
            (List.zipWith ValLoc (provs.map (fun p => (p,0))) ((statics.map Prod.snd).map (fun _ => ())))) ∪ₘ vm) rs' -∗
        sim n true p' e s' rs' h h') -∗
      sim n true (p ++ p') e s rs h h' := by
  induction statics generalizing base provs p p' s' r with
  | nil =>
    simp [initialize_statics, Pure.pure] at hr
    obtain ⟨rfl, rfl⟩ := hr
    iintro - hp hc
    simp only [List.nil_append,List.map_nil,List.zip_nil_left,ofList,List.foldr_nil,map_empty_union]
    iapply hc $$ %rs %trivial %(map_scramble_eq _ _) hp
  | cons sv statics ih =>
    obtain _|⟨prov,provs⟩ := provs
    · cases he
    simp [initialize_statics, Bind.bind, _root_.and_assoc] at hr
    obtain ⟨s₁, q, ⟨res, heq⟩, _, ⟨t, hw, rfl⟩, rfl⟩ := hr
    have hoff (i : Nat) : statics_offset (sv::statics) (i+1) =
        sv.2 + statics_offset statics i := rfl
    simp only [bigSepL_cons.to_eq, List.append_assoc, hoff,
      show statics_offset (sv::statics) 0 = 0 from rfl, Int.add_zero, ← Int.add_assoc]
    iintro ⟨hprov,hprovs⟩ hp hc
    iapply ih (base + sv.2) provs s₁ q _ res heq (Nat.succ.inj he) $$ hprovs hp
    iintro %rs₁ %hs %hm hp
    subst s₁
    rw [List.cons_append]
    iapply sim_Amov ι"R0" (ImmediateOp base) _ _ _ _ _ _ _ _ (by decide)
    rw [op_lookup]
    iapply write_var_correct (ValLoc (prov,0) ()) _ s' t p' ι"R0" r _ _ _ sv.1 base
      _ _ _ _ sz hw (by rw [lookup_total_insert_ne _ _ _ _ (by decide),
        lookup_total_insert_eq]) $$ [hp] [hprov]
    · iapply cr2a_places_inv_mono_rs _ _ _ _ _ sz (tmpPreserved _ ι"R0" _ _ (by decide)) $$ hp
    · simp only [r2a_val_rel]
      iexists base
      rw [Int.add_zero]
      iframe
      ipureintro
      rfl
    iintro %rs₂ %hs %hm' hp
    iapply hc $$ %rs₂ %hs %_
    · rw [map_scramble_insert_l_in _ _ _ _ _ (by simp),
        map_scramble_insert_l_not_in _ _ _ _ _ (by decide)] at hm'
      exact Trans.trans hm hm'.2
    subst s'
    simp only [List.map_cons,List.zipWith_cons_cons,List.zip_cons_cons,ofList_cons,← insert_union_l]
    iexact hp

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.initialize_locals_correct_inv]
theorem initialize_locals_correct_inv (K : List ExprEctx) (s : CGState) (vars : List (Ident × Int))
    (s' : CGState) (p p' : List DeepAsmInstr) (r : Unit) (n : Ordinal.{u})
    (e : RecExpr) (rs : GMap Ident Int) (vm : GMap Ident RecVal)
    (h h' : HeapState) (ls : List Loc) (e' : RecExpr) (ssz : Nat) [hf : RecExprFill e' K e]
    (hr : crun s (initialize_locals vars) = CResult s' p (CSuccess r))
    (hd : (vars.map Prod.fst).Nodup)
    (ha : heap_alloc_list (vars.map Prod.snd) ls h' h)
    (hpos : ∀ z ∈ vars.map Prod.snd, 0 < z) :
    ⊢ cr2a_places_inv ssz s.s_places s.s_saved_registers vm rs -∗
      (∀ rs' (adrs : List Int),
        ⌜s' = {s with s_stacksize := s.s_stacksize + sum_list_with Int.toNat (vars.map Prod.snd)}⌝ -∗
        ⌜ls.length = vars.length⌝ -∗ ⌜∀ l ∈ ls, l.2 = 0⌝ -∗
        ⌜List.Forall₂ (fun a k => pf_sp - (s'.s_stacksize : Int) ≤ a ∧ a + k ≤ pf_sp)
          adrs (vars.map Prod.snd)⌝ -∗
        ([∗list] _j ↦ l;a ∈ ls;adrs, r2a_shared l.1 a) -∗
        cr2a_places_inv ssz s'.s_places s'.s_saved_registers
          (ofList ((vars.map Prod.fst).zip (List.zipWith ValLoc ls ((vars.map Prod.snd).map (fun _ => ())))) ∪ₘ vm) rs' -∗
        sim n true p' (expr_fill K e) s' rs' h h) -∗
      sim n true (p ++ p') e' s rs h h' := by
  rw [hf.rec_expr_fill_proof]
  cases r
  induction vars generalizing ls s s' p h' rs vm with
  | nil =>
    obtain ⟨rfl,rfl⟩ := ha
    simp [initialize_locals, cmap, Bind.bind, Pure.pure, _root_.and_assoc] at hr
    obtain ⟨rfl, rfl⟩ := hr
    iintro hp hc
    simp only [List.nil_append,List.map_nil,List.zip_nil_left,
      ofList,List.foldr_nil,map_empty_union,sum_list_with,Nat.add_zero]
    iapply hc $$ %rs %([] : List Int) %trivial %rfl %(by simp) %(.nil) [] hp
    rw [bigSepL2_nil.to_eq]
    itrivial
  | cons x vars ih =>
    rcases x with ⟨v,sz⟩
    obtain ⟨l,ls,rfl,hl,ha⟩ := ha
    obtain ⟨hv,hd⟩ := List.nodup_cons.mp hd
    have hz := hpos sz List.mem_cons_self
    have hpos' : ∀ k ∈ vars.map Prod.snd, 0 < k := fun k hk => hpos k (List.mem_cons_of_mem _ hk)
    unfold initialize_locals at hr
    rw [cmap] at hr
    simp [Bind.bind, Pure.pure, _root_.and_assoc] at hr
    obtain ⟨hab, _, s₃, _, res, hinit, q, ⟨_, _, vals, heq, rfl, rfl, rfl⟩, rfl⟩ := hr
    obtain ⟨s₁, a, offset, hall, _, ⟨_, hwrite, rfl⟩, rfl⟩ := hinit
    obtain ⟨s₂, t, ⟨res', hcl⟩, y, hw, rfl⟩ := hwrite
    dsimp only at ha hv
    iintro hp hc
    simp only [List.append_assoc, List.cons_append]
    iapply sim_get_sp
    iintro %hsp
    rw [ite_eq_left hab] at hsp
    iapply alloc_stack_correct _ _ a _ offset _ _ _ _ _ _ sz.toNat hall (by omega)
    iintro %pc %z %hs %ho hm
    subst s₁ offset
    rw [Int.toNat_of_nonneg (Int.le_of_lt hz)]
    iapply sim_Aadd ι"R0" ι"SP" _ _ _ _ _ _ _ _ _ (by decide)
    simp (disch := decide) only [lookup_total_insert_ne,lookup_total_insert_eq,op_lookup,hsp]
    let addr := pf_sp - (s.s_stacksize : Int) - sz
    iapply clear_mem_correct _ s₂ t _ ι"R0" res' n _ _ _ _ sz addr hcl
      (by rw [lookup_total_insert_ne _ _ _ _ (by decide),
        lookup_total_insert_eq]; unfold addr; omega) (by decide) $$ hm
    iintro %rs₁ %hs %hm ha
    subst s₂
    iapply sim_alloc_shared n true _ _ _ _ h h' sz l addr hl $$ ha
    iintro #hl
    have hval : rs₁ !!! ι"R0" = addr := by
      unfold map_scramble at hm
      rw [← hm _ (by decide),lookup_total_insert_ne _ _ _ _ (by decide),lookup_total_insert_eq]
      unfold addr
      omega
    iapply write_var_correct (ValLoc l ()) _ s₃ y _ ι"R0" res true n rs₁ v addr
      _ vm _ _ ssz hw hval $$ [hp] []
    · iapply cr2a_places_inv_mono_rs rs _ _ _ _ _ _ $$ hp
      refine Trans.trans (show map_preserved variable_registers rs _ from ?_)
        (map_scramble_preserved _ variable_registers _ _ hm ?_)
      · simp (disch := decide) only [map_preserved_insert_r_not_in,map_preserved_eq']
      · intro r h hh
        simp only [List.mem_cons,List.not_mem_nil,_root_.or_false] at h
        rcases h with rfl | rfl <;> exact (by decide : _ ∉ variable_registers) hh
    · rw [r2a_val_rel]
      iexists addr
      iframe hl
      ipureintro
      rw [hl.2.1,Int.add_zero]
    iintro %rs₂ %hs %hm' hp
    subst s₃
    iapply ih _ s' q rs₂ (<[v := ValLoc l ()]>vm) _ ls hd ha hpos' _ $$ hp
    · unfold initialize_locals
      apply (cbind_success _ _ _ _ _ _).mpr
      refine ⟨_,q,vals,_,?_,(cret_success _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩,(List.append_nil q).symm⟩
      rw [cmap_S]
      exact heq
    iintro %rs' %adrs %hs %hlen %hoff %hb hs hp
    subst s'
    iapply hc $$ %rs' %(addr::adrs) %_ %_ %_ %_ [hs] [hp]
    · simp only [List.map_cons,sum_list_with,Nat.add_assoc]
    · exact congrArg Nat.succ hlen
    · intro l' h
      rcases List.mem_cons.mp h with rfl | h
      · exact hl.2.1
      exact hoff _ h
    · refine .cons ?_ (List.Forall₂.imp (fun h => h) hb)
      dsimp only [addr]
      omega
    · rw [bigSepL2_cons.to_eq]
      iframe hl hs
    · simp only [List.map_cons,List.zipWith_cons_cons,List.zip_cons_cons,ofList_cons,
        ← insert_union_l,← insert_union_r _ _ _ _ (absentZip v _ _ hv)]
      iexact hp

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.initialize_locals_correct]
theorem initialize_locals_correct (s : CGState) (vars : List (Ident × Int))
    (s' : CGState) (p p' : List DeepAsmInstr) (r : Unit) (n : Ordinal.{u})
    (e : RecExpr) (rs : GMap Ident Int) (vm : GMap Ident RecVal)
    (h : HeapState) (K : List ExprEctx) (ssz : Nat)
    (hr : crun s (initialize_locals vars) = CResult s' p (CSuccess r))
    (hd : (vars.map Prod.fst).Nodup) :
    ⊢ cr2a_places_inv ssz s.s_places s.s_saved_registers vm rs -∗
      (∀ rs' (ls : List Loc) (adrs : List Int) h',
        ⌜s' = {s with s_stacksize := s.s_stacksize + sum_list_with Int.toNat (vars.map Prod.snd)}⌝ -∗
        ⌜ls.length = vars.length⌝ -∗ ⌜∀ l ∈ ls, l.2 = 0⌝ -∗
        ⌜List.Forall₂ (fun a k => pf_sp - (s'.s_stacksize : Int) ≤ a ∧ a + k ≤ pf_sp)
          adrs (vars.map Prod.snd)⌝ -∗
        ([∗list] _j ↦ l;a ∈ ls;adrs, r2a_shared l.1 a) -∗
        cr2a_places_inv ssz s'.s_places s'.s_saved_registers
          (ofList ((vars.map Prod.fst).zip (List.zipWith ValLoc ls ((vars.map Prod.snd).map (fun _ => ())))) ∪ₘ vm) rs' -∗
        sim n true p' (expr_fill K (FreeA (ls.zip (vars.map Prod.snd))
          (subst_l (vars.map Prod.fst) (List.zipWith ValLoc ls ((vars.map Prod.snd).map (fun _ => ()))) e))) s' rs' h' h') -∗
      sim n true (p ++ p') (expr_fill K (AllocA vars e)) s rs h h := by
  iintro hp hc
  ieval (unfold sim)
  iintro %mem %lr %rf %hins hrf hf hi
  iSatStop hs
  tstep_s
  let sizes := vars.map Prod.snd
  let ls := heap_fresh_list sizes ∅ h
  obtain ⟨h',ha⟩ := heap_alloc_list_fresh sizes ∅ h
  refine ⟨ls,sizes.map (fun _ => ()),h',(),ha,label_state_alloc_list_default _ _,?_⟩
  intro hpos
  rw [List.nil_append]
  iSatStart hs
  let body := subst_l (vars.map Prod.fst) (List.zipWith ValLoc ls (sizes.map (fun _ => ()))) e
  ihave hsim := initialize_locals_correct_inv _ s vars s' p p' r n body rs vm h' h ls
    (expr_fill K (FreeA (ls.zip sizes) body)) ssz hr hd ha hpos $$ hp [hc]
  · iintro %rs' %adrs %he %hl %ho %hb ha hp
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item,body,sizes]
    iapply hc $$ %rs' %ls %adrs %h' %he %hl %ho %hb ha hp
  iunfold sim at hsim
  iapply hsim $$ %mem %lr %rf %hins hrf hf hi

end Init

section Arguments

omit pf in
private theorem argWrites (m : Nat) (r : Ident) (pc av : Int) (rs rs' : GMap Ident Int)
    (hr : args_registers[m]? = some r)
    (hp : map_preserved (ι"R9" :: args_registers.take (m + 1))
      (<[ι"PC" := pc]>(<[r := av]>rs)) rs') :
    map_preserved (ι"R9" :: args_registers.take m) rs rs' ∧ rs' !!! r = av := by
  obtain ⟨hm,he⟩ := List.getElem?_eq_some_iff.mp hr
  have htake : args_registers.take (m+1) = args_registers.take m ++ [r] :=
    (List.take_append_getElem hm).symm.trans (by rw [he])
  rw [htake] at hp
  obtain ⟨h9,hp⟩ := (map_preserved_app [ι"R9"] _ _ _).mp hp
  obtain ⟨hp₁,hp₂⟩ := (map_preserved_app _ _ _ _).mp hp
  have harg := List.mem_of_getElem? hr
  have hpc : ι"PC" ∉ args_registers := by decide
  have hne : ι"PC" ≠ r := fun h => hpc (h.symm ▸ harg)
  constructor
  · apply (map_preserved_app [ι"R9"] _ _ _).mpr
    constructor
    · refine Trans.trans (r := map_preserved [ι"R9"]) ?_ h9
      have hr9 : r ∉ [ι"R9"] := by
        intro h
        have he := List.mem_singleton.mp h
        exact (by decide : ι"R9" ∉ args_registers) (he ▸ harg)
      rw [map_preserved_insert_r_not_in _ _ _ _ _ (by decide),
        map_preserved_insert_r_not_in _ _ _ _ _ hr9]
      exact map_preserved_eq _ _
    · refine Trans.trans (r := map_preserved (args_registers.take m)) ?_ hp₁
      have hn : r ∉ args_registers.take m := by
        have hnd := (by decide : args_registers.Nodup).sublist (List.take_sublist (m+1) _)
        rw [htake] at hnd
        exact fun h => (List.nodup_append.mp hnd).2.2 r h r List.mem_cons_self rfl
      rw [map_preserved_insert_r_not_in _ _ _ _ _ (fun h => hpc (List.mem_of_mem_take h)),
        map_preserved_insert_r_not_in _ _ _ _ _ hn]
      exact map_preserved_eq _ _
  rw [← map_preserved_elem_of_eq _ _ _ _ List.mem_cons_self hp₂,
    lookup_total_insert_ne _ _ _ _ hne,lookup_total_insert_eq]

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.translate_args_correct]
theorem translate_args_correct (vs₁ : List RecVal) (s s' : CGState) (p p' : List DeepAsmInstr)
    (n : Ordinal.{u}) (rs : GMap Ident Int) (vs : List VarVal) (vm : GMap Ident RecVal) (res : Unit) (m : Nat)
    (K : List ExprEctx) (f : RecVal) (h : HeapState)
    (hr : crun s (translate_args m vs) = CResult s' p (CSuccess res)) :
    ⊢ cr2a_places_inv s.s_stacksize s.s_places s.s_saved_registers vm rs -∗
      (∀ rs' (vs' : List RecVal), ⌜s' = s⌝ -∗
        ⌜map_preserved (ι"R9" :: args_registers.take m) rs rs'⌝ -∗
        r2a_args m vs' rs' -∗ cr2a_places_inv s.s_stacksize s.s_places s.s_saved_registers vm rs' -∗
        sim n true p' (expr_fill K (Call (Val f) ((vs₁ ++ vs').map Val))) s' rs' h h) -∗
      sim n true (p ++ p') (expr_fill K (Call (Val f)
        (vs₁.map Val ++ (vs.map var_val_to_expr).map (subst_map vm)))) s rs h h := by
  cases res
  induction vs generalizing m s s' p p' rs vs₁ with
  | nil =>
    simp [translate_args, cmap, Bind.bind, Pure.pure, _root_.and_assoc] at hr
    obtain ⟨rfl, rfl⟩ := hr
    iintro hp hc
    simp only [List.nil_append,List.map_nil,List.append_nil]
    ihave hc := hc $$ %rs %([] : List RecVal) %trivial %(map_preserved_eq _ _) [] hp
    · rw [(r2a_args_nil _ _).to_eq]
      itrivial
    rw [List.append_nil]
    iexact hc
  | cons v vs ih =>
    unfold translate_args at hr
    rw [cmap] at hr
    simp [Bind.bind, Pure.pure, _root_.and_assoc] at hr
    obtain ⟨_, s₁, t, res, ⟨arg, hg, hw⟩, q, ⟨_, _, vals, heq, rfl, rfl, rfl⟩, rfl⟩ := hr
    iintro hp hc
    simp only [List.append_assoc, List.map_cons]
    have harg := List.mem_of_getElem? hg
    have ht : arg ∈ tmp_registers ∧ arg ≠ ι"PC" :=
      ⟨(by decide : args_registers ⊆ tmp_registers) harg,
        fun h => (by decide : ι"PC" ∉ args_registers) (h ▸ harg)⟩
    iapply @read_var_val_correct _ v
      (expr_fill K (Call (Val f) (vs₁.map Val ++ subst_map vm (var_val_to_expr v) ::
        (vs.map var_val_to_expr).map (subst_map vm)))) s s₁ t _ n arg rs s.s_stacksize vm res h h
      _ (rec_expr_fill_expr_fill _ K
        [CallCtx f vs₁ ((vs.map var_val_to_expr).map (subst_map vm))] _ (he := ⟨rfl⟩))
      hw ht $$ hp
    iintro %pc %av %v' %hs hv hp
    subst s₁
    have happ (l : List RecExpr) : vs₁.map Val ++ Val v' :: l = (vs₁ ++ [v']).map Val ++ l := by
      simp
    simp only [List.cons_append,List.nil_append,expr_fill_cons,expr_fill_item,happ]
    iapply ih (vs₁ ++ [v']) s s' q p' _ (m+1) _ $$ hp
    · unfold translate_args
      apply (cbind_success _ _ _ _ _ _).mpr
      exact ⟨_,_,_,_,heq,(cret_success _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩,(List.append_nil q).symm⟩
    iintro %rs' %vs' %hs %hm ha hp
    obtain ⟨hpre,he⟩ := argWrites m arg pc av rs rs' hg hm
    rw [List.append_assoc,List.singleton_append]
    iapply hc $$ %rs' %(v'::vs') %hs %hpre [hv ha] hp
    rw [(r2a_args_cons _ _ _ _ _ hg).to_eq,he]
    iframe

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.call_correct]
def call_correct (n : Ordinal.{u}) (s : CGState) (K : List ExprEctx) (INV : UPred rec_to_asmUR) : Prop :=
  ∀ (rs : GMap Ident Int) (vs : List RecVal) (vm : GMap Ident RecVal) (p' : List DeepAsmInstr)
    (f : RecVal) (K' : List ExprEctx) (h : HeapState),
    ⊢ r2a_val_rel f (rs !!! ι"R9") -∗ r2a_args 0 vs rs -∗
      cr2a_places_inv s.s_stacksize s.s_places s.s_saved_registers vm rs -∗ INV -∗
      (∀ rs' av v h', ⌜rs' !!! ι"R0" = av⌝ -∗ r2a_val_rel v av -∗
        cr2a_places_inv s.s_stacksize s.s_places s.s_saved_registers vm rs' -∗
        sim n true p' (expr_fill (K' ++ K) (Val v)) s rs' h' h') -∗
      sim n true (Abranch_link true ι"R9" :: p')
        (expr_fill (K' ++ K) (Call (Val f) (vs.map Val))) s rs h h

end Arguments

section Operations

private def OpCorrect (e : LExprOp) : Prop :=
  ∀ (s s' : CGState) (p p' : List DeepAsmInstr) (n : Ordinal.{u}) (rs : GMap Ident Int) (vs : GMap Ident RecVal) (res : Unit) (h : HeapState)
    (K K' : List ExprEctx) (INV : UPred rec_to_asmUR),
    crun s (translate_lexpr_op e) = CResult s' p (CSuccess res) →
    call_correct n s K INV → K <:+ K' →
    ⊢ INV -∗ cr2a_places_inv s.s_stacksize s.s_places s.s_saved_registers vs rs -∗
      (∀ rs' av v h', ⌜rs' !!! ι"R0" = av⌝ -∗ ⌜s' = s⌝ -∗ r2a_val_rel v av -∗
        cr2a_places_inv s.s_stacksize s.s_places s.s_saved_registers vs rs' -∗
        sim n true p' (expr_fill K' (Val v)) s' rs' h' h') -∗
      sim n true (p ++ p') (expr_fill K' (subst_map vs (lexpr_op_to_expr e))) s rs h h

private theorem opValue (v : VarVal) : OpCorrect.{u} (LVarVal v) := by
  intro s s' p p' n rs vs res h K K' INV hr hcall hk
  rw [translate_lexpr_op] at hr
  iintro hi hp hc
  rw [lexpr_op_to_expr]
  iapply read_var_val_correct v (expr_fill K' (subst_map vs (var_val_to_expr v)))
    s s' p p' n ι"R0" rs s.s_stacksize vs res h h _ hr (by decide) $$ hp
  iintro %pc %av %w %hs hv hp
  rw [List.nil_append]
  iapply hc $$ %_ %av %w %h %_ %hs hv hp
  rw [lookup_total_insert_ne _ _ _ _ (by decide),lookup_total_insert_eq]

private theorem opCall (v : VarVal) (args : List VarVal) : OpCorrect.{u} (LCall v args) := by
  intro s s' p p' n rs vs res h K K' INV hr hcall hk
  rw [translate_lexpr_op] at hr
  iintro hi hp hc
  obtain ⟨Ks,rfl⟩ := hk
  simp [Bind.bind, _root_.and_assoc] at hr
  obtain ⟨s₁, q, ⟨res₁, hf⟩, _, ⟨s₂, t, ⟨res₂, ha⟩, he, rfl⟩, rfl⟩ := hr
  subst s'
  simp only [List.append_assoc,List.singleton_append,lexpr_op_to_expr,subst_map,subst_map_mapArgs]
  let tail := (args.map var_val_to_expr).map (subst_map vs)
  iapply read_var_val_correct v
    (expr_fill (Ks ++ K) (Call (subst_map vs (var_val_to_expr v)) tail)) s s₁ q _ n ι"R9" rs
    s.s_stacksize vs res₁ h h _ hf (by decide) $$ hp
  iintro %pc %av %f %hs hf hp
  subst s₁
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
  ihave ht := translate_args_correct [] s s₂ t (Abranch_link true ι"R9" :: p') n _ args vs
    res₂ 0 (Ks ++ K) f h ha $$ hp [hi hf hc]
  · iintro %rs' %vs' %hs %hm ha hp
    subst s₂
    simp only [List.nil_append]
    iapply hcall rs' vs' vs p' f Ks h $$ [hf] ha hp hi
    · rw [← map_preserved_elem_of_eq _ _ _ _ List.mem_cons_self hm,
        lookup_total_insert_ne _ _ _ _ (by decide),lookup_total_insert_eq]
      iexact hf
    iintro %rs'' %av' %w %h' %he
    iapply hc $$ %rs'' %av' %w %h' %he %trivial
  simp only [List.map_nil,List.nil_append]
  iexact ht

private def binReg (op : RecBinOp) (a b : Int) : Int :=
  match op with
  | AddOp | OffsetOp => a + b
  | EqOp => bool_to_Z (decide (a = b))
  | LeOp => bool_to_Z (decide (a ≤ b))
  | LtOp => bool_to_Z (decide (a < b))

private def binInstr : RecBinOp → DeepAsmInstr
  | AddOp | OffsetOp => Aadd ι"R0" ι"R1" ι"R2"
  | EqOp => Aseq ι"R0" ι"R1" ι"R2"
  | LeOp => Asle ι"R0" ι"R1" ι"R2"
  | LtOp => Aslt ι"R0" ι"R1" ι"R2"

omit pf in
private theorem binValue (op : RecBinOp) (u v w : RecVal) (a b : Int)
    (he : eval_binop op u v = some w) :
    ⊢ r2a_val_rel u a -∗ r2a_val_rel v b -∗ r2a_val_rel w (binReg op a b) := by
  cases op <;> cases u <;> cases v <;>
    simp [eval_binop,val_to_Z,val_to_loc,val_to_label,val_to_bool] at he <;>
    subst w <;> simp only [binReg,r2a_val_rel]
  · iintro %ha %hb; ipureintro; rw [ha,hb]
  · iintro ⟨%z,%ha,hl⟩ %hb
    iexists z
    simp only [offset_loc]
    iframe
    ipureintro
    omega
  · iintro %ha %hb; ipureintro; rw [ha,hb]
  · rename_i x y
    iintro %ha %hb
    ipureintro
    rw [ha,hb]
    cases x <;> cases y <;> rfl
  · iintro %ha %hb; ipureintro; rw [ha,hb]
  · iintro %ha %hb; ipureintro; rw [ha,hb]

private theorem opBinary (u : VarVal) (op : RecBinOp) (v : VarVal) :
    OpCorrect.{u} (LBinOp u op v) := by
  intro s s' p p' n rs vs res h K K' INV hr hcall hk
  have eq : translate_lexpr_op (LBinOp u op v) =
      (do read_var_val ι"R1" u; read_var_val ι"R2" v; cappend [binInstr op]) := by
    cases op <;> rfl
  rw [eq] at hr
  iintro hi hp hc
  simp [Bind.bind, _root_.and_assoc] at hr
  obtain ⟨s₁, q, ⟨res₁, hr₁⟩, _, ⟨s₂, t, ⟨res₂, hr₂⟩, he, rfl⟩, rfl⟩ := hr
  subst s'
  simp only [List.append_assoc,List.singleton_append,lexpr_op_to_expr,subst_map]
  let e₁ := subst_map vs (var_val_to_expr u)
  let e₂ := subst_map vs (var_val_to_expr v)
  iapply read_var_val_correct u (expr_fill K' (BinOp e₁ op e₂)) s s₁ q _ n ι"R1" rs
    s.s_stacksize vs res₁ h h _ hr₁ (by decide) $$ hp
  iintro %pc₁ %a %x %hs hx hp
  subst s₁
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
  let rs₁ := <[ι"PC" := pc₁]>(<[ι"R1" := a]>rs)
  iapply read_var_val_correct v (expr_fill K' (BinOp (Val x) op e₂)) s s₂ t _ n ι"R2" rs₁
    s.s_stacksize vs res₂ h h _ hr₂ (by decide) $$ hp
  iintro %pc₂ %b %y %hs #hy hp
  subst s₂
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
  ieval (unfold sim)
  iintro %mem %lr %rf %hins hrf hf hi'
  iSatStop hs
  tstep_s
  intro w he
  rw [List.nil_append]
  iSatStart hs
  let rs₂ := <[ι"PC" := pc₂]>(<[ι"R2" := b]>rs₁)
  let F := fun regs : GMap Ident Int => binReg op (regs !!! ι"R1") (regs !!! ι"R2")
  have hd : deep_to_asm_instr (binInstr op) =
      [WriteReg ι"R0" F,WriteReg ι"PC" (fun m => m !!! ι"PC" + 1)] := by
    cases op <;> rfl
  have hF : F rs₂ = binReg op a b := by
    simp (disch := decide) only [F,rs₂,rs₁,lookup_total_insert_ne,lookup_total_insert_eq]
  ihave hs := simWriteReg ι"R0" F (binInstr op) n true p' (expr_fill K' (Val w)) rs₂ s h h hd
    (by decide) $$ [hx hy hp hc]
  · ihave ha := binValue op x y w a b he $$ hx hy
    rw [hF]
    iapply to_sim
    iapply hc $$ %_ %(binReg op a b) %w %h %_ %trivial ha
    · rw [lookup_total_insert_ne _ _ _ _ (by decide),lookup_total_insert_eq]
    iapply cr2a_places_inv_mono_rs _ _ _ _ _ _ (tmpPreserved _ ι"R0" _ _ (by decide)) $$ hp
  iunfold sim at hs
  iapply hs $$ %mem %lr %rf %hins hrf hf hi'

private theorem opLoad (v : VarVal) : OpCorrect.{u} (LLoad v) := by
  intro s s' p p' n rs vs res h K K' INV hr hcall hk
  rw [translate_lexpr_op] at hr
  iintro hi hp hc
  simp [Bind.bind, _root_.and_assoc] at hr
  obtain ⟨_, q, ⟨res₁, hr₁⟩, rfl, rfl⟩ := hr
  simp only [List.append_assoc,List.singleton_append,lexpr_op_to_expr,subst_map]
  iapply read_var_val_correct v (expr_fill K' (Load (subst_map vs (var_val_to_expr v))))
    s s' q _ n ι"R1" rs s.s_stacksize vs res₁ h h _ hr₁ (by decide) $$ hp
  iintro %pc %a %x %hs hx hp
  subst s'
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
  ieval (unfold sim)
  iintro %mem %lr %rf %hins hrf hf hi'
  iSatStop hs
  tstep_s
  rintro l ⟨⟩ w rfl hlook
  rw [List.nil_append]
  tstep_i
  rintro _ rfl
  obtain ⟨hcode,hrest⟩ := deep_to_asm_instrs_cons_inv _ _ _ _ hins
  rw [hcode,deep_to_asm_instr]
  iSatStart hs
  ieval (simp only [r2a_val_rel]) at hx
  icases hx with ⟨%z,%he,hl⟩
  subst a
  iunfold cr2a_inv at hi'
  icases hi' with ⟨%ssz,hm,hh,hreg⟩
  ihave ⟨%av,%hmem,#hw⟩ := r2a_heap_lookup_shared h l w z mem _ ssz hlook $$ hh hm hl
  iSatStop hs
  tstep_i
  simp (disch := decide) only [lookup_total_insert_ne,lookup_total_insert_eq,Int.add_zero]
  refine ⟨some av,hmem,?_⟩
  tstep_i
  simp (disch := decide) only [lookup_total_insert_ne,lookup_total_insert_eq,option_trace,Bool.true_or]
  iSatStart hs
  ihave hs := hc $$ %(<[ι"PC" := pc + 1]>(<[ι"R0" := av]>(<[ι"PC" := pc]>(<[ι"R1" := z + l.2]>rs))))
    %av %w %h %_ %trivial hw [hp]
  · rw [lookup_total_insert_ne _ _ _ _ (by decide),lookup_total_insert_eq]
  · iapply cr2a_places_inv_mono_rs _ _ _ _ _ _ (tmpPreserved _ ι"R0" _ _ (by decide)) $$ hp
  iunfold sim at hs
  iapply hs $$ %mem %lr %rf %_ hrf hf
  · simp only [lookup_total_insert_eq] at hrest ⊢
    exact hrest
  unfold cr2a_inv
  iexists ssz
  iframe hm hh
  iapply cr2a_regs_inv_mono_insert _ _ ι"PC" _ _ (by decide)
  iapply cr2a_regs_inv_mono_insert _ _ ι"R0" _ _ (by decide) $$ hreg

private theorem opStore (u v : VarVal) : OpCorrect.{u} (LStore u v) := by
  intro s s' p p' n rs vs res h K K' INV hr hcall hk
  rw [translate_lexpr_op] at hr
  iintro hi hp hc
  simp [Bind.bind, _root_.and_assoc] at hr
  obtain ⟨s₁, q, ⟨res₁, hr₁⟩, _, ⟨s₂, t, ⟨res₂, hr₂⟩, he, rfl⟩, rfl⟩ := hr
  subst s'
  simp only [List.append_assoc,List.singleton_append,lexpr_op_to_expr,subst_map]
  let e₁ := subst_map vs (var_val_to_expr u)
  let e₂ := subst_map vs (var_val_to_expr v)
  iapply read_var_val_correct u (expr_fill K' (Store e₁ e₂)) s s₁ q _ n ι"R1" rs
    s.s_stacksize vs res₁ h h _ hr₁ (by decide) $$ hp
  iintro %pc₁ %a %x %hs hx hp
  subst s₁
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
  let rs₁ := <[ι"PC" := pc₁]>(<[ι"R1" := a]>rs)
  iapply read_var_val_correct v (expr_fill K' (Store (Val x) e₂)) s s₂ t _ n ι"R0" rs₁
    s.s_stacksize vs res₂ h h _ hr₂ (by decide) $$ hp
  iintro %pc₂ %b %y %hs #hy hp
  subst s₂
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
  ieval (unfold sim)
  iintro %mem %lr %rf %hins hrf hf hi'
  iSatStop hs
  tstep_s
  rintro l ⟨⟩ rfl halive
  rw [List.nil_append]
  obtain ⟨w,hlook⟩ := Option.isSome_iff_exists.mp halive
  tstep_i
  rintro _ rfl
  obtain ⟨hcode,hrest⟩ := deep_to_asm_instrs_cons_inv _ _ _ _ hins
  rw [hcode,deep_to_asm_instr]
  iSatStart hs
  ieval (simp only [r2a_val_rel]) at hx
  icases hx with ⟨%z,%he,hl⟩
  subst a
  iunfold cr2a_inv at hi'
  icases hi' with ⟨%ssz,hm,hh,hreg⟩
  ihave ⟨%av,%hmem,#hw⟩ := r2a_heap_lookup_shared h l w z mem _ ssz hlook $$ hh hm hl
  iSatStop hs
  tstep_i
  simp (disch := decide) only [rs₁,lookup_total_insert_ne,lookup_total_insert_eq,Int.add_zero]
  refine ⟨some av,hmem,?_⟩
  tstep_i
  simp only [lookup_total_insert_eq,insert_insert_same,option_trace,Bool.true_or]
  iSatStartBupd hs
  imod r2a_heap_update_shared h l y z mem _ b ssz halive $$ hh hm hl hy with ⟨hh,hm⟩
  imodintro
  ihave hs := hc $$ %(<[ι"PC" := pc₂ + 1]>(<[ι"R0" := b]>rs₁))
    %b %y %(heap_update h l y) %_ %trivial hy [hp]
  · rw [lookup_total_insert_ne _ _ _ _ (by decide),lookup_total_insert_eq]
  · iapply cr2a_places_inv_mono_rs _ _ _ _ _ _ _ $$ hp
    rw [map_preserved_insert_r_not_in _ _ _ _ _ (by decide),
      map_preserved_insert_l_not_in _ _ _ _ _ (by decide)]
    exact map_preserved_eq _ _
  iunfold sim at hs
  iapply hs $$ %_ %lr %rf %_ hrf hf
  · simp only [lookup_total_insert_eq] at hrest ⊢
    exact hrest
  unfold cr2a_inv
  iexists ssz
  iframe hm hh
  iapply cr2a_regs_inv_mono_insert _ _ ι"PC" _ _ (by decide)
  iapply cr2a_regs_inv_mono_insert_l _ _ ι"PC" _ pc₂ (by decide) $$ hreg

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.translate_lexpr_op_correct]
theorem translate_lexpr_op_correct (s s' : CGState) (p p' : List DeepAsmInstr) (n : Ordinal.{u})
    (e : LExprOp) (e' : RecExpr) (rs : GMap Ident Int) (vs : GMap Ident RecVal) (res : Unit) (h : HeapState)
    (K K' : List ExprEctx) (INV : UPred rec_to_asmUR)
    [hf : RecExprFill e' K' (subst_map vs (lexpr_op_to_expr e))]
    (hr : crun s (translate_lexpr_op e) = CResult s' p (CSuccess res))
    (hcall : call_correct n s K INV) (hk : K <:+ K') :
    ⊢ INV -∗ cr2a_places_inv s.s_stacksize s.s_places s.s_saved_registers vs rs -∗
      (∀ rs' av v h', ⌜rs' !!! ι"R0" = av⌝ -∗ ⌜s' = s⌝ -∗ r2a_val_rel v av -∗
        cr2a_places_inv s.s_stacksize s.s_places s.s_saved_registers vs rs' -∗
        sim n true p' (expr_fill K' (Val v)) s' rs' h' h') -∗
      sim n true (p ++ p') e' s rs h h := by
  rw [hf.rec_expr_fill_proof]
  have all : OpCorrect.{u} e := by
    cases e with
    | LVarVal v => exact opValue v
    | LBinOp u op v => exact opBinary u op v
    | LLoad v => exact opLoad v
    | LStore u v => exact opStore u v
    | LCall v args => exact opCall v args
  exact all s s' p p' n rs vs res h K K' INV hr hcall hk

end Operations

section Expression

omit pf in
private theorem splitCode (pc : Int) (xs ys : List DeepAsmInstr) :
    deep_to_asm_instrs pc xs ##ₘ deep_to_asm_instrs (pc + xs.length) ys := by
  unfold deep_to_asm_instrs
  rw [map_seqZ_disjoint,List.length_map]
  exact .inl (Int.le_refl _)

private theorem skipCode (n : Ordinal.{u}) (ys p' : List DeepAsmInstr) (e : RecExpr) (s : CGState) (rs : GMap Ident Int) (h : HeapState) :
    ⊢ (∀ pc', sim n true p' e s (<[ι"PC" := pc']>rs) h h) -∗
      sim n true (Abranch false (ImmediateOp (1 + (ys.length : Int))) :: (ys ++ p')) e s rs h h := by
  iintro hc
  ieval (unfold sim cr2a_inv)
  iintro %mem %lr %rf %hins hrf hf ⟨%ssz,hm,hh,hreg⟩
  iSatStop hs
  tstep_i
  rintro _ rfl
  obtain ⟨hcode,hrest⟩ := deep_to_asm_instrs_cons_inv _ _ _ _ hins
  rw [hcode,deep_to_asm_instr]
  tstep_i
  simp only [option_trace,Bool.true_or,op_lookup,Bool.false_eq_true,ite_false]
  have hy : deep_to_asm_instrs (rs !!! ι"PC" + (1 + (ys.length : Int))) p' ⊆ pf_ins := by
    rw [deep_to_asm_instrs_app] at hrest
    rw [← Int.add_assoc]
    exact PartialMap.subset_trans (map_union_subseteq_r _ _ (splitCode _ _ _)) hrest
  iSatStart hs
  ihave hs := hc $$ %(rs !!! ι"PC" + (1 + (ys.length : Int)))
  iunfold sim at hs
  iapply hs $$ %mem %lr %rf %_ hrf hf
  · rw [lookup_total_insert_eq]
    exact hy
  unfold cr2a_inv
  iexists ssz
  iframe hm hh
  iapply cr2a_regs_inv_mono_insert _ _ ι"PC" _ _ (by decide) $$ hreg

private theorem branchCode (n : Ordinal.{u}) (xs ys p' : List DeepAsmInstr) (v : RecVal)
    (a b : RecExpr) (K : List ExprEctx) (s : CGState) (rs : GMap Ident Int) (h : HeapState) :
    ⊢ r2a_val_rel v (rs !!! ι"R0") -∗
      (∀ (flag : Bool) pc', sim n true
        (if flag then xs ++ (Abranch false (ImmediateOp (1 + (ys.length : Int))) :: (ys ++ p')) else ys ++ p')
        (expr_fill K (if flag then a else b)) s (<[ι"PC" := pc']>rs) h h) -∗
      sim n true (Abranch_eq false (ImmediateOp (2 + (xs.length : Int))) ι"R0" (ImmediateOp 0) ::
        (xs ++ (Abranch false (ImmediateOp (1 + (ys.length : Int))) :: (ys ++ p'))))
        (expr_fill K (If (Val v) a b)) s rs h h := by
  iintro hv hc
  ieval (unfold sim cr2a_inv)
  iintro %mem %lr %rf %hins hrf hf ⟨%ssz,hm,hh,hreg⟩
  iSatStop hs
  tstep_s
  rintro flag rfl
  rw [List.nil_append]
  tstep_i
  rintro _ rfl
  obtain ⟨hcode,hrest⟩ := deep_to_asm_instrs_cons_inv _ _ _ _ hins
  rw [hcode,deep_to_asm_instr]
  tstep_i
  simp only [option_trace,Bool.true_or,op_lookup,Bool.false_eq_true,ite_false]
  iSatStart hs
  ieval (simp only [r2a_val_rel]) at hv
  icases hv with %hv
  cases flag with
  | true =>
    have hne : rs !!! ι"R0" ≠ 0 := by rw [hv]; decide
    rw [ite_eq_right hne]
    ihave hs := hc $$ %true %(rs !!! ι"PC" + 1)
    simp only [ite_true]
    have hy := hrest
    iunfold sim at hs
    iapply hs $$ %mem %lr %rf %_ hrf hf
    · rw [lookup_total_insert_eq]
      exact hy
    unfold cr2a_inv
    iexists ssz
    iframe hm hh
    iapply cr2a_regs_inv_mono_insert _ _ ι"PC" _ _ (by decide) $$ hreg
  | false =>
    have he : rs !!! ι"R0" = 0 := hv
    rw [ite_eq_left he]
    ihave hs := hc $$ %false %(rs !!! ι"PC" + (2 + (xs.length : Int)))
    simp only [Bool.false_eq_true,ite_false]
    have hy : deep_to_asm_instrs (rs !!! ι"PC" + (2 + (xs.length : Int))) (ys ++ p') ⊆ pf_ins := by
      rw [deep_to_asm_instrs_app] at hrest
      refine PartialMap.subset_trans (map_union_subseteq_r' _ _ _ (splitCode _ _ _) ?_) hrest
      rw [deep_to_asm_instrs_cons]
      refine PartialMap.subset_trans ?_ (subset_insert ?_)
      · letI : Std.Refl (α := GMap Int asm_instr) (· ⊆ ·) := ⟨PartialMap.subset_refl⟩
        apply subseteq_eq
        congr 1
        omega
      rw [deep_to_asm_instrs,lookup_map_seqZ_None]
      omega
    iunfold sim at hs
    iapply hs $$ %mem %lr %rf %_ hrf hf
    · rw [lookup_total_insert_eq]
      exact hy
    unfold cr2a_inv
    iexists ssz
    iframe hm hh
    iapply cr2a_regs_inv_mono_insert _ _ ι"PC" _ _ (by decide) $$ hreg

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.translate_lexpr_correct]
theorem translate_lexpr_correct (s s' : CGState) (p p' : List DeepAsmInstr) (n : Ordinal.{u})
    (e : LExpr) (e' : RecExpr) (rs : GMap Ident Int) (vs : GMap Ident RecVal) (res : Unit)
    (K : List ExprEctx) (h : HeapState) (INV : UPred rec_to_asmUR)
    [hf : RecExprFill e' K (subst_map vs (lexpr_to_expr e))]
    (hr : crun s (translate_lexpr e) = CResult s' p (CSuccess res)) (hcall : call_correct n s K INV) :
    ⊢ □ INV -∗ cr2a_places_inv s.s_stacksize s.s_places s.s_saved_registers vs rs -∗
      (∀ rs' vs' av v h', ⌜rs' !!! ι"R0" = av⌝ -∗ ⌜s' = s⌝ -∗
        r2a_val_rel v av -∗ cr2a_places_inv s.s_stacksize s.s_places s.s_saved_registers vs' rs' -∗
        sim n true p' (expr_fill K (Val v)) s' rs' h' h') -∗
      sim n true (p ++ p') e' s rs h h := by
  obtain ⟨rfl⟩ := hf
  cases res
  iintro #hi hp hc
  iinduction e generalizing %vs %s' %p %p' %rs %h %hr hp hc with
  | LEnd op =>
    rw [translate_lexpr] at hr
    rw [lexpr_to_expr]
    iapply translate_lexpr_op_correct s s' p p' n op
      (expr_fill K (subst_map vs (lexpr_op_to_expr op))) rs vs () h K _ INV hr hcall
      ⟨[],List.nil_append _⟩ $$ hi hp
    iintro %rs' %av %v %h' %he %hs hv hp
    iapply hc $$ %rs' %vs %av %v %h' %he %hs hv hp
  | LLetE x op e ih =>
    simp [translate_lexpr, Bind.bind] at hr
    obtain ⟨s₁, q, ⟨res₁, ho⟩, _, ⟨s₂, t, ⟨res₂, hw⟩, y, he, rfl⟩, rfl⟩ := hr
    simp only [List.append_assoc,lexpr_to_expr,subst_map]
    let body := subst_map (delete vs x) (lexpr_to_expr e)
    let src := expr_fill K (LetE x (subst_map vs (lexpr_op_to_expr op)) body)
    iapply translate_lexpr_op_correct s s₁ q _ n op src rs vs res₁ h K
      _ INV ho hcall ⟨[_],rfl⟩ $$ hi hp
    iintro %rs₁ %av %v %h₁ %hav %hs hv hp
    subst s₁
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    ieval (unfold sim)
    iintro %mem %lr %rf %hins hrf hf hi'
    iSatStop hs
    tstep_s
    unfold body
    rw [← subst_subst_map_delete,List.nil_append]
    iSatStart hs
    ihave hsim := to_sim n true (t ++ (y ++ p')) (expr_fill K (subst_map (<[x := v]>vs) (lexpr_to_expr e)))
      s rs₁ h₁ h₁ $$ [hp hv hc]
    · iapply write_var_correct v _ _ t _ ι"R0" res₂ _ _ _ x _ _ vs _ _ _ hw hav $$ hp hv
      iintro %rs₂ %he %hm hp
      subst s₂
      iapply ih $$ %(<[x := v]>vs) %s' %y %p' %rs₂ %h₁ %he hp hc
    iunfold sim at hsim
    iapply hsim $$ %mem %lr %rf %hins hrf hf hi'
  | LIf op e₁ e₂ ih₁ ih₂ =>
    rw [translate_lexpr] at hr
    obtain ⟨s₀, q, res₁, _, ho, hr₁, rfl⟩ := (cbind_success ..).mp hr
    simp [Bind.bind, _root_.and_assoc, -Prod.exists] at hr₁
    obtain ⟨s₁, _, ⟨⟨⟩, xs⟩, ha', _, ⟨s₂, _, ⟨⟨⟩, ys⟩, hb', he, rfl⟩, rfl⟩ := hr₁
    subst s'
    obtain ⟨ha, rfl⟩ := (cscope_success ..).mp ha'
    obtain ⟨hb, rfl⟩ := (cscope_success ..).mp hb'
    change List DeepAsmInstr at q xs ys
    simp only [List.append_eq, List.append_assoc, List.nil_append, List.cons_append,
      lexpr_to_expr, subst_map]
    let ea := subst_map vs (lexpr_to_expr e₁)
    let eb := subst_map vs (lexpr_to_expr e₂)
    let src := expr_fill K (If (subst_map vs (lexpr_op_to_expr op)) ea eb)
    iapply translate_lexpr_op_correct s s₀ q _ n op src rs vs res₁ h K
      _ INV ho hcall ⟨[_],rfl⟩ $$ hi hp
    iintro %rs₀ %av %v %h₀ %hav %hs hv hp
    subst s₀ av
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    iapply branchCode n xs ys p' v ea eb K s rs₀ h₀ $$ hv
    iintro %flag %pc
    ihave hp := cr2a_places_inv_mono_rs rs₀ _ _ _ (<[ι"PC" := pc]>rs₀) _
      ((map_preserved_insert_r_not_in _ _ _ _ _ (by decide)).mpr (map_preserved_eq _ _)) $$ hp
    cases flag with
    | true =>
      rw [ite_eq_left rfl,ite_eq_left rfl]
      iapply ih₁ $$ %vs %s₁ %xs %(Abranch false (ImmediateOp (1 + (ys.length : Int))) :: (ys ++ p'))
        %(<[ι"PC" := pc]>rs₀) %h₀ %ha hp
      iintro %rs₁ %vs' %av %v %h₁ %he %hs hv hp
      subst s₁
      iapply skipCode n ys p'
      iintro %pc
      iapply hc $$ %_ %vs' %av %v %h₁ %_ %trivial hv
      · rwa [lookup_total_insert_ne _ _ _ _ (by decide)]
      iapply cr2a_places_inv_mono_rs rs₁ _ _ _ _ _
        ((map_preserved_insert_r_not_in _ _ _ _ _ (by decide)).mpr (map_preserved_eq _ _)) $$ hp
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      iapply ih₂ $$ %vs %s₂ %ys %p' %(<[ι"PC" := pc]>rs₀) %h₀ %hb hp
      iintro %rs₂ %vs' %av %v %h₂ %he %hs hv hp
      subst s₂
      iapply hc $$ %rs₂ %vs' %av %v %h₂ %he %trivial hv hp

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.restore_callee_save_registers_correct]
theorem restore_callee_save_registers_correct (s s' : CGState) (p p' : List DeepAsmInstr) (r : Unit)
    (n : Ordinal.{u}) (e : RecExpr) (rs : GMap Ident Int) (h : HeapState)
    (hr : crun s restore_callee_save_registers = CResult s' p (CSuccess r))
    (hsub : s.s_saved_registers.map Prod.fst ⊆ ι"R30" :: variable_registers) :
    ⊢ ([∗list] j ∈ s.s_saved_registers, stack_slot s.s_stacksize j.2 (pf_rsold !!! j.1)) -∗
      (∀ rs', ⌜s' = s⌝ -∗ ⌜map_scramble (ι"PC" :: s.s_saved_registers.map Prod.fst) rs rs'⌝ -∗
        ⌜map_preserved (s.s_saved_registers.map Prod.fst) pf_rsold rs'⌝ -∗
        stack_slot_uninit s.s_stacksize (s.s_saved_registers.map Prod.snd) -∗
        sim n true p' e s' rs' h h) -∗
      sim n true (p ++ p') e s rs h h := by
  simp [restore_callee_save_registers, Bind.bind, Pure.pure, _root_.and_assoc] at hr
  obtain ⟨res, hrun⟩ := hr
  generalize (0 : Nat) = j at hrun
  generalize s.s_saved_registers = saved at hrun hsub ⊢
  iintro hsr hc
  iinduction saved generalizing %rs %p %res %j %hsub %hrun hsr hc with
  | nil =>
    simp [cmap] at hrun
    obtain ⟨rfl, rfl, rfl⟩ := hrun
    simp only [List.nil_append,List.map_nil,stack_slot_uninit,bigSepL_nil.to_eq]
    iapply hc $$ %rs %trivial %(map_scramble_eq _ _) %(map_preserved_nil _ _)
    itrivial
  | cons x saved ih =>
    rcases x with ⟨r,slot⟩
    simp [cmap, _root_.and_assoc] at hrun
    obtain ⟨s₁, t, value, hw, y, ⟨_, _, vals, heq, rfl, rfl, rfl⟩, rfl⟩ := hrun
    simp only [List.append_assoc, List.map_cons, bigSepL_cons.to_eq]
    have ht : r ∈ touched_registers ∧ r ≠ ι"SP" ∧ r ≠ ι"PC" := by
      have hrl : r ∈ ι"R30" :: variable_registers := hsub (by simp)
      rcases List.mem_cons.mp hrl with hr | hv
      · subst r
        decide
      exact variableTouched _ hv
    icases hsr with ⟨hs,hsr⟩
    iapply read_stack_correct _ _ t _ r value true n slot rs (pf_rsold !!! r) _ _ _ _ hw ht $$ hs
    iintro %he hs
    subst s₁
    iapply ih $$ %_ %y %vals %_ %(fun _ h => hsub (List.mem_cons_of_mem _ h)) %heq hsr
    iintro %rs' %he %hsc %hall hut
    iapply hc $$ %rs' %he %_ %_ [hs hut]
    · have hs := map_scramble_mono _ (ι"PC" :: r :: saved.map Prod.fst) _ _ hsc (by
        intro x hx
        simp only [List.mem_cons] at *
        exact hx.imp_right Or.inr)
      refine Trans.trans (r := map_scramble (ι"PC" :: r :: saved.map Prod.fst)) ?_ hs
      rw [map_scramble_insert_r_in _ _ _ _ _ (by simp),map_scramble_insert_r_in _ _ _ _ _ (by simp)]
      exact map_scramble_eq _ _
    · refine map_preserved_cons _ _ _ _ ?_ hall
      by_cases hr : r ∈ saved.map Prod.fst
      · exact map_preserved_elem_of_eq _ _ _ _ hr hall
      unfold map_scramble at hsc
      rw [← hsc r (by simp [ht.2.2,hr]), lookup_total_insert_ne _ _ _ _ (Ne.symm ht.2.2),
        lookup_total_insert_eq]
    · simp only [stack_slot_uninit, bigSepL_cons.to_eq]
      isplitr [hut]
      · iexists (pf_rsold !!! r)
        iexact hs
      · iexact hut

end Expression

end proof

noncomputable section Correctness
local bi (UPred rec_to_asmUR)

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.sim_intro]
theorem sim_intro (s : CGState) (dins : List DeepAsmInstr) (rs : GMap Ident Int) (mem : GMap Int (Option Int))
    (ins : GMap Int asm_instr) (ins_dom : GSet Int) (fns_dom : GSet Ident)
    (f2i : GMap Ident Int) (statics_base : Int) (n : Ordinal.{u}) (b : Bool) (e : RecExpr) (h : HeapState)
    (fns : GMap Ident FnDef) (cs : List RecToAsmStackItem) (lr : GMap Ident Int)
    (rf P : UPred rec_to_asmUR) :
    letI : ProofFixedValues := ⟨rs !!! ι"SP",ins,fns,cs,rs,f2i,statics_base⟩
    deep_to_asm_instrs (rs !!! ι"PC") dins = ins →
    ins_dom = FiniteMap.dom_set ins →
    fns_dom = FiniteMap.dom_set fns →
    f2i = s.s_f2i →
    statics_base = s.s_statics_base →
    satisfiable iprop(rf ∗ r2a_f2i_incl f2i ins_dom ∗ cr2a_inv s lr rs mem h ∗ P) →
    (P ⊢ sim n b dins e s rs h h) →
    (⟨ARunning [],rs,mem,ins⟩ : AsmState) ⪯{asm_trans, rec_to_asm_trans ins_dom f2i rec_trans, n, b}
      ((SMProg,Rec e h () fns),((PPInside,R2A cs lr),uPred_shrink rf)) := by
  intro hins hdom _ heq hbase hs hc
  subst ins_dom f2i statics_base
  iSatStart hs
  iintro ⟨hrf,hf,hi,hp⟩
  ihave ht := hc $$ hp
  iunfold sim at ht
  iapply ht $$ %mem %lr %rf %_ hrf hf hi
  rw [hins]
  exact fun _ _ hv => hv

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.init_mem_statics]
def init_mem_statics (base : Int) (statics : List (Ident × Int)) : GMap Int (Option Int) :=
  FiniteMap.map_seqZ base (List.replicate (statics_offset statics statics.length).toNat (some 0))

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.init_mem_statics_lookup_Some]
theorem init_mem_statics_lookup_Some (base : Int) (statics : List (Ident × Int)) (i : Int) (z : Option Int) :
    init_mem_statics base statics !! i = some z ↔
      (base ≤ i ∧ i < base + statics_offset statics statics.length) ∧ z = some 0 := by
  rw [init_mem_statics, lookup_map_seqZ_Some, List.getElem?_replicate]
  split
  · rw [Option.some.injEq]
    grind
  grind

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.init_mem_statics_ext]
theorem init_mem_statics_ext (b : Int) (s₁ s₂ : List (Ident × Int))
    (he : s₁.map Prod.snd = s₂.map Prod.snd) :
    init_mem_statics b s₁ = init_mem_statics b s₂ := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro i
  apply Option.ext
  intro z
  have hl := congrArg List.length he
  simp only [List.length_map] at hl
  rw [init_mem_statics_lookup_Some, init_mem_statics_lookup_Some, hl, statics_offset_ext _ _ _ he]

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.init_mem_statics_disj]
theorem init_mem_statics_disj (b₁ : Int) (s₁ : List (Ident × Int)) (b₂ : Int) (s₂ : List (Ident × Int))
    (hb : b₁ + statics_offset s₁ s₁.length ≤ b₂ ∨ b₂ + statics_offset s₂ s₂.length ≤ b₁) :
    init_mem_statics b₁ s₁ ##ₘ init_mem_statics b₂ s₂ := by
  rw [init_mem_statics, init_mem_statics, map_seqZ_disjoint, List.length_replicate, List.length_replicate]
  omega

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.init_mem_statics_app]
theorem init_mem_statics_app (base : Int) (s₁ s₂ : List (Ident × Int))
    (h₁ : ∀ z ∈ s₁.map Prod.snd, 0 ≤ z) (h₂ : ∀ z ∈ s₂.map Prod.snd, 0 ≤ z) :
    init_mem_statics base (s₁ ++ s₂) =
      init_mem_statics base s₁ ∪ₘ init_mem_statics (base + statics_offset s₁ s₁.length) s₂ := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro i
  apply Option.ext
  intro z
  rw [lookup_union_Some _ _ _ _ (init_mem_statics_disj _ _ _ _ (.inl (Int.le_refl _))),
    init_mem_statics_lookup_Some,init_mem_statics_lookup_Some,init_mem_statics_lookup_Some,
    List.length_append,statics_offset_app_length]
  have := statics_offset_ge_0 s₁ s₁.length h₁
  have := statics_offset_ge_0 s₂ s₂.length h₂
  grind

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.init_mem_statics_share]
theorem init_mem_statics_share (base : Int) (statics : List (Ident × Int)) (h : HeapState) (f : Ident)
    (hs : ∀ z ∈ statics.map Prod.snd, 0 ≤ z) :
    ⊢ r2a_heap_inv h -∗ r2a_mem_map (init_mem_statics base statics) -∗
      ([∗map] p ↦ b ∈ fd_init_heap f statics, p ↦∗h b) ==∗
      ([∗list] i ↦ p ∈ static_provs f statics, r2a_shared p (base + statics_offset statics i)) ∗
      r2a_heap_inv h := by
  iintro hh hm hb
  iinduction statics using FromMathlib.List.reverseRec generalizing %hs hh hm hb with
  | nil =>
    iclear hm hb
    imodintro
    iframe
    simp only [static_provs, List.mapIdx_nil, bigSepL_nil.to_eq]
    itrivial
  | append_singleton xs s ih =>
    have hs₁ : ∀ z ∈ xs.map Prod.snd, 0 ≤ z := fun z hz => hs z (by rw [List.map_append]; exact List.mem_append_left _ hz)
    have hs₂ : ∀ z ∈ [s].map Prod.snd, 0 ≤ z := fun z hz => hs z (by rw [List.map_append]; exact List.mem_append_right _ hz)
    have hn : fd_init_heap f xs !! ProvStatic f xs.length = none := by
      cases he : fd_init_heap f xs !! ProvStatic f xs.length with
      | none => rfl
      | some b =>
        obtain ⟨i,x,_,hp,_⟩ := (fd_init_heap_lookup_Some _ _ _ _).mp he
        obtain ⟨he,hi⟩ := (static_provs_lookup_Some _ _ _ _ _).mp hp
        have := (Prov.ProvStatic.inj he).2
        omega
    rw [static_provs_snoc,bigSepL_append.to_eq,bigSepL_singleton.to_eq,static_provs_length,
      Nat.zero_add,fd_init_heap_snoc,bigSepM_insert hn |>.to_eq,init_mem_statics_app _ _ _ hs₁ hs₂,
      (r2a_mem_map_union _ _ (init_mem_statics_disj _ _ _ _ (.inl (Int.le_refl _)))).to_eq]
    icases hm with ⟨hm,hl⟩
    icases hb with ⟨hc,hb⟩
    imod ih $$ %hs₁ hh hm hb with ⟨hs,hh⟩
    imod r2a_share (base + statics_offset (xs ++ [s]) xs.length) _ _ _ _ $$ hh hl hc [] with ⟨hr,hh⟩
    · iintro !> %z %v %hz
      obtain ⟨rfl,hz₀,hz₁⟩ := (zero_block_lookup_Some _ _ _).mp hz
      iexists (0 : Int)
      isplit
      · ipureintro
        rw [statics_offset_app_forget _ _ _ (by omega), init_mem_statics_lookup_Some]
        have he : statics_offset [s] [s].length = s.2 := by simp [statics_offset,sum_listZ_with]
        rw [he]
        exact ⟨⟨by omega,by omega⟩,rfl⟩
      · simp only [r2a_val_rel]
        ipureintro
        trivial
    imodintro
    iframe hr hh
    iapply bigSepL_impl $$ hs
    iintro !> %i %p %hp hv
    obtain ⟨_,hi⟩ := (static_provs_lookup_Some _ _ _ _ _).mp hp
    rw [statics_offset_app_forget _ _ _ (Nat.le_of_lt hi)]
    iexact hv

section Body
variable [pf : ProofFixedValues]

/- The two continuations of rec_to_asm_proof, specialized at the fixed call stack. -/
private abbrev CallRule (n : Ordinal.{u}) (K : List ExprEctx) (INV : UPred rec_to_asmUR) : Prop :=
  ∀ K' rs' mem' f' es vs' pc' ssz' h' lr' rf' r',
    List.Forall₂ (fun e v => e = Val v) es vs' →
    (rs' !!! ι"PC") = pc' →
    satisfiable iprop(r2a_mem_inv (rs' !!! ι"SP") ssz' mem' ∗ r2a_heap_inv h' ∗
      r2a_args 0 vs' rs' ∗ r2a_f2i_incl (<[f' := pc']>∅) ∅ ∗
      r2a_f2i_incl pf_f2i (FiniteMap.dom_set pf_ins) ∗ INV ∗ rf' ∗ r') →
    (pf_ins !! (rs' !!! ι"R30")).isSome →
    map_scramble touched_registers lr' rs' →
    (∀ rs'' ssz'' mem'' av v h'' rf'' lr'',
      (rs'' !!! ι"PC") = (rs' !!! ι"R30") →
      satisfiable iprop(r2a_mem_inv (rs'' !!! ι"SP") ssz'' mem'' ∗ r2a_heap_inv h'' ∗
        r2a_val_rel v av ∗ INV ∗ rf'' ∗ r') →
      r2a_regs_ret rs'' rs' av →
      map_scramble touched_registers lr'' rs'' →
      (⟨ARunning [],rs'',mem'',pf_ins⟩ : AsmState) ⪯{asm_trans, rec_to_asm_trans (FiniteMap.dom_set pf_ins) pf_f2i rec_trans, n, true}
        ((SMProg,Rec (expr_fill K (expr_fill K' (Val v))) h'' () pf_fns),
          ((PPInside,R2A pf_cs lr''),uPred_shrink rf''))) →
    (⟨ARunning [],rs',mem',pf_ins⟩ : AsmState) ⪯{asm_trans, rec_to_asm_trans (FiniteMap.dom_set pf_ins) pf_f2i rec_trans, n, true}
      ((SMProg,Rec (expr_fill K (expr_fill K' (Call (Val (ValFn f')) es))) h' () pf_fns),
        ((PPInside,R2A pf_cs lr'),uPred_shrink rf'))

private abbrev ReturnRule (n : Ordinal.{u}) (K : List ExprEctx) (INV rc : UPred rec_to_asmUR) : Prop :=
  ∀ rs' mem' ssz' av v h' lr' rf',
    (rs' !!! ι"PC") = (pf_rsold !!! ι"R30") →
    satisfiable iprop(r2a_mem_inv (rs' !!! ι"SP") ssz' mem' ∗ r2a_heap_inv h' ∗
      r2a_val_rel v av ∗ INV ∗ rf' ∗ rc) →
    r2a_regs_ret rs' pf_rsold av →
    map_scramble touched_registers lr' rs' →
    (⟨ARunning [],rs',mem',pf_ins⟩ : AsmState) ⪯{asm_trans, rec_to_asm_trans (FiniteMap.dom_set pf_ins) pf_f2i rec_trans, n, true}
      ((SMProg,Rec (expr_fill K (Val v)) h' () pf_fns),((PPInside,R2A pf_cs lr'),uPred_shrink rf'))

private theorem nextAfterCall (a pc : Int) (xs p' : List DeepAsmInstr)
    (he : pf_ins = deep_to_asm_instrs a (xs ++ [Aret]))
    (hi : deep_to_asm_instrs pc (Abranch_link true ι"R9" :: p') ⊆ pf_ins) :
    (pf_ins !! (pc + 1)).isSome := by
  rw [he] at hi ⊢
  have hr := deep_to_asm_instrs_subseteq_range _ _ _ _ hi
  obtain ⟨hc,_⟩ := deep_to_asm_instrs_cons_inv _ _ _ _ hi
  rw [deep_to_asm_instrs_is_Some]
  simp only [List.length_append,List.length_cons,List.length_nil] at hr ⊢
  by_cases h : pc = a + xs.length
  · rw [deep_to_asm_instrs_lookup_nat _ _ _ _ h, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self] at hc
    simp [deep_to_asm_instr] at hc
  omega

private theorem passCall (n : Ordinal.{u}) (K : List ExprEctx) (INV : UPred rec_to_asmUR)
    (s : CGState) (ls : List (Loc × Int)) (a : Int) (xs : List DeepAsmInstr)
    (he : pf_ins = deep_to_asm_instrs a (xs ++ [Aret]))
    (hab : s.s_sp_above = false)
    (hcall : CallRule n K INV) :
    call_correct n s (FreeACtx ls :: K) INV := by
  intro rs vs vm p' f K' h
  iintro hv hvs hp hi hc
  ieval (unfold sim cr2a_inv cr2a_regs_inv)
  iintro %mem %lr %rf %hins hrf #hf ⟨%sz,hm,hh,%hsp₁,%hsp₂,%hsc,%hf₂,%hbase⟩
  iSatStop hs
  tstep_i
  rintro _ rfl
  have hret := nextAfterCall _ _ _ _ he hins
  obtain ⟨hcode,hrest⟩ := deep_to_asm_instrs_cons_inv _ _ _ _ hins
  rw [hcode,deep_to_asm_instr]
  tstep_i
  tstep_i
  tstep_s
  rintro f rfl
  simp (disch := decide) only [ite_true,op_lookup,lookup_total_insert_ne,List.nil_append,
    option_trace,Bool.true_or]
  rw [← List.singleton_append, ← List.append_assoc, expr_fill_app K, hf₂]
  simp only [hab,Bool.false_eq_true,ite_false] at hsp₂
  let X := iprop(cr2a_places_inv s.s_stacksize s.s_places s.s_saved_registers vm rs ∗
    (∀ rs' av v h', ⌜rs' !!! ι"R0" = av⌝ -∗ r2a_val_rel v av -∗
      cr2a_places_inv s.s_stacksize s.s_places s.s_saved_registers vm rs' -∗
      sim n true p' (expr_fill (K' ++ FreeACtx ls :: K) (Val v)) s rs' h' h') ∗
    r2a_f2i_incl s.s_f2i (FiniteMap.dom_set pf_ins))
  have hvs : List.Forall₂ (fun e v => e = Val v) (vs.map Val) vs := by
    clear hs
    induction vs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons rfl ih
  refine hcall (K' ++ [FreeACtx ls]) _ _ f _ vs (rs !!! ι"R9") sz _ lr rf X hvs
    (lookup_total_insert_eq _ _ _) ?_ ?_ ?_ ?_
  · simp (disch := decide) only [lookup_total_insert_ne,hsp₂]
    rw [← hf₂]
    iSatMono hs
    unfold X
    simp only [r2a_val_rel]
    iframe hm hh hv hi hrf hp hc hf
    iapply r2a_args_mono _ _ _ _ _ $$ hvs
    simp (disch := decide) only [map_preserved_insert_r_not_in,map_preserved_eq']
  · simpa (disch := decide) only [lookup_total_insert_ne,lookup_total_insert_eq] using hret
  · simpa (disch := decide) only [map_scramble_insert_r_in] using hsc
  clear hs
  rintro rs' sz' mem' av v h' rf' lr' hpc hs' ⟨hr,hpre⟩ hsc'
  simp (disch := decide) only [lookup_total_insert_ne,lookup_total_insert_eq] at hpc
  simp (disch := decide) only [map_preserved_insert_l_not_in] at hpre
  rw [← expr_fill_app,List.append_assoc,List.singleton_append,← hf₂]
  unfold X at hs'
  iSatStart hs'
  iintro ⟨hm,hh,hv,-,hrf,hp,hc,hf⟩
  ihave hp := cr2a_places_inv_mono_rs _ _ _ _ _ _ (map_preserved_mono _ _ _ _ hpre (by decide)) $$ hp
  ihave hsim := hc $$ %rs' %av %v %h' %hr hv hp
  iunfold sim at hsim
  iapply hsim $$ %mem' %lr' %rf' %_ hrf hf [hm hh]
  · rw [hpc]
    exact hrest
  have hsp := (map_preserved_elem_of_eq ι"SP" _ _ _ (by decide) hpre).symm.trans hsp₂
  simp only [cr2a_inv,cr2a_regs_inv,hab,Bool.false_eq_true,ite_false,hsp]
  iexists sz'
  iframe
  ipureintro
  exact ⟨hsp₁,trivial,hsc',hf₂,hbase⟩

omit pf in
private theorem stackRanges (lo hi : Int) (adrs sizes : List Int)
    (hb : List.Forall₂ (fun a k => lo ≤ a ∧ a + k ≤ hi) adrs sizes) :
    (∀ x ∈ (List.zipWith seqZ adrs sizes).flatten, lo ≤ x ∧ x < hi) ∧
    (List.zipWith seqZ adrs sizes).flatten.length = sum_list_with Int.toNat sizes := by
  rw [sum_list_with_sum_list]
  induction hb with
  | nil => exact ⟨by simp, rfl⟩
  | cons hb _ ih =>
    rw [List.zipWith_cons_cons,List.flatten_cons,List.length_append,length_seqZ,ih.2]
    refine ⟨fun x hx => ?_,rfl⟩
    rcases List.mem_append.mp hx with h | h
    · have := (elem_of_seqZ _ _ _).mp h
      omega
    exact ih.1 x h

private theorem savedAtReturn (saved : List Ident) (pc sp av : Int) (rs rs' : GMap Ident Int)
    (hr : rs !!! ι"R0" = av)
    (hsp : rs' !!! ι"SP" = pf_sp) (hsp₀ : pf_rsold !!! ι"SP" = pf_sp)
    (hsub : saved ⊆ ι"R30" :: variable_registers)
    (hall : ∀ v ∈ variable_registers, v ∈ saved ∨ pf_rsold !!! v = rs !!! v)
    (hsc : map_scramble (ι"PC" :: saved) (<[ι"PC" := pc]>(<[ι"SP" := sp]>rs)) rs')
    (hp : map_preserved saved pf_rsold rs') :
    r2a_regs_ret (<[ι"PC" := rs' !!! ι"R30"]>rs') pf_rsold av := by
  unfold map_scramble at hsc
  constructor
  · have hn : ι"R0" ∉ saved := fun h => (by decide : ι"R0" ∉ ι"R30" :: variable_registers) (hsub h)
    rw [lookup_total_insert_ne _ _ _ _ (by decide),← hsc _ (by simp [hn]; decide)]
    simp (disch := decide) only [lookup_total_insert_ne,hr]
  rw [map_preserved_insert_r_not_in _ _ _ _ _ (by decide),
    show saved_registers = variable_registers ++ [ι"SP"] by rfl, map_preserved_app]
  refine ⟨?_,map_preserved_cons _ _ _ _ (hsp₀.trans hsp.symm) (map_preserved_nil _ _)⟩
  unfold map_preserved
  intro r hm
  by_cases hs : r ∈ saved
  · exact map_preserved_elem_of_eq _ _ _ _ hs hp
  have ht := variableTouched _ hm
  rw [(hall r hm).resolve_left hs,← hsc r (by simp [ht.2.2,hs]),
    lookup_total_insert_ne _ _ _ _ (Ne.symm ht.2.2),lookup_total_insert_ne _ _ _ _ (Ne.symm ht.2.1)]

private theorem passExit (n : Ordinal.{u}) (K : List ExprEctx) (INV rc : UPred rec_to_asmUR)
    (s s₁ s₂ : CGState) (p q : List DeepAsmInstr) (u₁ u₂ : Unit) (rs : GMap Ident Int) (vs : GMap Ident RecVal)
    (ls : List Loc) (adrs sizes : List Int) (av : Int) (v : RecVal) (h : HeapState)
    (hmove : crun s (move_sp true) = CResult s₁ p (CSuccess u₁))
    (hrest : crun s₁ restore_callee_save_registers = CResult s₂ q (CSuccess u₂))
    (hr : rs !!! ι"R0" = av)
    (hsaved : ι"R30" ∈ s.s_saved_registers.map Prod.fst)
    (hsz : s.s_stacksize = s.s_saved_registers.length + (s_stack_places s.s_places).length +
      sum_list_with Int.toNat sizes)
    (hl : ls.length = sizes.length) (hlz : ∀ l ∈ ls, l.2 = 0)
    (hb : List.Forall₂ (fun a k => pf_sp - (s.s_stacksize : Int) ≤ a ∧ a + k ≤ pf_sp) adrs sizes)
    (hret : ReturnRule n K INV rc) :
    ⊢ INV -∗ rc -∗ ([∗list] _k ↦ l;a ∈ ls;adrs, r2a_shared l.1 a) -∗
      r2a_val_rel v av -∗ cr2a_places_inv s.s_stacksize s.s_places s.s_saved_registers vs rs -∗
      sim n true (p ++ (q ++ [Aret])) (expr_fill (FreeACtx (ls.zip sizes) :: K) (Val v)) s rs h h := by
  iintro hi hc ha hv hp
  iapply move_sp_correct _ _ _ _ _ _ _ _ _ _ _ _ hmove
  iintro %pc %sp %he
  subst s₁
  iunfold cr2a_places_inv at hp
  icases hp with ⟨hp,hs,%hsub,%hall,-⟩
  iapply restore_callee_save_registers_correct _ _ q _ _ n _ _ _ hrest hsub $$ hs
  iintro %rs' %he %hsc %hp' hs
  subst s₂
  simp only [expr_fill_cons,expr_fill_item]
  ieval (unfold sim cr2a_inv cr2a_regs_inv)
  iintro %mem %lr %rf %hins hrf - ⟨%sz,hm,hh,%hsp₀,%hsp,%hsc',%hf,%_⟩
  iSatStop hs₀
  tstep_s
  rintro h' ⟨⟩ hfree _
  iSatStartBupd hs₀
  have hfst := List.map_fst_zip (l₁ := ls) (l₂ := sizes) (Nat.le_of_eq hl)
  have hsnd := List.map_snd_zip (l₁ := ls) (l₂ := sizes) (Nat.le_of_eq hl.symm)
  have hb' := r2a_heap_free_list_shared h _ h' adrs hfree (by rwa [hfst])
  rw [hfst,hsnd] at hb'
  imod hb' $$ hh ha with ⟨ha,hh⟩
  imodintro
  iSatStop hs₁
  tstep_i
  rintro _ rfl
  obtain ⟨hcode,_⟩ := deep_to_asm_instrs_cons_inv _ _ _ _ hins
  rw [hcode,deep_to_asm_instr]
  tstep_i
  change s.s_f2i = pf_f2i at hf
  change rs' !!! ι"SP" = pf_sp at hsp
  rw [hf]
  refine hret _ _ (sz + (pf_sp - (pf_sp - (s.s_stacksize : Int))).toNat) av v _ lr _ ?_ ?_ ?_ ?_
  · rw [lookup_total_insert_eq]
    exact (map_preserved_elem_of_eq ι"R30" _ _ _ hsaved hp').symm
  · rw [lookup_total_insert_ne _ _ _ _ (by decide),hsp]
    iSatMonoBupd hs₁
    ihave hs : stack_slot_uninit s.s_stacksize
        (s.s_saved_registers.map Prod.snd ++ s_stack_places s.s_places) $$ [hs hp]
    · simp only [s_stack_places,stack_slot_uninit,bigSepL_append.to_eq,bigSepL_filterMap,bigSepM_toList.to_eq]
      isplitl [hs]
      · iexact hs
      rw [(bigSepL_perm (Stdpp.map_to_list_perm s.s_places)).to_eq]
      iapply bigSepL_impl $$ hp
      iintro !> %i %x %_ ⟨%w,-,hp⟩
      rcases x with ⟨x,r⟩
      cases r with
      | PReg =>
        simp only [Option.elim]
        itrivial
      | PStack slot =>
        simp only [Option.elim]
        iexists w
        iexact hp
    ihave ⟨%hslots,hm'⟩ := stack_slot_uninit_to_uninit _ _ $$ hs
    obtain ⟨hla,hlen⟩ := stackRanges _ _ _ _ hb
    let slots := (s.s_saved_registers.map Prod.snd ++ s_stack_places s.s_places).map
      (fun slot : Nat => pf_sp - (slot : Int) - 1)
    imod r2a_mem_delete_big ((List.zipWith seqZ adrs sizes).flatten ++ slots) _
      (pf_sp - (s.s_stacksize : Int)) pf_sp sz (by omega) _ _ $$ hm [ha hm'] with hm
    · intro a ha
      exact (List.mem_append.mp ha).elim (hla a) (hslots a)
    · simp only [slots,List.length_append,List.length_map,hlen]
      omega
    · rw [bigSepL_append.to_eq]
      iframe
    imodintro
    iframe
  · exact savedAtReturn _ _ _ _ _ _ hr hsp hsp₀ hsub hall hsc hp'
  · exact (map_scramble_insert_r_in _ _ _ _ _ (by decide)).mpr hsc'

omit pf in
private theorem passSubst (args statics locals : List Ident) (vs xs ys : List RecVal)
    (e : RecExpr) (hd : (args ++ (statics ++ locals)).Nodup)
    (hv : args.length = vs.length) (hx : statics.length = xs.length) (hy : locals.length = ys.length) :
    subst_l locals ys (subst_l statics xs (subst_l args vs e)) =
      subst_map (ofList (statics.zip xs) ∪ₘ (ofList (locals.zip ys) ∪ₘ (ofList (args.zip vs) ∪ₘ ∅))) e := by
  rw [subst_l_subst_map _ _ _ hy,subst_l_subst_map _ _ _ hx,subst_l_subst_map _ _ _ hv,
    ← subst_map_subst_map,← subst_map_subst_map,map_union_empty]
  have hdisj : (ofList (args.zip vs) : GMap Ident RecVal) ##ₘ
      (ofList (statics.zip xs) ∪ₘ ofList (locals.zip ys)) := by
    rintro x ⟨ha,hx⟩
    by_cases h : x ∈ args
    · have hd' : x ∉ statics ++ locals := fun hx => (List.nodup_append.mp hd).2.2 _ h _ hx rfl
      rw [lookup_union,absentZip _ _ _ (fun h => hd' (List.mem_append_left _ h)),
        absentZip _ _ _ (fun h => hd' (List.mem_append_right _ h))] at hx
      contradiction
    rw [absentZip _ _ _ h] at ha
    contradiction
  rw [map_union_comm _ _ hdisj,← map_union_assoc]

private abbrev staticInv (base : Int) (f : Ident) (statics : List (Ident × Int)) : UPred rec_to_asmUR :=
  iprop([∗list] i ↦ p ∈ static_provs f statics, r2a_shared p (base + statics_offset statics i))

private theorem passBody (n : Ordinal.{u}) (K : List ExprEctx) (f : Ident) (fn : LFnDef) (s' : CGState)
    (dins : List DeepAsmInstr) (vs : List RecVal) (h : HeapState) (rc : UPred rec_to_asmUR)
    (hrun : crun (initial_state pf_f2i pf_statics_base) (pass fn.lfd_args fn.lfd_vars
      fn.lfd_static_vars fn.lfd_body) = CResult s' dins (CSuccess ()))
    (he : pf_ins = deep_to_asm_instrs (pf_rsold !!! ι"PC") dins)
    (hd : (fn.lfd_args ++ (fn.lfd_static_vars.map Prod.fst ++ fn.lfd_vars.map Prod.fst)).Nodup)
    (hlen : vs.length = fn.lfd_args.length)
    (hcall : CallRule n K (staticInv pf_statics_base f fn.lfd_static_vars))
    (hret : ReturnRule n K (staticInv pf_statics_base f fn.lfd_static_vars) rc) :
    r2a_args 0 vs pf_rsold ∗ staticInv pf_statics_base f fn.lfd_static_vars ∗ rc ⊢
      sim n false dins (expr_fill K (AllocA fn.lfd_vars (subst_static f fn.lfd_static_vars
        (static_labels f (fn.lfd_static_vars.map Prod.snd) ())
        (subst_l fn.lfd_args vs (lexpr_to_expr fn.lfd_body))))) (initial_state pf_f2i pf_statics_base)
        pf_rsold h h := by
  dsimp only [pass] at hrun
  obtain ⟨_, _, _, _, hget, run₀, rfl⟩ := (cbind_success ..).mp hrun
  obtain ⟨rfl, rfl, rfl⟩ := (cget_success ..).mp hget
  obtain ⟨s₁, p₁, u₁, _, hsave, run₁, rfl⟩ := (cbind_success ..).mp run₀
  obtain ⟨s₂, p₂, u₂, _, halloc, run₂, rfl⟩ := (cbind_success ..).mp run₁
  obtain ⟨s₃, p₃, u₃, _, hargs, run₃, rfl⟩ := (cbind_success ..).mp run₂
  obtain ⟨s₄, p₄, u₄, _, hloc, run₄, rfl⟩ := (cbind_success ..).mp run₃
  obtain ⟨s₅, p₅, u₅, _, hstat, run₅, rfl⟩ := (cbind_success ..).mp run₄
  obtain ⟨s₆, p₆, u₆, _, hdown, run₆, rfl⟩ := (cbind_success ..).mp run₅
  obtain ⟨s₇, p₇, u₇, _, hexpr, run₇, rfl⟩ := (cbind_success ..).mp run₆
  obtain ⟨s₈, p₈, u₈, _, hup, run₈, rfl⟩ := (cbind_success ..).mp run₇
  obtain ⟨s₉, p₉, u₉, _, hrest, run₉, rfl⟩ := (cbind_success ..).mp run₈
  obtain ⟨rfl, rfl, -⟩ := (cappend_success ..).mp run₉
  change List DeepAsmInstr at p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉
  simp only [List.append_eq, List.nil_append] at he ⊢
  simp only [← List.append_assoc] at he
  iintro ⟨ha,#hi,hc⟩
  iapply save_r30_correct _ _ p₁ _ u₁ _ _ _ _ _ _ hsave rfl rfl rfl
  iintro %pc %r %slot %h₁ hp
  subst s₁
  iapply allocate_places_correct _ _ _ _ p₂ _ u₂ _ _ _ _ _ halloc (Submseteq.iff_subperm.mpr (.refl _))
    _ _ (NoDup_remove_dups _) _ _ $$ [hp]
  · intro v hv
    simp only [List.map_cons,List.map_nil,List.mem_singleton]
    exact fun h => (by decide : ι"R30" ∉ variable_registers) (h ▸ hv)
  · intro v x hx
    change (∅ : GMap Ident Place) !! x = some (PReg v) at hx
    rw [get?_empty] at hx
    contradiction
  · intro x _
    change (∅ : GMap Ident Place) !! x = none
    rw [get?_empty]
  · rfl
  · simp only [initial_state]
    iexact hp
  iintro %rs₂ %_ %hsaved %_ %hsz %hsc hp
  rw [map_scramble_insert_l_in _ _ _ _ _ (by decide), map_scramble_insert_l_in _ _ _ _ _ (by decide)] at hsc
  iapply initialize_args_correct _ _ _ p₃ _ u₃ _ _ _ vs _ _ _ _ hargs hlen.symm
    (List.nodup_append.mp hd).1 $$ [ha] hp
  · iapply r2a_args_mono _ _ _ _ _ $$ ha
    refine map_scramble_preserved _ _ _ _ hsc ?_
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl <;> decide
  iintro %rs₃ %h₃ %_ hp
  subst s₃
  iapply initialize_locals_correct _ _ _ p₄ _ u₄ _ _ _ _ _ K _ hloc
    (List.nodup_append.mp (List.nodup_append.mp hd).2.1).2.1 $$ hp
  iintro %rs₄ %ls %adrs %h' %h₄ %hl %hlz %hb ha hp
  subst s₄
  iapply initialize_statics_correct _ pf_statics_base _ (static_provs f fn.lfd_static_vars)
    _ p₅ _ u₅ _ _ _ _ _ _ _ hstat (static_provs_length _ _ _) $$ hi hp
  iintro %rs₅ %h₅ %_ hp
  subst s₅
  iapply move_sp_correct _ _ p₆ _ u₆ _ _ _ _ _ _ _ hdown
  iintro %pc₁ %sp₁ %h₆
  subst s₆
  unfold subst_static
  rw [passSubst _ _ _ _ _ _ _ hd hlen.symm
    (by simp only [List.length_zipWith, List.length_map, static_locs, static_provs_length, static_labels_length,Nat.min_self])
    (by simp only [List.length_zipWith,List.length_map,hl,Nat.min_self])]
  let st := {s₂ with
    s_stacksize := s₂.s_stacksize + sum_list_with Int.toNat (fn.lfd_vars.map Prod.snd)
    s_sp_above := false}
  let frees := ls.zip (fn.lfd_vars.map Prod.snd)
  have hca := passCall n K _ st frees _ _ he rfl hcall
  iapply @translate_lexpr_correct _ st s₇ p₇ _ n fn.lfd_body _ _ _ u₇ _ h'
    (staticInv pf_statics_base f fn.lfd_static_vars)
    (rec_expr_fill_expr_fill _ K _ _ (he := rec_expr_fill_FreeA _ _ _ frees (he := rec_expr_fill_end _)))
    hexpr hca $$ hi [hp]
  · iapply cr2a_places_inv_mono_rs rs₅ _ _ _ _ _ _
    · simp (disch := decide) only [map_preserved_insert_r_not_in,map_preserved_eq']
    iapply cr2a_places_inv_mono_sz s₂.s_stacksize _ _ _ _ _ _ $$ [hp]
    · simp [st]
    · simp only [st,static_locs,static_labels]
      iexact hp
  iintro %rs₇ %vm %av %v %h₇ %hr %hstate hv hp
  subst s₇
  simp only [List.nil_append,List.cons_append,frees]
  iapply passExit n K _ rc st _ _ p₈ p₉ u₈ u₉ rs₇ vm ls adrs (fn.lfd_vars.map Prod.snd)
    av v h₇ hup hrest hr _ _ _ hlz hb hret $$ hi hc ha hv hp
  · exact List.mem_map.mpr ⟨(ι"R30",slot),hsaved List.mem_cons_self,rfl⟩
  · exact congrArg (· + sum_list_with Int.toNat (fn.lfd_vars.map Prod.snd)) hsz
  · rw [List.length_map,hl]

end Body

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.pass_correct]
theorem pass_correct (a : Int) (f2i : GMap Ident Int) (statics_base : Int) (f : Ident)
    (s' : CGState) (dins : List DeepAsmInstr) (ins : GMap Int asm_instr) (fn : LFnDef)
    (hrun : crun (initial_state f2i statics_base)
      (pass fn.lfd_args fn.lfd_vars fn.lfd_static_vars fn.lfd_body) = CResult s' dins (CSuccess ()))
    (he : ins = deep_to_asm_instrs a dins) (ha : f2i !! f = some a)
    (hd : (fn.lfd_args ++ (fn.lfd_static_vars.map Prod.fst ++ fn.lfd_vars.map Prod.fst)).Nodup)
    (hf : ∀ f' i', f2i !! f' = some i' → (ins !! i' = none ↔ f' ≠ f))
    (hs : ∀ z ∈ fn.lfd_static_vars.map Prod.snd, 0 ≤ z) :
    trefines (asm_mod.{u} ins) (rec_to_asm (FiniteMap.dom_set ins) f2i
      (init_mem_statics statics_base fn.lfd_static_vars)
      (fd_init_heap f fn.lfd_static_vars)
      (linear_rec_mod (<[f := fn]>∅))) := by
  unfold linear_rec_mod linear_rec_init
  rw [map_insert,map_empty]
  let INV := staticInv statics_base f fn.lfd_static_vars
  refine rec_to_asm_proof INV ins (<[f := lfndef_to_fndef fn]>∅) _ _ _ _ rfl ?_ ?_ ?_
  · constructor
    · intro f' i' ht
      have hh := hf f' i' ht
      simp only [mem_dom_set,get?_insert_isSome,get?_empty,Option.isSome_none]
      cases hl : ins !! i' <;> simp [hl] at hh ⊢ <;> simpa only [eq_comm] using hh
    intro f' hm
    simp [mem_dom_set,get?_insert_isSome,get?_empty] at hm
    subst f'
    exact mem_dom_set.mpr (Option.isSome_of_eq_some ha)
  · intro mem sp sz h
    iintro hm hh hd - hb
    imod init_mem_statics_share _ _ _ _ hs $$ hh hd hb with ⟨hi,hh⟩
    imodintro
    unfold INV staticInv
    iframe
  intro n i rs mem K f' fn' vs h cs pc ssz rf rc lr hpc hi hfn ht hsat hl hsc hcall hret
  simp only [get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,_root_.or_false] at hfn
  obtain ⟨rfl,rfl⟩ := hfn
  rw [ha] at ht
  cases ht
  have hins : ins = deep_to_asm_instrs (rs !!! ι"PC") dins := by rw [hpc,he]
  refine sim_intro (initial_state f2i statics_base) dins rs mem ins _ _ f2i statics_base n false _ h _
    cs lr rf iprop(r2a_args 0 vs rs ∗ INV ∗ rc) hins.symm rfl rfl rfl rfl ?_ ?_
  · iSatMono hsat
    iintro ⟨hm,hh,hf,ha,hi,hrf,hc⟩
    iframe hrf hf ha hi hc
    ieval (unfold cr2a_inv cr2a_regs_inv)
    iexists ssz
    simp only [initial_state, pf_sp, pf_rsold, pf_f2i, pf_statics_base,
      show ((0 : Nat) : Int) = 0 by rfl, Int.sub_zero, ite_true]
    iframe
    ipureintro
    exact ⟨trivial,trivial,hsc,trivial,trivial⟩
  clear hsat
  letI : ProofFixedValues := ⟨rs !!! ι"SP",ins,<[f := lfndef_to_fndef fn]>∅,cs,rs,f2i,statics_base⟩
  exact passBody n K f fn s' dins vs h rc hrun hins hd hl hcall hret

end Correctness

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.pass_fn]
def pass_fn (f2i : GMap Ident Int) (statics_base : Int) (fn : LFnDef) :
    CompilerSuccess Error (List DeepAsmInstr) :=
  let res := crun (initial_state f2i statics_base)
    (pass fn.lfd_args fn.lfd_vars fn.lfd_static_vars fn.lfd_body)
  (fun _ => res.c_prog) <$> res.c_result

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.pass_fn_correct]
theorem pass_fn_correct (a : Int) (f2i : GMap Ident Int) (statics_base : Int) (f : Ident)
    (dins : List DeepAsmInstr) (ins : GMap Int asm_instr) (fn : LFnDef)
    (hr : pass_fn f2i statics_base fn = CSuccess dins)
    (he : ins = deep_to_asm_instrs a dins) (ha : f2i !! f = some a)
    (hd : (fn.lfd_args ++ (fn.lfd_static_vars.map Prod.fst ++ fn.lfd_vars.map Prod.fst)).Nodup)
    (hf : ∀ f' i', f2i !! f' = some i' → (ins !! i' = none ↔ f' ≠ f))
    (hs : ∀ z ∈ fn.lfd_static_vars.map Prod.snd, 0 ≤ z) :
    trefines (asm_mod.{u} ins) (rec_to_asm (FiniteMap.dom_set ins) f2i
      (init_mem_statics statics_base fn.lfd_static_vars)
      (fd_init_heap f fn.lfd_static_vars)
      (linear_rec_mod (<[f := fn]>∅))) := by
  unfold pass_fn at hr
  rcases hrun : crun (initial_state f2i statics_base)
      (pass fn.lfd_args fn.lfd_vars fn.lfd_static_vars fn.lfd_body) with ⟨s,p,res⟩
  rw [hrun] at hr
  obtain ⟨⟨⟩,hres,rfl⟩ :=
    (compiler_success_fmap_success Error Unit (List DeepAsmInstr) _ _ _).mp hr
  dsimp only at hres
  subst res
  exact pass_correct a f2i statics_base f s dins ins fn hrun he ha hd hf hs

end cr2a_codegen

end DimSum.Examples
