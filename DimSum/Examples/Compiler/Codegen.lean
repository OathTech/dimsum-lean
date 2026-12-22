/-
DimSum, dimsum_examples/compiler/codegen.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
public import DimSum.Examples.Asm
public import DimSum.Examples.RecToAsm2
public import DimSum.Examples.Compiler.Monad
public import DimSum.Examples.Compiler.LinearRec
public import DimSum.Stdpp.Dedup

/-! Generating Asm for Linear Rec and verifying the emitted instructions. -/

@[expose] public section

namespace DimSum.Examples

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
  (FiniteMap.toList s).filterMap fun (_, p) => match p with
    | PStack slot => some slot
    | PReg _ => none

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.s_stack_places_insert]
theorem s_stack_places_insert (s : GMap Ident Place) (a : Ident) (p : Place) (h : s !! a = none) :
    (s_stack_places (<[a := p]>s)).Perm
      ((match p with | PStack slot => [slot] | PReg _ => []) ++ s_stack_places s) := by
  unfold s_stack_places
  refine (List.Perm.filterMap _ (LawfulFiniteMap.toList_insert h)).trans ?_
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

attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.pf_sp] ProofFixedValues.pf_sp
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.pf_ins] ProofFixedValues.pf_ins
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.pf_fns] ProofFixedValues.pf_fns
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.pf_cs] ProofFixedValues.pf_cs
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.pf_rsold] ProofFixedValues.pf_rsold
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.pf_f2i] ProofFixedValues.pf_f2i
attribute [rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.pf_statics_base] ProofFixedValues.pf_statics_base
export ProofFixedValues (pf_sp pf_ins pf_fns pf_cs pf_rsold pf_f2i pf_statics_base)

end cr2a_codegen

end DimSum.Examples
