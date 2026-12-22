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
  induction slots with
  | nil =>
    iintro h
    isplit
    · ipureintro; simp
    simp only [List.map_nil, bigSepL_nil.to_eq]
    itrivial
  | cons s slots ih =>
    simp only [stack_slot_uninit,List.map_cons,bigSepL_cons.to_eq,stack_slot]
    iintro ⟨⟨%v,%hs,hv⟩,h⟩
    simp only [stack_slot_uninit,stack_slot] at ih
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

omit pf in
private theorem readEq (rs : GMap Ident Int) (i : Ident) (z : Int) :
    (<[i := z]>rs) !!! i = z := by
  unfold getD
  rw [get?_insert_eq rfl]
  rfl

omit pf in
private theorem readNe (rs : GMap Ident Int) (i j : Ident) (z : Int) (hne : i ≠ j) :
    (<[i := z]>rs) !!! j = rs !!! j := by
  unfold getD
  rw [get?_insert_ne hne]

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.cr2a_regs_inv_mono_insert]
theorem cr2a_regs_inv_mono_insert (rs : GMap Ident Int) (s : CGState) (r : Ident) (lr : GMap Ident Int) (v : Int)
    (hr : r ∈ touched_registers ∧ r ≠ ι"SP") :
    ⊢ cr2a_regs_inv s lr rs -∗ cr2a_regs_inv s lr (<[r := v]>rs) := by
  unfold cr2a_regs_inv
  rw [readNe _ _ _ _ hr.2, map_scramble_insert_r_in _ _ _ _ _ hr.1]
  iintro h; iexact h

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.cr2a_regs_inv_mono_insert_l]
theorem cr2a_regs_inv_mono_insert_l (rs : GMap Ident Int) (s : CGState) (r : Ident) (lr : GMap Ident Int) (v : Int)
    (hr : r ∈ touched_registers ∧ r ≠ ι"SP") :
    ⊢ cr2a_regs_inv s lr (<[r := v]>rs) -∗ cr2a_regs_inv s lr rs := by
  unfold cr2a_regs_inv
  rw [readNe _ _ _ _ hr.2, map_scramble_insert_r_in _ _ _ _ _ hr.1]
  iintro h; iexact h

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
  rw [readNe _ _ _ _ hr.2.2]
  simp only [option_trace,Bool.true_or]
  iSatStart hs
  unfold iSat_end
  iapply hc $$ %mem %lr %rf %_ hrf hf
  · rw [readEq]; exact hrest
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
  · rw [readEq]; exact hrest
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

omit pf in
private theorem emit_append (p q : List DeepAsmInstr) :
    (list_compiler_monoid DeepAsmInstr).cm_comp p q = p ++ q := rfl

omit pf in
private theorem emit_nil : (list_compiler_monoid DeepAsmInstr).cm_empty = ([] : List DeepAsmInstr) := rfl

@[rocq_alias dimsum.examples.compiler.codegen.cr2a_codegen.move_sp_correct]
theorem move_sp_correct (s s' : CGState) (p p' : List DeepAsmInstr) (r : Unit) (n : Ordinal.{u}) (b : Bool)
    (e : RecExpr) (rs : GMap Ident Int) (ab : Bool) (h h' : HeapState)
    (hr : crun s (move_sp ab) = CResult s' p (CSuccess r)) :
    ⊢ (∀ pc' sp', ⌜s' = {s with s_sp_above := ab}⌝ -∗
        sim n true p' e s' (<[ι"PC" := pc']>(<[ι"SP" := sp']>rs)) h h') -∗
      sim n b (p ++ p') e s rs h h' := by
  unfold move_sp at hr
  simplify_crun_eq
  rename_i s hne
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
  simp (disch := decide) only [readNe,option_trace,Bool.true_or,op_lookup]
  iSatStart hs
  unfold iSat_end
  iapply hc $$ %_ %_ %rfl %mem %lr %rf %_ hrf hf
  · rw [readEq]; exact hrest
  iexists sz
  iframe hm hh
  iapply cr2a_regs_inv_mono_insert _ _ ι"PC" _ _ (by decide)
  unfold cr2a_regs_inv
  icases hr with ⟨%h₁,%h₂,%h₃,%h₄,%h₅⟩
  ipureintro
  rw [readEq,map_scramble_insert_r_in _ _ _ _ _ (by decide)]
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
  unfold alloc_stack at hr
  simplify_crun_eq
  rename_i hguard s hab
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
    simp (disch := decide) only [readNe,option_trace,Bool.true_or]
    iSatStartBupd hs
    imod r2a_mem_alloc sz _ ssz mem v hv ⟨Int.le_of_lt hn,hguard⟩ $$ hm with ⟨%_,hm,ha⟩
    imodintro
    unfold iSat_end
    iapply hc $$ %_ %v %rfl %rfl ha %mem %lr %rf %_ hrf hf
    · rw [readEq]; exact hrest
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
  simplify_crun_eq
  simp only [emit_append,emit_nil,List.nil_append,List.cons_append,List.length_cons,List.length_nil]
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
  rw [readNe _ _ _ _ ht.2.2]
  simp only [option_trace,Bool.true_or]
  iSatStart hs
  unfold iSat_end
  iapply hc $$ %trivial hv %mem %lr %rf %_ hrf hf
  · rw [readEq]; exact hrest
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
  simplify_crun_eq
  simp only [emit_append,emit_nil,List.nil_append,List.cons_append,List.length_cons,List.length_nil]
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
    rw [cmap] at hr
    simplify_crun_eq
    iintro ha hc
    rw [emit_nil,List.nil_append]
    iapply hc $$ %rs %rfl %(map_scramble_eq _ _)
    simp only [List.map_nil,bigSepL_nil.to_eq]
    itrivial
  | cons o os ih =>
    rw [cmap] at hr
    simp only [List.map_cons,bigSepL_cons.to_eq]
    iintro ⟨⟨%v,hv⟩,ha⟩ hc
    simplify_crun_eq
    rename_i s s' q res heq
    change List DeepAsmInstr at q
    simp only [emit_append,emit_nil,List.nil_append,List.append_nil,List.cons_append]
    iapply sim_Astore ι"R1" r o n true _ e rs s h h' (rs !!! r + o) v (by omega) $$ hv
    iintro hv
    iapply ih q res (<[ι"PC" := rs !!! ι"PC" + 1]>rs)
      (readNe _ _ _ _ (Ne.symm hn.1)) ((readNe _ _ _ _ (by decide)).trans h₁)
      (by rw [cmap_S]; exact heq) $$ ha
    iintro %rs' %hs %hm ha
    iapply hc $$ %rs' %hs %_
    · exact (map_scramble_insert_l_in _ _ _ _ _ (by simp)).mp hm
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
  unfold clear_mem at hr
  iintro ha hc
  simplify_crun_eq
  rename_i s s' q res heq
  change List DeepAsmInstr at q
  simp only [emit_append,emit_nil,List.nil_append,List.append_nil,List.cons_append]
  iapply sim_Amov ι"R1" (ImmediateOp 0) n true _ e rs s h h' (by decide)
  simp only [op_lookup]
  iapply clear_mem_correct_inv s s' q p' r res n _ e h h' sz (rs !!! r) heq
    (by rw [readNe _ _ _ _ (Ne.symm hn.1),readNe _ _ _ _ (Ne.symm hn.2)])
    (by rw [readNe _ _ _ _ (by decide),readEq]) hn $$ ha
  iintro %rs' %hs %hm ha
  iapply hc $$ %rs' %hs %_ ha
  have hx := map_scramble_mono _ [ι"PC",ι"R1"] _ _ hm (by decide)
  rwa [map_scramble_insert_l_in _ _ _ _ _ (by decide),
    map_scramble_insert_l_in _ _ _ _ _ (by decide)] at hx

end Stack

section Variables

omit pf in
private theorem tmpTouched (r : Ident) (rt : r ∈ tmp_registers ∧ r ≠ ι"PC") :
    r ∈ touched_registers ∧ r ≠ ι"SP" ∧ r ≠ ι"PC" :=
  ⟨List.mem_append_left _ rt.1, fun he => (by decide : ι"SP" ∉ tmp_registers) (he ▸ rt.1), rt.2⟩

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
  simplify_crun_eq
  rename_i s pl q heq hpl
  change List DeepAsmInstr at q
  simp only [emit_append,emit_nil,List.nil_append]
  iunfold cr2a_places_inv at hp
  icases hp with ⟨hp,hrest⟩
  ihave ⟨⟨%av,hv,hl⟩,hp⟩ := (bigSepM_lookup_acc hpl).mp $$ hp
  simp only [hv]
  icases hv with #hv
  cases pl with
  | PReg r' =>
    dsimp only at heq
    simplify_crun_eq
    simp only [List.singleton_append]
    icases hl with ⟨%hr',%ha,%hs⟩
    iapply sim_Amov r (RegisterOp r') _ _ _ _ _ _ _ _ (tmpTouched r rt)
    rw [op_lookup,ha]
    iapply hc $$ %_ %av %trivial hv
    iapply cr2a_places_inv_mono_rs rs _ _ _ _ sz (tmpPreserved _ r _ _ rt.1)
    unfold cr2a_places_inv
    iframe hrest
    iapply hp
    iexists av
    iframe hv
    ipureintro
    exact ⟨hr',rfl,hs⟩
  | PStack slot =>
    dsimp only at heq
    iapply read_stack_correct s s' q p' r res b n slot rs av e h h' sz heq (tmpTouched r rt) $$ hl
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
  ⟨(by decide : variable_registers ⊆ touched_registers) h,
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
  unfold write_var at hr
  iintro hp hv hc
  simplify_crun_eq
  rename_i s pl q heq hpl
  change List DeepAsmInstr at q
  simp only [emit_append,emit_nil,List.nil_append]
  iunfold cr2a_places_inv at hp
  icases hp with ⟨hp,hs,%hsub,%ha,%hb⟩
  ihave ⟨⟨%w,-,hl⟩,hp⟩ := (bigSepM_delete hpl).mp $$ hp
  cases pl with
  | PReg r' =>
    dsimp only at heq
    simplify_crun_eq
    simp only [List.singleton_append]
    icases hl with ⟨%hr',%hw,%hs⟩
    iapply sim_Amov r' (RegisterOp r) _ _ _ _ _ _ _ _ (variableTouched r' hr')
    rw [op_lookup]
    iapply hc $$ %_ %trivial %_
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
        simp only [get?_insert_eq rfl,readEq]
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
        exact ⟨hr'',(readNe _ _ _ _ hn).trans he,hs'⟩
    ipureintro
    refine ⟨hsub,?_,hb⟩
    intro u hu
    by_cases h : r' = u
    · exact Or.inl (h ▸ hs)
    rw [readNe _ _ _ _ h]
    exact ha u hu
  | PStack slot =>
    dsimp only at heq
    iapply write_stack_correct s s' q p' r res b n slot rs w e h h' sz heq $$ hl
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
  cases v <;> rw [translate_val] at hr <;> simplify_crun_eq
  · rw [emit_nil,List.nil_append,static_val_to_val,r2a_val_rel]
    iapply hc $$ %rfl %rfl
  · rw [emit_nil,List.nil_append,static_val_to_val,r2a_val_rel]
    iapply hc $$ %rfl %rfl
  rename_i f s hf
  simp only [emit_append,emit_nil,List.nil_append,static_val_to_val,r2a_val_rel]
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
    | none => iapply @sim_Var _ s _ true n rs h h' _ K x ⟨rfl⟩
    | some v =>
      iapply read_var_correct _ _ _ _ _ _ _ n _ x v _ _ _ _ sz hr rt hx $$ hp
      iintro %pc %av %he hv hp
      iapply hc $$ %pc %av %v %he hv hp
  | VVal v =>
    rw [read_var_val] at hr
    simplify_crun_eq
    rename_i q av heq
    change List DeepAsmInstr at q
    simp only [emit_append,List.append_assoc,List.singleton_append,var_val_to_expr,subst_map]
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
  unfold save_r30 at hr
  iintro hc
  simplify_crun_eq
  rename_i s₁ q slot ha t res s₂ hw
  change List DeepAsmInstr at q t
  simp only [emit_append,emit_nil,List.append_nil,List.append_assoc]
  iapply alloc_stack_correct_slot s s₁ q _ slot _ _ _ _ _ _ ha
  iintro %v %pc %w %he %hz hv
  subst s₁ slot
  iapply write_stack_correct _ s₂ t p' ι"R30" res true n _ _ v _ _ _ _ hw $$ hv
  iintro %he hv
  subst s₂
  simp (disch := decide) only [insert_insert_same,readNe,readEq,hs,hp]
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
    rw [allocate_places] at hr
    simplify_crun_eq
    rw [emit_nil,List.nil_append]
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
      rw [allocate_places] at hr
      simplify_crun_eq
      rename_i a slot s₁ q ha heq
      change List DeepAsmInstr at a q
      simp only [emit_append,emit_nil,List.nil_append,List.append_assoc]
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
      · rw [map_scramble_insert_l_in _ _ _ _ _ (by decide),
          map_scramble_insert_l_in _ _ _ _ _ (by decide)] at hr
        exact hr
    | cons v vars =>
      rw [allocate_places] at hr
      simplify_crun_eq
      rename_i s₁ a slot ha t res s₂ q hw heq
      change List DeepAsmInstr at a t q
      simp only [emit_append,emit_nil,List.nil_append,List.append_assoc]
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
      rw [readNe _ _ _ _ (Ne.symm hreg.2.2),readNe _ _ _ _ h17,readEq,insert_insert_same]
      iapply sim_mono_s _ _ _ _ _ st _ _ _
      iintro %lr %mem hi
      isplit
      · ipureintro; rfl
      isplitl [hi]
      · unfold cr2a_inv cr2a_regs_inv
        iexact hi
      iapply ih st vars s' q r _ heq hvs hn' hu' hd (next _) hlen $$ [hp hz] [hc]
      · iapply addRegister s rs x v _ w hx hv (hn v List.mem_cons_self)
          (fun u hk => hu v u hk List.mem_cons_self) $$ hp hz
      iintro %rs' %hm %hs %hn' %hz' %hr hp
      iapply sim_mono_b _ true _ _ _ _ _ _
      iapply hc $$ %rs' %_ %_ %_ %hz' %_ hp
      · exact PartialMap.subset_trans (subset_insert hx) hm
      · exact fun _ h => hs (List.mem_cons_of_mem _ h)
      · refine map_list_included_cons _ _ _ ?_ hn'
        exact Option.isSome_of_eq_some (hm _ _ (get?_insert_eq rfl))
      · rw [map_scramble_insert_l_in _ _ _ _ _ (by decide),
          map_scramble_insert_l_in _ _ _ _ _ (by decide)] at hr
        exact hr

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
      rw [cmap] at hr
      simplify_crun_eq
      iintro - hp hc
      simp only [emit_append,emit_nil,List.nil_append,List.zip_nil_left,ofList,List.foldr_nil,map_empty_union]
      iapply hc $$ %rs %trivial %(map_scramble_eq _ _) hp
  | cons x xs ih =>
    obtain _|⟨v,vs⟩ := vs
    · cases he
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp hd
    rw [cmap] at hr
    simplify_crun_eq
    rename_i s₁ res s arg t hw s' q vals heq hg
    change List DeepAsmInstr at t q
    rw [(r2a_args_cons _ _ _ _ _ hg).to_eq]
    iintro ⟨hv,ha⟩ hp hc
    simp only [emit_append,emit_nil,List.nil_append,List.append_nil,List.append_assoc]
    iapply write_var_correct v s s₁ t _ arg res true n rs x _ e vm h h' sz hw rfl $$ hp hv
    iintro %rs₁ %hs %hm hp
    subst s₁
    iapply ih s s' q rs₁ vs (<[x := v]>vm) (Nat.succ.inj he) hd (j+1) _ $$ [ha] hp
    · apply (cbind_success _ _ _ _ _ _).mpr
      exact ⟨_,_,_,_,heq,(cret_success _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩,
        (List.append_nil q).symm⟩
    · iapply r2a_args_mono _ _ _ _ _ $$ ha
      apply map_scramble_preserved _ _ _ _ hm
      intro z hz hz'
      have hz' := List.mem_of_mem_drop hz'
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
    rw [initialize_statics] at hr
    simplify_crun_eq
    iintro - hp hc
    simp only [emit_nil,List.nil_append,List.map_nil,List.zip_nil_left,ofList,List.foldr_nil,map_empty_union]
    iapply hc $$ %rs %trivial %(map_scramble_eq _ _) hp
  | cons sv statics ih =>
    obtain _|⟨prov,provs⟩ := provs
    · cases he
    rw [initialize_statics] at hr
    simplify_crun_eq
    rename_i q res s₁ t hw heq
    change List DeepAsmInstr at q t
    have hoff (i : Nat) : statics_offset (sv::statics) (i+1) =
        sv.2 + statics_offset statics i := rfl
    simp only [bigSepL_cons.to_eq, emit_append, List.append_assoc, List.singleton_append, hoff,
      show statics_offset (sv::statics) 0 = 0 from rfl, Int.add_zero, ← Int.add_assoc]
    iintro ⟨hprov,hprovs⟩ hp hc
    iapply ih (base + sv.2) provs s₁ q _ res heq (Nat.succ.inj he) $$ hprovs hp
    iintro %rs₁ %hs %hm hp
    subst s₁
    rw [List.cons_append]
    iapply sim_Amov ι"R0" (ImmediateOp base) _ _ _ _ _ _ _ _ (by decide)
    rw [op_lookup]
    iapply write_var_correct (ValLoc (prov,0) ()) _ s' t p' ι"R0" r _ _ _ sv.1 base
      _ _ _ _ sz hw (by rw [readNe _ _ _ _ (by decide),readEq]) $$ [hp] [hprov]
    · iapply cr2a_places_inv_mono_rs _ _ _ _ _ sz (tmpPreserved _ ι"R0" _ _ (by decide)) $$ hp
    · simp only [r2a_val_rel]
      iexists base
      rw [Int.add_zero]
      iframe
      ipureintro
      rfl
    iintro %rs₂ %hs %hm' hp
    iapply hc $$ %rs₂ %hs %_
    · have hm'' := map_scramble_mono _ (ι"R0" :: ι"PC" :: variable_registers) _ _ hm'
        (fun _ h => List.mem_cons_of_mem _ h)
      rw [map_scramble_insert_l_in _ _ _ _ _ (by simp),
        map_scramble_insert_l_in _ _ _ _ _ (by simp)] at hm''
      exact Trans.trans hm hm''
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
    unfold initialize_locals at hr
    rw [cmap] at hr
    simplify_crun_eq
    iintro hp hc
    simp only [emit_append,emit_nil,List.nil_append,List.map_nil,List.zip_nil_left,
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
    simplify_crun_eq
    rename_i s₃ res _ s' q vals heq s hab a offset s₁ hall s₂ t res' y hcl hw
    change List DeepAsmInstr at q a t y
    dsimp only at ha hv hall hcl hw
    iintro hp hc
    simp only [emit_append,emit_nil,List.nil_append,List.append_nil,List.append_assoc,
      List.singleton_append]
    iapply sim_get_sp
    iintro %hsp
    rw [ite_eq_left hab] at hsp
    iapply alloc_stack_correct _ _ a _ offset _ _ _ _ _ _ sz.toNat hall (by omega)
    iintro %pc %z %hs %ho hm
    subst s₁ offset
    rw [Int.toNat_of_nonneg (Int.le_of_lt hz)]
    rw [List.cons_append,List.append_assoc]
    iapply sim_Aadd ι"R0" ι"SP" _ _ _ _ _ _ _ _ _ (by decide)
    simp (disch := decide) only [readNe,readEq,op_lookup,hsp]
    let addr := pf_sp - (s.s_stacksize : Int) - sz
    iapply clear_mem_correct _ s₂ t _ ι"R0" res' n _ _ _ _ sz addr hcl
      (by rw [readNe _ _ _ _ (by decide),readEq]; unfold addr; omega) (by decide) $$ hm
    iintro %rs₁ %hs %hm ha
    subst s₂
    iapply sim_alloc_shared n true _ _ _ _ h h' sz l addr hl $$ ha
    iintro #hl
    have hval : rs₁ !!! ι"R0" = addr := by
      unfold map_scramble at hm
      rw [← hm _ (by decide),readNe _ _ _ _ (by decide),readEq]
      unfold addr
      omega
    iapply write_var_correct (ValLoc l ()) _ s₃ y _ ι"R0" res true n rs₁ v addr
      _ vm _ _ ssz hw hval $$ [hp] []
    · iapply cr2a_places_inv_mono_rs rs _ _ _ _ _ _ $$ hp
      refine Trans.trans (show map_preserved variable_registers rs _ from ?_)
        (map_scramble_preserved _ variable_registers _ _ hm ?_)
      · simplify_map_list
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
      refine ⟨_,q,vals,_,?_,(cret_success _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩,(List.append_nil q).symm⟩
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
  let body := FreeA (ls.zip sizes)
    (subst_l (vars.map Prod.fst) (List.zipWith ValLoc ls (sizes.map (fun _ => ()))) e)
  ihave hsim := @initialize_locals_correct_inv _ K s vars s' p p' r n body rs vm h' h ls
    (expr_fill K body) ssz ⟨rfl⟩ hr hd ha hpos $$ hp [hc]
  · iintro %rs' %adrs %he %hl %ho %hb ha hp
    iapply hc $$ %rs' %ls %adrs %h' %he %hl %ho %hb ha hp
  iunfold sim at hsim
  iapply hsim $$ %mem %lr %rf %hins hrf hf hi

end Init

end proof

end cr2a_codegen

end DimSum.Examples
