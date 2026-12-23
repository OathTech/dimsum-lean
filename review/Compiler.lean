module

import DimSum.Examples.Compiler.Compiler
import DimSum.Examples.Compiler.Linearize
import DimSum.Examples.Rec
import DimSum.Examples.Asm
import DimSumTest.Examples.Compiler.Behavior

open DimSum DimSum.Examples DimSum.Examples.cr2a_test Iris.Std
attribute [local instance] default_rec_label_params

local prefix:max "ι" => Ident.ofString

-- The linearizer uses an empty proposition, code generation uses data.
theorem no_linear_error : ¬ cr2a_linearize.Error := fun e => nomatch e
def linear_result : Type := CompilerSuccess cr2a_linearize.Error LFnDef
def codegen_result : Type := CompilerSuccess cr2a_codegen.Error (List DeepAsmInstr)
def final_result : Type := CompilerSuccess CompileError (List DeepAsmInstr)

theorem unresolved :
    compile ∅ 9999 test_fn_1 = CError (CodegenError (cr2a_codegen.UnknownFunction ι"f")) := by
  cbv

-- The upstream helper returns [] on this input. Lean requires success.
/--
error: could not synthesize default value for parameter 'ok' using tactics
---
error: unsolved goals
⊢ False
-/
#guard_msgs in
def missing : List DeepAsmInstr := r2a_compile ∅ 9999 test_fn_1

example : ¬ ∃ ins, compile ∅ 9999 test_fn_1 = CSuccess ins := by
  simp [unresolved]

def sumTable : GMap Ident Int := <[ι"sum" := 100]> ∅
def sumCode : List DeepAsmInstr := r2a_compile sumTable 9999 test_sum
theorem sum_result : compile sumTable 9999 test_sum = CSuccess sumCode :=
  r2a_compile_success _ _ _

example : sumCode.length = 55 := by
  have h : List.length <$> compile sumTable 9999 test_sum = CSuccess 55 := by cbv
  rw [sum_result] at h
  exact CompilerSuccess.CSuccess.inj h

-- State the two Rocq checks explicitly against the Lean behavior test.
-- The Lean proof also rules out every different result.
open DimSumTest.Compiler.Behavior

example (z : Int) :
    compile (<[ι"main" := 100]>∅) 0 ⟨[],[],[],Val (ValNum z),rfl⟩ =
    CSuccess [Aload ι"R17" ι"SP" (-1), Astore ι"R30" ι"SP" (-1),
      Aadd ι"SP" ι"SP" (ImmediateOp (-1)), Amov ι"R0" (ImmediateOp z),
      Aadd ι"SP" ι"SP" (ImmediateOp 1), Aload ι"R30" ι"SP" (-1), Aret] :=
  compiled z

example (z w : Int) :
    trefines (binary z)
      (rec_to_asm (LawfulSet.ofList (seqZ 100 7)) (<[ι"main" := 100]>∅) ∅ ∅
        (rec_mod (<[ι"main" := ⟨[],[],[],Val (ValNum w),rfl⟩]>∅))) ↔ z = w :=
  wrapper_refines_iff z w
