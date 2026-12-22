module

import DimSum.Examples.Compiler.Compiler
import DimSum.Examples.Compiler.Linearize
import DimSum.Examples.Rec
import DimSum.Examples.Asm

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
