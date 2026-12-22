(* Exercise the two paths through compiler.v 40–44. *)
From dimsum.core Require Import base.
From dimsum.examples Require Import rec asm compiler.monad compiler.codegen compiler.compiler.
From dimsum.examples.compiler Require Import linearize linear_rec.
Import cr2a_test.
Open Scope Z_scope.
Open Scope string_scope.

(* The linearizer uses an empty proposition, code generation uses data. *)
Definition no_linear_error : ~ cr2a_linearize.error := fun e => match e with end.
Definition linear_result : Set := compiler_success cr2a_linearize.error lfndef.
Definition codegen_result : Set := compiler_success cr2a_codegen.error (list deep_asm_instr).
Definition final_result : Set := compiler_success compile_error (list deep_asm_instr).

Example unresolved :
  compile ∅ 9999 test_fn_1 = CError (CodegenError (cr2a_codegen.UnknownFunction "f")).
Proof. vm_compute. reflexivity. Qed.

Definition missing : list deep_asm_instr :=
  ltac:(r2a_compile (∅ : gmap string Z) 9999 test_fn_1).
Example missing_code : missing = [] := eq_refl.

Definition sum_table : gmap string Z := <["sum" := 100]> ∅.
Definition sum_code : list deep_asm_instr := ltac:(r2a_compile sum_table 9999 test_sum).
Example sum_result : compile sum_table 9999 test_sum = CSuccess sum_code.
Proof. vm_compute. reflexivity. Qed.
Example sum_length : length sum_code = 55%nat := eq_refl.
