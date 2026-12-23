(* Exercise the two paths through compiler.v 40–44. *)
From dimsum.core Require Import base.
From dimsum.examples Require Import rec asm rec_to_asm2 compiler.monad compiler.codegen compiler.compiler.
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

(* Counterpart of the compiler behavior test in DimSumTest. *)
Definition constant_fn (z : Z) : fndef := {|
  fd_args := [];
  fd_static_vars := [];
  fd_vars := [];
  fd_body := Val (ValNum z);
  fd_static := I;
|}.

Definition constant_code (z : Z) : list deep_asm_instr :=
  [Aload "R17" "SP" (-1); Astore "R30" "SP" (-1);
   Aadd "SP" "SP" (-1); Amov "R0" z; Aadd "SP" "SP" 1;
   Aload "R30" "SP" (-1); Aret].

Example constant_output (z : Z) :
  compile (<["main" := 100]> ∅) 0 (constant_fn z) = CSuccess (constant_code z).
Proof. vm_compute. reflexivity. Qed.

Example constant_refines (z : Z) :
  trefines (asm_mod (deep_to_asm_instrs 100 (constant_code z)))
    (rec_to_asm (list_to_set (seqZ 100 7)) (<["main" := 100]> ∅) ∅ ∅
      (rec_mod (<["main" := constant_fn z]> ∅))).
Proof.
  have Hrange : dom (deep_to_asm_instrs 100 (constant_code z)) =
      (list_to_set (seqZ 100 7) : gset Z).
  { reflexivity. }
  rewrite -Hrange.
  apply: (compile_correct 0); [apply constant_output|done|..]; compute_done.
Qed.
