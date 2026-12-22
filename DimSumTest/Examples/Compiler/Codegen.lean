module

import DimSum.Examples.Compiler.Codegen

namespace DimSumTest.Compiler.Codegen
open DimSum DimSum.Examples Iris.Std Iris.Std.PartialMap

attribute [local instance] default_rec_label_params
local prefix:max "ι" => Ident.ofString
open cr2a_codegen

-- The storage tree's lexicographic order would give [0,1,2].
example : s_stack_places (<[ι"PC" := PStack 0]> (<[ι"R30" := PStack 1]>
    (<[ι"R0" := PReg ι"SP"]> (<[ι"SP" := PStack 2]> ∅)))) = [2,1,0] := rfl

-- Exact code from the three computations ending in Abort at 327, 351 and 374.

example :
    let x := crun (initial_state ∅ 1000) (pass test_fn.fd_args test_fn.fd_vars [(ι"s",1337)] test_fn_expr)
    (x.c_prog, x.c_result) =
      ([Aload ι"R17" ι"SP" (-1), Astore ι"R30" ι"SP" (-1), Aload ι"R17" ι"SP" (-2),
    Astore ι"R19" ι"SP" (-2), Aload ι"R17" ι"SP" (-3), Astore ι"R20" ι"SP" (-3),
    Aload ι"R17" ι"SP" (-4), Astore ι"R21" ι"SP" (-4), Aload ι"R17" ι"SP" (-5),
    Astore ι"R22" ι"SP" (-5), Aload ι"R17" ι"SP" (-6), Astore ι"R23" ι"SP" (-6),
    Amov ι"R19" ι"R0", Amov ι"R20" ι"R1", Aload ι"R17" ι"SP" (-7),
    Aadd ι"R0" ι"SP" (ImmediateOp (-7)), Amov ι"R1" (ImmediateOp 0), Astore ι"R1" ι"R0" 0,
    Amov ι"R22" ι"R0", Amov ι"R0" (ImmediateOp 1000), Amov ι"R21" ι"R0", Aadd ι"SP" ι"SP" (ImmediateOp (-7)),
    Amov ι"R1" ι"R19", Amov ι"R2" ι"R20", Aadd ι"R0" ι"R1" ι"R2",
    Amov ι"R23" ι"R0", Amov ι"R1" ι"R23", Amov ι"R2" ι"R22", Aadd ι"R0" ι"R1" ι"R2",
    Amov ι"R23" ι"R0", Amov ι"R1" ι"R19", Amov ι"R2" ι"R23", Aadd ι"R0" ι"R1" ι"R2",
    Aadd ι"SP" ι"SP" (ImmediateOp 7), Aload ι"R23" ι"SP" (-6), Aload ι"R22" ι"SP" (-5),
    Aload ι"R21" ι"SP" (-4), Aload ι"R20" ι"SP" (-3), Aload ι"R19" ι"SP" (-2),
    Aload ι"R30" ι"SP" (-1), Aret], CSuccess ()) := by cbv

example :
    let x := crun (initial_state ∅ 1000) (pass test2_fn.fd_args test2_fn.fd_vars [] test2_fn_expr)
    (x.c_prog, x.c_result) =
      ([Aload ι"R17" ι"SP" (-1), Astore ι"R30" ι"SP" (-1), Aload ι"R17" ι"SP" (-2), Astore ι"R19" ι"SP" (-2),
   Aload ι"R17" ι"SP" (-3), Astore ι"R20" ι"SP" (-3), Amov ι"R19" ι"R0", Amov ι"R20" ι"R1", Aadd ι"SP" ι"SP" (ImmediateOp (-3)),
   Amov ι"R0" ι"R19", Abranch_eq false (ImmediateOp 7) ι"R0" (ImmediateOp 0), Amov ι"R0" ι"R20", Abranch_eq false (ImmediateOp 3) ι"R0" (ImmediateOp 0),
   Amov ι"R0" (ImmediateOp 1), Abranch false (ImmediateOp 2), Amov ι"R0" (ImmediateOp 2), Abranch false (ImmediateOp 6), Amov ι"R0" ι"R20", Abranch_eq false (ImmediateOp 3) ι"R0" (ImmediateOp 0),
   Amov ι"R0" (ImmediateOp 3), Abranch false (ImmediateOp 2), Amov ι"R0" (ImmediateOp 4), Aadd ι"SP" ι"SP" (ImmediateOp 3), Aload ι"R20" ι"SP" (-3),
   Aload ι"R19" ι"SP" (-2), Aload ι"R30" ι"SP" (-1), Aret], CSuccess ()) := by cbv

example :
    let x := crun (initial_state (<[ι"test3" := 100]>∅) 1000) (pass test3_fn.fd_args test3_fn.fd_vars [] test3_fn_expr)
    (x.c_prog, x.c_result) =
      ([Aload ι"R17" ι"SP" (-1), Astore ι"R30" ι"SP" (-1), Aload ι"R17" ι"SP" (-2), Astore ι"R19" ι"SP" (-2),
   Aload ι"R17" ι"SP" (-3), Astore ι"R20" ι"SP" (-3), Aload ι"R17" ι"SP" (-4), Astore ι"R21" ι"SP" (-4),
   Amov ι"R19" ι"R0", Amov ι"R20" ι"R1", Aadd ι"SP" ι"SP" (ImmediateOp (-4)), Amov ι"R9" (ImmediateOp 100), Amov ι"R0" ι"R19", Amov ι"R1" (ImmediateOp 1),
   Abranch_link true ι"R9",
   Amov ι"R21" ι"R0", Amov ι"R0" ι"R21", Aadd ι"SP" ι"SP" (ImmediateOp 4), Aload ι"R21" ι"SP" (-4),
   Aload ι"R20" ι"SP" (-3), Aload ι"R19" ι"SP" (-2), Aload ι"R30" ι"SP" (-1), Aret], CSuccess ()) := by cbv

-- Additional checks of the exceptional exits and the spill path.
example : (crun (initial_state ∅ 0) (alloc_stack 4097)).c_result =
    CError (AllocationTooLarge 4097) := by cbv

example : (crun (initial_state ∅ 0) (read_var ι"R1" ι"x")).c_result =
    CError (UnboundVariable ι"x") := by cbv

example : (crun (initial_state ∅ 0) (translate_val (StaticValFn ι"f"))).c_result =
    CError (UnknownFunction ι"f") := by cbv

example : (crun (initial_state ∅ 0) (translate_args 9 [VVar ι"a"])).c_result =
    CError TooManyArgs := by cbv

example : (crun (initial_state ∅ 0) (move_sp true)).c_result =
    CError (AssertionFailed ι"move_sp: already at the right place") := by cbv

example : (crun (initial_state ∅ 0) (allocate_places [ι"a",ι"b"] [ι"R19"])).c_state.s_places !! ι"b" =
    some (PStack 1) := by cbv

example : remove_dups [ι"a",ι"b",ι"a"] = [ι"b",ι"a"] := by cbv

#print axioms alloc_saved
#print axioms translate_let
#print axioms statics_offset_app_length
#print axioms statics_offset_ge_0
#print axioms statics_offset_ext
#print axioms s_stack_places_insert

#print axioms cr2a_codegen.stack_slot_uninit_to_uninit
#print axioms cr2a_codegen.cr2a_regs_inv_mono_insert_l
#print axioms cr2a_codegen.cr2a_places_inv_mono_rs
#print axioms cr2a_codegen.cr2a_places_inv_mono_sz
#print axioms cr2a_codegen.to_sim
#print axioms cr2a_codegen.sim_mono_s
#print axioms cr2a_codegen.sim_mono_b
#print axioms cr2a_codegen.sim_get_sp
#print axioms cr2a_codegen.sim_alloc_shared
#print axioms cr2a_codegen.sim_Amov
#print axioms cr2a_codegen.sim_Aadd
#print axioms cr2a_codegen.sim_Astore
#print axioms cr2a_codegen.sim_Var
#print axioms cr2a_codegen.move_sp_correct
#print axioms cr2a_codegen.alloc_stack_correct
#print axioms cr2a_codegen.alloc_stack_correct_slot
#print axioms cr2a_codegen.read_stack_correct
#print axioms cr2a_codegen.write_stack_correct
#print axioms cr2a_codegen.clear_mem_correct
#print axioms cr2a_codegen.read_var_correct
#print axioms cr2a_codegen.write_var_correct
#print axioms cr2a_codegen.translate_val_correct
#print axioms cr2a_codegen.read_var_val_correct
#print axioms cr2a_codegen.save_r30_correct

#print axioms cr2a_codegen.allocate_places_correct
#print axioms cr2a_codegen.initialize_args_correct
#print axioms cr2a_codegen.initialize_statics_correct
#print axioms cr2a_codegen.initialize_locals_correct_inv
#print axioms cr2a_codegen.initialize_locals_correct

#print axioms cr2a_codegen.translate_args_correct
#print axioms cr2a_codegen.translate_lexpr_op_correct
#print axioms cr2a_codegen.translate_lexpr_correct
#print axioms cr2a_codegen.restore_callee_save_registers_correct

#print axioms cr2a_codegen.sim_intro
#print axioms cr2a_codegen.init_mem_statics_lookup_Some
#print axioms cr2a_codegen.init_mem_statics_app
#print axioms cr2a_codegen.init_mem_statics_share

#print axioms cr2a_codegen.pass_correct
#print axioms cr2a_codegen.pass_fn_correct

end DimSumTest.Compiler.Codegen
