module

public import DimSum.Examples.Compiler.Compiler

@[expose] public section

namespace DimSumTest.Compiler.Pipeline
open DimSum DimSum.Examples Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap

open cr2a_test
attribute [local instance] default_rec_label_params
local prefix:max "ι" => Ident.ofString

-- Vertical composition is a proof dependency of the pipeline.
example : True := by
  fail_if_success let _ := @DimSum.Examples.r2a_bij_vertical_N.{0}
  let _ := @DimSum.Examples.compile_correct.{0}
  trivial

-- The seven computations in compiler/compiler.v all end in Abort.
example : compile_ssa test_fn_1 =
  { sfd_args := [ι"x$0"],
    sfd_static_vars := [(ι"s$1", 42)],
    sfd_vars := [(ι"y$2", 1)],
    sfd_body :=
      SBinOp (SBinOp (SVar ι"x$0") OffsetOp (SVal (StaticValNum 2))) AddOp
        (SCall (SVal (StaticValFn ι"f")) [SLoad (SVar ι"x$0"), SLoad (SVar ι"y$2"), SVal (StaticValNum 1)]) } := by cbv

example : compile_linear test_fn_1 =
  CSuccess
    { lfd_args := [ι"x$0"],
      lfd_static_vars := [(ι"s$1", 42)],
      lfd_vars := [(ι"y$2", 1)],
      lfd_body :=
        LLetE ι"$0$" (LBinOp (VVar ι"x$0") OffsetOp (VVal (StaticValNum 2)))
          (LLetE ι"$1$" (LLoad (VVar ι"x$0"))
             (LLetE ι"$2$" (LLoad (VVar ι"y$2"))
                (LLetE ι"$3$" (LCall (VVal (StaticValFn ι"f")) [VVar ι"$1$", VVar ι"$2$", VVal (StaticValNum 1)])
                   (LLetE ι"$4$" (LBinOp (VVar ι"$0$") AddOp (VVar ι"$3$")) (LEnd (LVarVal (VVar ι"$4$"))))))) } := by cbv

example : compile_mem2reg test_fn_1 =
  CSuccess
    { lfd_args := [ι"x$0"],
      lfd_static_vars := [(ι"s$1", 42)],
      lfd_vars := [],
      lfd_body :=
        LLetE ι"y$2" (LVarVal (VVal (StaticValNum 0)))
          (LLetE ι"$0$" (LBinOp (VVar ι"x$0") OffsetOp (VVal (StaticValNum 2)))
             (LLetE ι"$1$" (LLoad (VVar ι"x$0"))
                (LLetE ι"$2$" (LVarVal (VVar ι"y$2"))
                   (LLetE ι"$3$" (LCall (VVal (StaticValFn ι"f")) [VVar ι"$1$", VVar ι"$2$", VVal (StaticValNum 1)])
                      (LLetE ι"$4$" (LBinOp (VVar ι"$0$") AddOp (VVar ι"$3$")) (LEnd (LVarVal (VVar ι"$4$")))))))) } := by cbv

example : compile (<[ι"f" := 100]> ∅) 9999 test_fn_1 =
  CSuccess
    [Aload ι"R17" ι"SP" (-1), Astore ι"R30" ι"SP" (-1),
     Aload ι"R17" ι"SP" (-2), Astore ι"R19" ι"SP" (-2),
     Aload ι"R17" ι"SP" (-3), Astore ι"R20" ι"SP" (-3),
     Aload ι"R17" ι"SP" (-4), Astore ι"R21" ι"SP" (-4),
     Aload ι"R17" ι"SP" (-5), Astore ι"R22" ι"SP" (-5),
     Aload ι"R17" ι"SP" (-6), Astore ι"R23" ι"SP" (-6),
     Aload ι"R17" ι"SP" (-7), Astore ι"R24" ι"SP" (-7),
     Aload ι"R17" ι"SP" (-8), Astore ι"R25" ι"SP" (-8),
     Aload ι"R17" ι"SP" (-9), Astore ι"R26" ι"SP" (-9),
     Amov ι"R19" ι"R0", Amov ι"R0" (ImmediateOp 9999), Amov ι"R20" ι"R0",
     Aadd ι"SP" ι"SP" (ImmediateOp (-9)), Amov ι"R0" (ImmediateOp 0), Amov ι"R21" ι"R0",
     Amov ι"R1" ι"R19", Amov ι"R2" (ImmediateOp 2), Aadd ι"R0" ι"R1" ι"R2",
     Amov ι"R22" ι"R0", Amov ι"R1" ι"R19", Aload ι"R0" ι"R1" 0,
     Amov ι"R23" ι"R0", Amov ι"R0" ι"R21", Amov ι"R24" ι"R0",
     Amov ι"R9" (ImmediateOp 100), Amov ι"R0" ι"R23", Amov ι"R1" ι"R24",
     Amov ι"R2" (ImmediateOp 1), Abranch_link true ι"R9", Amov ι"R25" ι"R0",
     Amov ι"R1" ι"R22", Amov ι"R2" ι"R25", Aadd ι"R0" ι"R1" ι"R2",
     Amov ι"R26" ι"R0", Amov ι"R0" ι"R26", Aadd ι"SP" ι"SP" (ImmediateOp 9),
     Aload ι"R26" ι"SP" (-9), Aload ι"R25" ι"SP" (-8),
     Aload ι"R24" ι"SP" (-7), Aload ι"R23" ι"SP" (-6),
     Aload ι"R22" ι"SP" (-5), Aload ι"R21" ι"SP" (-4),
     Aload ι"R20" ι"SP" (-3), Aload ι"R19" ι"SP" (-2),
     Aload ι"R30" ι"SP" (-1), Aret] := by cbv

example : compile_ssa test_sum =
  { sfd_args := [ι"n$0"],
    sfd_static_vars := [],
    sfd_vars := [],
    sfd_body :=
      SIf (SBinOp (SVar ι"n$0") EqOp (SVal (StaticValNum 0))) (SVal (StaticValNum 0))
        (SLetE ι"rec$1" (SCall (SVal (StaticValFn ι"sum")) [SBinOp (SVar ι"n$0") AddOp (SVal (StaticValNum (-1)))])
           (SBinOp (SVar ι"n$0") AddOp (SVar ι"rec$1"))) } := by cbv

example : compile_linear test_sum =
 CSuccess
    { lfd_args := [ι"n$0"],
      lfd_static_vars := [],
      lfd_vars := [],
      lfd_body :=
        LLetE ι"$0$" (LBinOp (VVar ι"n$0") EqOp (VVal (StaticValNum 0)))
          (LIf (LVarVal (VVar ι"$0$"))
             (LLetE ι"$4$" (LVarVal (VVal (StaticValNum 0))) (LEnd (LVarVal (VVar ι"$4$"))))
             (LLetE ι"$1$" (LBinOp (VVar ι"n$0") AddOp (VVal (StaticValNum (-1))))
                (LLetE ι"$2$" (LCall (VVal (StaticValFn ι"sum")) [VVar ι"$1$"])
                   (LLetE ι"rec$1" (LVarVal (VVar ι"$2$"))
                      (LLetE ι"$3$" (LBinOp (VVar ι"n$0") AddOp (VVar ι"rec$1"))
                         (LLetE ι"$4$" (LVarVal (VVar ι"$3$")) (LEnd (LVarVal (VVar ι"$4$"))))))))) } := by cbv

private theorem sum_output : compile (<[ι"sum" := 100]> ∅) 9999 test_sum =
  CSuccess
    [Aload ι"R17" ι"SP" (-1), Astore ι"R30" ι"SP" (-1), Aload ι"R17" ι"SP" (-2),
     Astore ι"R19" ι"SP" (-2), Aload ι"R17" ι"SP" (-3), Astore ι"R20" ι"SP" (-3),
     Aload ι"R17" ι"SP" (-4), Astore ι"R21" ι"SP" (-4), Aload ι"R17" ι"SP" (-5),
     Astore ι"R22" ι"SP" (-5), Aload ι"R17" ι"SP" (-6), Astore ι"R23" ι"SP" (-6),
     Aload ι"R17" ι"SP" (-7), Astore ι"R24" ι"SP" (-7), Aload ι"R17" ι"SP" (-8),
     Astore ι"R25" ι"SP" (-8), Amov ι"R19" ι"R0", Aadd ι"SP" ι"SP" (ImmediateOp (-8)), Amov ι"R1" ι"R19",
     Amov ι"R2" (ImmediateOp 0), Aseq ι"R0" ι"R1" ι"R2", Amov ι"R20" ι"R0", Amov ι"R0" ι"R20",
     Abranch_eq false (ImmediateOp 5) ι"R0" (ImmediateOp 0), Amov ι"R0" (ImmediateOp 0), Amov ι"R25" ι"R0", Amov ι"R0" ι"R25",
     Abranch false (ImmediateOp 18), Amov ι"R1" ι"R19", Amov ι"R2" (ImmediateOp (-1)), Aadd ι"R0" ι"R1" ι"R2",
     Amov ι"R21" ι"R0", Amov ι"R9" (ImmediateOp 100), Amov ι"R0" ι"R21", Abranch_link true ι"R9",
     Amov ι"R22" ι"R0", Amov ι"R0" ι"R22", Amov ι"R23" ι"R0", Amov ι"R1" ι"R19",
     Amov ι"R2" ι"R23", Aadd ι"R0" ι"R1" ι"R2", Amov ι"R24" ι"R0", Amov ι"R0" ι"R24",
     Amov ι"R25" ι"R0", Amov ι"R0" ι"R25", Aadd ι"SP" ι"SP" (ImmediateOp 8), Aload ι"R25" ι"SP" (-8),
     Aload ι"R24" ι"SP" (-7), Aload ι"R23" ι"SP" (-6), Aload ι"R22" ι"SP" (-5),
     Aload ι"R21" ι"SP" (-4), Aload ι"R20" ι"SP" (-3), Aload ι"R19" ι"SP" (-2),
     Aload ι"R30" ι"SP" (-1), Aret] := by cbv

-- Check that an unresolved symbol propagates through the full pipeline.
example : compile ∅ 9999 test_fn_1 = CError (CodegenError (cr2a_codegen.UnknownFunction ι"f")) := by cbv

#print axioms tmp_var_ne_ssa_var
#print axioms compile_correct

-- A separate Lean application of the end-to-end theorem to the recursive example.
def sumTable : GMap Ident Int := <[ι"sum" := 100]>∅
def sumCode := r2a_compile sumTable 9999 test_sum
def sumIns := deep_to_asm_instrs 100 sumCode

private theorem sumCode_eq : compile sumTable 9999 test_sum = CSuccess sumCode :=
  r2a_compile_success _ _ _

theorem sum_refines :
    trefines (asm_mod.{0} sumIns)
      (rec_to_asm (FiniteMap.dom_set sumIns) sumTable
        (cr2a_codegen.init_mem_statics 9999 test_sum.fd_static_vars)
        (fd_init_heap ι"sum" test_sum.fd_static_vars) (rec_mod (<[ι"sum" := test_sum]>∅))) := by
  refine compile_correct 9999 _ _ _ sumCode _ 100 _ _
    sumCode_eq rfl (get?_insert_eq rfl) ?_ ?_ rfl rfl
  · intro f pc h
    simp only [sumTable,get?_insert_some_iff,get?_empty,reduceCtorEq,and_false,or_false] at h
    obtain ⟨rfl,rfl⟩ := h
    have hl : 0 < sumCode.length := by
      rw [CompilerSuccess.CSuccess.inj (sumCode_eq.symm.trans sum_output)]
      decide
    have he : (sumIns !! 100).isSome :=
      (deep_to_asm_instrs_is_Some 100 sumCode 100).mpr ⟨Int.le_refl _,by omega⟩
    simp [Option.ne_none_iff_isSome.mpr he]
  · simp [test_sum]

#print axioms r2a_compile_success
#print axioms sum_refines

end DimSumTest.Compiler.Pipeline
