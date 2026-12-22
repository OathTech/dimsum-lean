module

import DimSum.Examples.Memmove

namespace DimSumTest.Memmove
open DimSum DimSum.Examples DimSum.Examples.Memmove

attribute [local instance] default_rec_label_params

local prefix:max "ι" => Ident.ofString
attribute [local cbv_eval] alloc_saved

-- Compare each instruction list with the compiler at be5a4cc.
example : compile main_f2i 1000 main_rec = CSuccess
    [Aload ι"R17" ι"SP" (-1), Astore ι"R30" ι"SP" (-1), Aload ι"R17" ι"SP" (-2),
     Astore ι"R19" ι"SP" (-2), Aload ι"R17" ι"SP" (-3), Astore ι"R20" ι"SP" (-3),
     Aload ι"R17" ι"SP" (-4), Astore ι"R21" ι"SP" (-4), Aload ι"R17" ι"SP" (-5),
     Astore ι"R22" ι"SP" (-5), Aload ι"R17" ι"SP" (-6), Astore ι"R23" ι"SP" (-6),
     Aload ι"R17" ι"SP" (-7), Astore ι"R24" ι"SP" (-7), Aload ι"R17" ι"SP" (-8),
     Astore ι"R25" ι"SP" (-8), Aload ι"R17" ι"SP" (-9), Astore ι"R26" ι"SP" (-9),
     Aload ι"R17" ι"SP" (-10), Astore ι"R27" ι"SP" (-10), Aload ι"R17" ι"SP" (-11),
     Astore ι"R28" ι"SP" (-11), Aload ι"R17" ι"SP" (-12), Astore ι"R29" ι"SP" (-12),
     Aload ι"R17" ι"SP" (-13), Aload ι"R17" ι"SP" (-14), Aload ι"R17" ι"SP" (-15),
     Aload ι"R17" ι"SP" (-16), Aload ι"R17" ι"SP" (-17), Aload ι"R17" ι"SP" (-18),
     Aload ι"R17" ι"SP" (-19), Aload ι"R17" ι"SP" (-20), Aload ι"R17" ι"SP" (-23),
     Aadd ι"R0" ι"SP" (ImmediateOp (-23)), Amov ι"R1" (ImmediateOp 0), Astore ι"R1" ι"R0" 0,
     Astore ι"R1" ι"R0" 1, Astore ι"R1" ι"R0" 2, Amov ι"R19" (RegisterOp ι"R0"),
     Aadd ι"SP" ι"SP" (ImmediateOp (-23)), Amov ι"R1" (RegisterOp ι"R19"),
     Amov ι"R2" (ImmediateOp 0), Aadd ι"R0" ι"R1" (RegisterOp ι"R2"), Amov ι"R20" (RegisterOp ι"R0"),
     Amov ι"R1" (RegisterOp ι"R20"), Amov ι"R0" (ImmediateOp 1), Astore ι"R0" ι"R1" 0,
     Amov ι"R21" (RegisterOp ι"R0"), Amov ι"R0" (RegisterOp ι"R21"), Amov ι"R22" (RegisterOp ι"R0"),
     Amov ι"R1" (RegisterOp ι"R19"), Amov ι"R2" (ImmediateOp 1), Aadd ι"R0" ι"R1" (RegisterOp ι"R2"),
     Amov ι"R23" (RegisterOp ι"R0"), Amov ι"R1" (RegisterOp ι"R23"), Amov ι"R0" (ImmediateOp 2),
     Astore ι"R0" ι"R1" 0, Amov ι"R24" (RegisterOp ι"R0"), Amov ι"R0" (RegisterOp ι"R24"),
     Amov ι"R25" (RegisterOp ι"R0"), Amov ι"R1" (RegisterOp ι"R19"), Amov ι"R2" (ImmediateOp 1),
     Aadd ι"R0" ι"R1" (RegisterOp ι"R2"), Amov ι"R26" (RegisterOp ι"R0"),
     Amov ι"R1" (RegisterOp ι"R19"), Amov ι"R2" (ImmediateOp 0), Aadd ι"R0" ι"R1" (RegisterOp ι"R2"),
     Amov ι"R27" (RegisterOp ι"R0"), Amov ι"R9" (ImmediateOp 200), Amov ι"R0" (RegisterOp ι"R26"),
     Amov ι"R1" (RegisterOp ι"R27"), Amov ι"R2" (ImmediateOp 2),
     Abranch_link true (RegisterOp ι"R9"), Amov ι"R28" (RegisterOp ι"R0"),
     Amov ι"R0" (RegisterOp ι"R28"), Amov ι"R29" (RegisterOp ι"R0"), Amov ι"R1" (RegisterOp ι"R19"),
     Amov ι"R2" (ImmediateOp 1), Aadd ι"R0" ι"R1" (RegisterOp ι"R2"), Astore ι"R0" ι"SP" 10,
     Aload ι"R1" ι"SP" 10, Aload ι"R0" ι"R1" 0, Astore ι"R0" ι"SP" 9, Amov ι"R9" (ImmediateOp 500),
     Aload ι"R0" ι"SP" 9, Abranch_link true (RegisterOp ι"R9"), Astore ι"R0" ι"SP" 8,
     Aload ι"R0" ι"SP" 8, Astore ι"R0" ι"SP" 7, Amov ι"R1" (RegisterOp ι"R19"),
     Amov ι"R2" (ImmediateOp 2), Aadd ι"R0" ι"R1" (RegisterOp ι"R2"), Astore ι"R0" ι"SP" 6,
     Aload ι"R1" ι"SP" 6, Aload ι"R0" ι"R1" 0, Astore ι"R0" ι"SP" 5, Amov ι"R9" (ImmediateOp 500),
     Aload ι"R0" ι"SP" 5, Abranch_link true (RegisterOp ι"R9"), Astore ι"R0" ι"SP" 4,
     Aload ι"R0" ι"SP" 4, Astore ι"R0" ι"SP" 3, Amov ι"R0" (ImmediateOp 0),
     Aadd ι"SP" ι"SP" (ImmediateOp 23), Aload ι"R29" ι"SP" (-12), Aload ι"R28" ι"SP" (-11),
     Aload ι"R27" ι"SP" (-10), Aload ι"R26" ι"SP" (-9), Aload ι"R25" ι"SP" (-8),
     Aload ι"R24" ι"SP" (-7), Aload ι"R23" ι"SP" (-6), Aload ι"R22" ι"SP" (-5),
     Aload ι"R21" ι"SP" (-4), Aload ι"R20" ι"SP" (-3), Aload ι"R19" ι"SP" (-2),
     Aload ι"R30" ι"SP" (-1), Aret] := by unfold compile; cbv

example : compile main_f2i 2000 memmove_rec = CSuccess
    [Aload ι"R17" ι"SP" (-1), Astore ι"R30" ι"SP" (-1), Aload ι"R17" ι"SP" (-2),
     Astore ι"R19" ι"SP" (-2), Aload ι"R17" ι"SP" (-3), Astore ι"R20" ι"SP" (-3),
     Aload ι"R17" ι"SP" (-4), Astore ι"R21" ι"SP" (-4), Aload ι"R17" ι"SP" (-5),
     Astore ι"R22" ι"SP" (-5), Aload ι"R17" ι"SP" (-6), Astore ι"R23" ι"SP" (-6),
     Aload ι"R17" ι"SP" (-7), Astore ι"R24" ι"SP" (-7), Aload ι"R17" ι"SP" (-8),
     Astore ι"R25" ι"SP" (-8), Aload ι"R17" ι"SP" (-9), Astore ι"R26" ι"SP" (-9),
     Aload ι"R17" ι"SP" (-10), Astore ι"R27" ι"SP" (-10), Aload ι"R17" ι"SP" (-11),
     Astore ι"R28" ι"SP" (-11), Aload ι"R17" ι"SP" (-12), Astore ι"R29" ι"SP" (-12),
     Amov ι"R19" (RegisterOp ι"R0"), Amov ι"R20" (RegisterOp ι"R1"), Amov ι"R21" (RegisterOp ι"R2"),
     Aadd ι"SP" ι"SP" (ImmediateOp (-12)), Amov ι"R9" (ImmediateOp 400),
     Amov ι"R0" (RegisterOp ι"R19"), Amov ι"R1" (RegisterOp ι"R20"),
     Abranch_link true (RegisterOp ι"R9"), Amov ι"R22" (RegisterOp ι"R0"),
     Amov ι"R0" (RegisterOp ι"R22"), Abranch_eq false (ImmediateOp 12) ι"R0" (ImmediateOp 0),
     Amov ι"R9" (ImmediateOp 300), Amov ι"R0" (RegisterOp ι"R19"), Amov ι"R1" (RegisterOp ι"R20"),
     Amov ι"R2" (RegisterOp ι"R21"), Amov ι"R3" (ImmediateOp 1),
     Abranch_link true (RegisterOp ι"R9"), Amov ι"R23" (RegisterOp ι"R0"),
     Amov ι"R0" (RegisterOp ι"R23"), Amov ι"R29" (RegisterOp ι"R0"), Amov ι"R0" (RegisterOp ι"R29"),
     Abranch false (ImmediateOp 27), Amov ι"R1" (RegisterOp ι"R21"), Amov ι"R2" (ImmediateOp (-1)),
     Aadd ι"R0" ι"R1" (RegisterOp ι"R2"), Amov ι"R24" (RegisterOp ι"R0"),
     Amov ι"R1" (RegisterOp ι"R19"), Amov ι"R2" (RegisterOp ι"R24"),
     Aadd ι"R0" ι"R1" (RegisterOp ι"R2"), Amov ι"R25" (RegisterOp ι"R0"),
     Amov ι"R1" (RegisterOp ι"R21"), Amov ι"R2" (ImmediateOp (-1)),
     Aadd ι"R0" ι"R1" (RegisterOp ι"R2"), Amov ι"R26" (RegisterOp ι"R0"),
     Amov ι"R1" (RegisterOp ι"R20"), Amov ι"R2" (RegisterOp ι"R26"),
     Aadd ι"R0" ι"R1" (RegisterOp ι"R2"), Amov ι"R27" (RegisterOp ι"R0"),
     Amov ι"R9" (ImmediateOp 300), Amov ι"R0" (RegisterOp ι"R25"), Amov ι"R1" (RegisterOp ι"R27"),
     Amov ι"R2" (RegisterOp ι"R21"), Amov ι"R3" (ImmediateOp (-1)),
     Abranch_link true (RegisterOp ι"R9"), Amov ι"R28" (RegisterOp ι"R0"),
     Amov ι"R0" (RegisterOp ι"R28"), Amov ι"R29" (RegisterOp ι"R0"), Amov ι"R0" (RegisterOp ι"R29"),
     Aadd ι"SP" ι"SP" (ImmediateOp 12), Aload ι"R29" ι"SP" (-12), Aload ι"R28" ι"SP" (-11),
     Aload ι"R27" ι"SP" (-10), Aload ι"R26" ι"SP" (-9), Aload ι"R25" ι"SP" (-8),
     Aload ι"R24" ι"SP" (-7), Aload ι"R23" ι"SP" (-6), Aload ι"R22" ι"SP" (-5),
     Aload ι"R21" ι"SP" (-4), Aload ι"R20" ι"SP" (-3), Aload ι"R19" ι"SP" (-2),
     Aload ι"R30" ι"SP" (-1), Aret] := by unfold compile; cbv

example : compile main_f2i 3000 memcpy_rec = CSuccess
    [Aload ι"R17" ι"SP" (-1), Astore ι"R30" ι"SP" (-1), Aload ι"R17" ι"SP" (-2),
     Astore ι"R19" ι"SP" (-2), Aload ι"R17" ι"SP" (-3), Astore ι"R20" ι"SP" (-3),
     Aload ι"R17" ι"SP" (-4), Astore ι"R21" ι"SP" (-4), Aload ι"R17" ι"SP" (-5),
     Astore ι"R22" ι"SP" (-5), Aload ι"R17" ι"SP" (-6), Astore ι"R23" ι"SP" (-6),
     Aload ι"R17" ι"SP" (-7), Astore ι"R24" ι"SP" (-7), Aload ι"R17" ι"SP" (-8),
     Astore ι"R25" ι"SP" (-8), Aload ι"R17" ι"SP" (-9), Astore ι"R26" ι"SP" (-9),
     Aload ι"R17" ι"SP" (-10), Astore ι"R27" ι"SP" (-10), Aload ι"R17" ι"SP" (-11),
     Astore ι"R28" ι"SP" (-11), Aload ι"R17" ι"SP" (-12), Astore ι"R29" ι"SP" (-12),
     Aload ι"R17" ι"SP" (-13), Aload ι"R17" ι"SP" (-14), Amov ι"R19" (RegisterOp ι"R0"),
     Amov ι"R20" (RegisterOp ι"R1"), Amov ι"R21" (RegisterOp ι"R2"), Amov ι"R22" (RegisterOp ι"R3"),
     Aadd ι"SP" ι"SP" (ImmediateOp (-14)), Amov ι"R1" (ImmediateOp 0),
     Amov ι"R2" (RegisterOp ι"R21"), Aslt ι"R0" ι"R1" (RegisterOp ι"R2"),
     Amov ι"R23" (RegisterOp ι"R0"), Amov ι"R0" (RegisterOp ι"R23"),
     Abranch_eq false (ImmediateOp 33) ι"R0" (ImmediateOp 0), Amov ι"R1" (RegisterOp ι"R20"),
     Aload ι"R0" ι"R1" 0, Amov ι"R24" (RegisterOp ι"R0"), Amov ι"R1" (RegisterOp ι"R19"),
     Amov ι"R0" (RegisterOp ι"R24"), Astore ι"R0" ι"R1" 0, Amov ι"R25" (RegisterOp ι"R0"),
     Amov ι"R0" (RegisterOp ι"R25"), Amov ι"R26" (RegisterOp ι"R0"), Amov ι"R1" (RegisterOp ι"R19"),
     Amov ι"R2" (RegisterOp ι"R22"), Aadd ι"R0" ι"R1" (RegisterOp ι"R2"),
     Amov ι"R27" (RegisterOp ι"R0"), Amov ι"R1" (RegisterOp ι"R20"), Amov ι"R2" (RegisterOp ι"R22"),
     Aadd ι"R0" ι"R1" (RegisterOp ι"R2"), Amov ι"R28" (RegisterOp ι"R0"),
     Amov ι"R1" (RegisterOp ι"R21"), Amov ι"R2" (ImmediateOp (-1)),
     Aadd ι"R0" ι"R1" (RegisterOp ι"R2"), Amov ι"R29" (RegisterOp ι"R0"),
     Amov ι"R9" (ImmediateOp 300), Amov ι"R0" (RegisterOp ι"R27"), Amov ι"R1" (RegisterOp ι"R28"),
     Amov ι"R2" (RegisterOp ι"R29"), Amov ι"R3" (RegisterOp ι"R22"),
     Abranch_link true (RegisterOp ι"R9"), Astore ι"R0" ι"SP" 1, Aload ι"R0" ι"SP" 1,
     Astore ι"R0" ι"SP" 0, Aload ι"R0" ι"SP" 0, Abranch false (ImmediateOp 4),
     Amov ι"R0" (ImmediateOp 0), Astore ι"R0" ι"SP" 0, Aload ι"R0" ι"SP" 0,
     Aadd ι"SP" ι"SP" (ImmediateOp 14), Aload ι"R29" ι"SP" (-12), Aload ι"R28" ι"SP" (-11),
     Aload ι"R27" ι"SP" (-10), Aload ι"R26" ι"SP" (-9), Aload ι"R25" ι"SP" (-8),
     Aload ι"R24" ι"SP" (-7), Aload ι"R23" ι"SP" (-6), Aload ι"R22" ι"SP" (-5),
     Aload ι"R21" ι"SP" (-4), Aload ι"R20" ι"SP" (-3), Aload ι"R19" ι"SP" (-2),
     Aload ι"R30" ι"SP" (-1), Aret] := by unfold compile; cbv

#print axioms locle_asm_refines_spec_strong
#print axioms locle_spec_strong_refines_spec
#print axioms locle_asm_refines_spec
#print axioms main_ok
#print axioms memmove_ok
#print axioms memcpy_ok
#print axioms main_asm_refines_rec
#print axioms memmove_asm_refines_rec
#print axioms memcpy_asm_refines_rec
#print axioms memcpy_spec
#print axioms memmove_refines_spec
#print axioms main_refines_spec
#print axioms top_level_refines_spec
#print axioms complete_refinement

end DimSumTest.Memmove
