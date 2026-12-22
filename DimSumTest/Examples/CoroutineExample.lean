module

import DimSum.Examples.CoroutineExample

namespace DimSumTest.CoroutineExample
open DimSum DimSum.Examples DimSum.Examples.CoroutineExample

attribute [local instance] default_rec_label_params

local prefix:max "ι" => Ident.ofString

-- The two instruction sequences computed by Rocq at be5a4cc.
example : compile all_f2i 1000 stream_rec = CSuccess
    [Aload ι"R17" ι"SP" (-1), Astore ι"R30" ι"SP" (-1), Aload ι"R17" ι"SP" (-2),
     Astore ι"R19" ι"SP" (-2), Aload ι"R17" ι"SP" (-3), Astore ι"R20" ι"SP" (-3),
     Aload ι"R17" ι"SP" (-4), Astore ι"R21" ι"SP" (-4), Aload ι"R17" ι"SP" (-5),
     Astore ι"R22" ι"SP" (-5), Aload ι"R17" ι"SP" (-6), Astore ι"R23" ι"SP" (-6),
     Amov ι"R19" (RegisterOp ι"R0"), Aadd ι"SP" ι"SP" (ImmediateOp (-6)),
     Amov ι"R9" (ImmediateOp 2000), Amov ι"R0" (RegisterOp ι"R19"),
     Abranch_link true (RegisterOp ι"R9"), Amov ι"R20" (RegisterOp ι"R0"),
     Amov ι"R0" (RegisterOp ι"R20"), Amov ι"R21" (RegisterOp ι"R0"), Amov ι"R1" (RegisterOp ι"R19"),
     Amov ι"R2" (ImmediateOp 1), Aadd ι"R0" ι"R1" (RegisterOp ι"R2"), Amov ι"R22" (RegisterOp ι"R0"),
     Amov ι"R9" (ImmediateOp 700), Amov ι"R0" (RegisterOp ι"R22"),
     Abranch_link true (RegisterOp ι"R9"), Amov ι"R23" (RegisterOp ι"R0"),
     Amov ι"R0" (RegisterOp ι"R23"), Aadd ι"SP" ι"SP" (ImmediateOp 6), Aload ι"R23" ι"SP" (-6),
     Aload ι"R22" ι"SP" (-5), Aload ι"R21" ι"SP" (-4), Aload ι"R20" ι"SP" (-3),
     Aload ι"R19" ι"SP" (-2), Aload ι"R30" ι"SP" (-1), Aret] := by cbv

example : compile all_f2i 2000 main_rec = CSuccess
    [Aload ι"R17" ι"SP" (-1), Astore ι"R30" ι"SP" (-1), Aload ι"R17" ι"SP" (-2),
     Astore ι"R19" ι"SP" (-2), Aload ι"R17" ι"SP" (-3), Astore ι"R20" ι"SP" (-3),
     Aload ι"R17" ι"SP" (-4), Astore ι"R21" ι"SP" (-4), Aload ι"R17" ι"SP" (-5),
     Astore ι"R22" ι"SP" (-5), Aload ι"R17" ι"SP" (-6), Astore ι"R23" ι"SP" (-6),
     Aload ι"R17" ι"SP" (-7), Astore ι"R24" ι"SP" (-7), Aload ι"R17" ι"SP" (-8),
     Astore ι"R25" ι"SP" (-8), Aload ι"R17" ι"SP" (-9), Astore ι"R26" ι"SP" (-9),
     Aload ι"R17" ι"SP" (-10), Astore ι"R27" ι"SP" (-10), Aadd ι"SP" ι"SP" (ImmediateOp (-10)),
     Amov ι"R9" (ImmediateOp 2000), Amov ι"R0" (ImmediateOp 0), Abranch_link true (RegisterOp ι"R9"),
     Amov ι"R19" (RegisterOp ι"R0"), Amov ι"R0" (RegisterOp ι"R19"), Amov ι"R20" (RegisterOp ι"R0"),
     Amov ι"R9" (ImmediateOp 500), Amov ι"R0" (RegisterOp ι"R20"),
     Abranch_link true (RegisterOp ι"R9"), Amov ι"R21" (RegisterOp ι"R0"),
     Amov ι"R0" (RegisterOp ι"R21"), Amov ι"R22" (RegisterOp ι"R0"), Amov ι"R9" (ImmediateOp 2000),
     Amov ι"R0" (ImmediateOp 0), Abranch_link true (RegisterOp ι"R9"),
     Amov ι"R23" (RegisterOp ι"R0"), Amov ι"R0" (RegisterOp ι"R23"), Amov ι"R24" (RegisterOp ι"R0"),
     Amov ι"R9" (ImmediateOp 500), Amov ι"R0" (RegisterOp ι"R24"),
     Abranch_link true (RegisterOp ι"R9"), Amov ι"R25" (RegisterOp ι"R0"),
     Amov ι"R0" (RegisterOp ι"R25"), Amov ι"R26" (RegisterOp ι"R0"), Amov ι"R9" (ImmediateOp 2000),
     Amov ι"R0" (ImmediateOp 0), Abranch_link true (RegisterOp ι"R9"),
     Amov ι"R27" (RegisterOp ι"R0"), Amov ι"R0" (RegisterOp ι"R27"),
     Aadd ι"SP" ι"SP" (ImmediateOp 10), Aload ι"R27" ι"SP" (-10), Aload ι"R26" ι"SP" (-9),
     Aload ι"R25" ι"SP" (-8), Aload ι"R24" ι"SP" (-7), Aload ι"R23" ι"SP" (-6),
     Aload ι"R22" ι"SP" (-5), Aload ι"R21" ι"SP" (-4), Aload ι"R20" ι"SP" (-3),
     Aload ι"R19" ι"SP" (-2), Aload ι"R30" ι"SP" (-1), Aret] := by cbv

#print axioms stream_asm_refines_rec
#print axioms main_asm_refines_rec
#print axioms main_refines_spec
#print axioms top_level_refines_spec
#print axioms complete_refinement

end DimSumTest.CoroutineExample
