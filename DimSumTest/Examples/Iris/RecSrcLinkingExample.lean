module

import DimSum.Examples.Iris.RecSrcLinkingExample

namespace DimSumTest.Iris.RecSrcLinkingExample
open DimSum DimSum.Examples DimSum.Examples.RecSrcLinkingExample

attribute [local instance] default_rec_label_params

#print axioms sim_src_TCallRetSel
#print axioms sim_tgt_TCallRetSel
#print axioms getc_refines
#print axioms putc_refines
#print axioms src_linking_test_refinement

end DimSumTest.Iris.RecSrcLinkingExample
