module

import DimSum.Examples.Iris.WrapperTest

namespace DimSumTest.Iris.WrapperTest
open DimSum DimSum.Examples DimSum.Examples.WrapperTest

attribute [local instance] default_rec_label_params

#print axioms sim_test_spec
#print axioms sim_print_asm
#print axioms sim_incr_asm
#print axioms sim_test
#print axioms test_refines_spec

end DimSumTest.Iris.WrapperTest
