module

import DimSum.Examples.Iris.WrapperTest

namespace DimSumTest.Iris.WrapperTest
open DimSum DimSum.Examples DimSum.Examples.WrapperTest

attribute [local instance] default_rec_label_params
open scoped DimSum.Hotpot

-- Class search projects the concrete component defaults through both wrappers.
example (A B : GSet Int) (fns : GMap Ident Int) :
    (default : (asm_link A B (rec_to_asm A fns ∅ ∅ (rec_mod.{1} test_prog))
      (asm_mod.{1} incr_asm)).m_trans.m_state) =
    (((MLFUb default,none), ((SMProg, default), ((PPOutside, R2A [] ∅), uPred_shrink default))),
      default) := rfl

example : (default : (spec_mod test_spec ()).m_trans.m_state) = (TUb, ()) := rfl

#print axioms sim_test_spec
#print axioms sim_print_asm
#print axioms sim_incr_asm
#print axioms sim_test
#print axioms test_refines_spec

end DimSumTest.Iris.WrapperTest
