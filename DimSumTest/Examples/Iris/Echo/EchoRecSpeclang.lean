module

import DimSum.Examples.Iris.Echo.EchoRecSpeclang

namespace DimSumTest.Iris.Echo.EchoRecSpeclang
open DimSum DimSum.Examples DimSum.Examples.EchoRecSpeclang

attribute [local instance] default_rec_label_params

-- The external statement has no ghost-state hypotheses.
example : trefines (rec_mod.{1} linked_prog) (spec_mod echo_rw_buf_spec_prog ([],[])) :=
  full_rec_trefines_echo_rw_buf

#print axioms full_rec_refines_echo_rw
#print axioms echo_linked_putc_refines_echo_rw
#print axioms echo_linked_putc_buf_refines_echo_rw_buf
#print axioms full_rec_refines_echo_rw_buf
#print axioms full_rec_trefines_echo_rw
#print axioms echo_linked_putc_trefines_echo_rw
#print axioms echo_linked_putc_buf_trefines_echo_rw_buf
#print axioms full_rec_trefines_echo_rw_buf

end DimSumTest.Iris.Echo.EchoRecSpeclang
