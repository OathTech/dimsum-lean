module

import DimSum.Examples.Iris.Echo.EchoRecPseudo

namespace DimSumTest.Iris.Echo.EchoRecPseudo
open DimSum DimSum.Examples DimSum.Examples.EchoRecPseudo

attribute [local instance] default_rec_label_params

example : trefines (rec_mod.{1} linked_prog)
    (itree_mod (pseudo_itree (echo_rw_pseudo_fn inState_id true)) ∅) :=
  full_rec_trefines_naive_spec

#print axioms full_rec_refines_echo_rw
#print axioms echo_linked_putc_refines_echo_rw_speclang
#print axioms echo_linked_putc_buf_refines_echo_rw_buf_speclang
#print axioms full_rec_trefines_naive_spec
#print axioms buffered_putc_trefines_buffered_spec
#print axioms naive_putc_trefines_naive_spec

end DimSumTest.Iris.Echo.EchoRecPseudo
