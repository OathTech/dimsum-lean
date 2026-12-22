module

import DimSum.Examples.Iris.Echo.EchoAsmSpeclang

namespace DimSumTest.Iris.Echo.EchoAsmSpeclang
open DimSum DimSum.Examples DimSum.Examples.EchoAsmSpeclang

attribute [local instance] default_rec_label_params

open Iris.Std Iris.Std.PartialMap

example : trefines
    (asm_link ({echo_wrapped_addr} ∪ {getc_wrapped_addr})
      (FiniteMap.dom_set read_asm ∪ FiniteMap.dom_set putc_asm)
      small_linked_wrapped_mod.{1} (asm_mod.{1} (read_asm ∪ₘ putc_asm)))
    (spec_mod (echo_syscall_spec_prog ({echo_wrapped_addr} ∪ {getc_wrapped_addr})) ()) :=
  echo_getc_linked_read_putc_trefines_echo_syscall

#print axioms echo_linked_getc_putc_refines_echo_syscall
#print axioms echo_getc_linked_read_putc_refines_echo_syscall
#print axioms echo_linked_getc_putc_trefines_echo_syscall
#print axioms echo_getc_linked_read_putc_trefines_echo_syscall

end DimSumTest.Iris.Echo.EchoAsmSpeclang
