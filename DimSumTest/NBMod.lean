module

import DimSum.NBMod

namespace DimSumTest.NBMod

open DimSum

example : () ~{nb_trans Nat, option_trace none}~>ₜ (· = ()) := TTraceEnd rfl .nil

example {EV : Type _} (a : EV) (P : (nb_trans.{1} EV).m_state → Prop) :
    ¬ (nb_mod.{1} EV).m_init ~{nb_trans EV, option_trace (some a)}~>ₜ P := by
  intro ht
  cases (nb_trans_has_trace _ _ _ _ ht).1

#print axioms DimSum.nb_trans_has_trace

end DimSumTest.NBMod
