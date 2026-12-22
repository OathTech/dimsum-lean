/-
DimSum, dimsum/nb_mod.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Module
public import DimSum.TRefines

/-! A single state with no transitions. -/

@[expose] public section

namespace DimSum

universe s e

@[rocq_alias dimsum.core.nb_mod.nb_step]
def nb_step (EV : Type e) (_ : PUnit.{s+1}) (_ : Option EV)
    (_ : PUnit.{s+1} → Prop) : Prop := False

@[instance_reducible, rocq_alias dimsum.core.nb_mod.nb_trans]
def nb_trans (EV : Type e) : ModTrans.{s,e} EV := ⟨nb_step EV⟩

@[rocq_alias dimsum.core.nb_mod.nb_mod]
abbrev nb_mod (EV : Type e) : Module.{s,e} EV := ⟨nb_trans EV,PUnit.unit⟩

@[rocq_alias dimsum.core.nb_mod.nb_trans_has_trace]
theorem nb_trans_has_trace (EV : Type e) (σ : (nb_trans.{s,e} EV).m_state) (κ : Option EV)
    (Pσ : (nb_trans.{s,e} EV).m_state → Prop) :
    σ ~{nb_trans EV, option_trace κ}~>ₜ Pσ → κ = none ∧ Pσ PUnit.unit := by
  intro ht
  cases κ with
  | some e =>
    have h := thas_trace_cons_inv tnil e (nb_trans EV) _ _ ht
    cases thas_trace_nil_inv _ _ _ h with
    | TSTraceEnd h _ => obtain ⟨_,hs,_⟩ := h; exact False.elim hs
    | TSTraceStep hs _ _ => exact False.elim hs
  | none =>
    cases thas_trace_nil_inv _ _ _ ht with
    | TSTraceEnd h _ => cases σ; exact ⟨rfl,h⟩
    | TSTraceStep hs _ _ => exact False.elim hs

end DimSum
