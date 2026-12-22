/-
DimSum, dimsum/module.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Base
public import DimSum.Universes

/-! Transitions choose a predicate of successor states. Modules also specify an initial state. -/

@[expose] public section

namespace DimSum

universe s e

@[rocq_alias dimsum.core.module.mod_trans]
structure ModTrans (EV : TypeEvent.{e}) where
  {m_state : Type s}
  m_step : m_state → Option EV → (m_state → Prop) → Prop

attribute [rocq_alias dimsum.core.module.ModTrans] ModTrans.mk
attribute [rocq_alias dimsum.core.module.m_state] ModTrans.m_state
attribute [rocq_alias dimsum.core.module.m_step] ModTrans.m_step
export ModTrans (m_state m_step)

@[rocq_alias dimsum.core.module.module]
structure Module (EV : TypeEvent.{e}) where
  m_trans : ModTrans.{s,e} EV
  m_init : m_trans.m_state

attribute [rocq_alias dimsum.core.module.Mod] Module.mk
attribute [rocq_alias dimsum.core.module.m_trans] Module.m_trans
attribute [rocq_alias dimsum.core.module.m_init] Module.m_init
export Module (m_trans m_init)

@[rocq_alias dimsum.core.module.VisNoAng]
class VisNoAng {EV} (m : ModTrans EV) : Prop where
  vis_no_all (σ : m.m_state) (κ : EV) (Pσ : m.m_state → Prop) :
    m.m_step σ (some κ) Pσ → ∃ σ', ∀ σ'', Pσ σ'' ↔ σ'' = σ'

attribute [rocq_alias dimsum.core.module.vis_no_all] VisNoAng.vis_no_all
export VisNoAng (vis_no_all)

@[rocq_alias dimsum.core.module.io_type]
inductive IOType where
  | Incoming
  | Outgoing

attribute [rocq_alias dimsum.core.module.Incoming] IOType.Incoming
attribute [rocq_alias dimsum.core.module.Outgoing] IOType.Outgoing
export IOType (Incoming Outgoing)

scoped prefix:75 "¡ " => fun e => some (Outgoing,e)
scoped prefix:75 "¿ " => fun e => some (Incoming,e)

@[instance_reducible, rocq_alias dimsum.core.module.io_event]
def io_event (EV : TypeEvent.{e}) : TypeEvent.{e} := IOType × EV

@[rocq_alias dimsum.core.module.player]
inductive Player where
  | Prog
  | Env

attribute [rocq_alias dimsum.core.module.Prog] Player.Prog
attribute [rocq_alias dimsum.core.module.Env] Player.Env
export Player (Prog Env)

@[instance, rocq_alias dimsum.core.module.player_eq_dec]
opaque player_eq_dec : DecidableEq Player := fun x y => by
  cases x <;> cases y
  · exact isTrue rfl
  · exact isFalse (by intro h; cases h)
  · exact isFalse (by intro h; cases h)
  · exact isTrue rfl

@[rocq_alias dimsum.core.module.opponent]
def opponent (p : Player) : Player :=
  match p with
  | Prog => Env
  | Env => Prog

end DimSum
