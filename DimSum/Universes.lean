/-
DimSum, dimsum/universes.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import Iris.Std.RocqPorting
import DimSum.Base
import Iris.Algebra.OFE

/-! Universe abbreviations for module states, events, ordinals and OFEs. -/

@[expose] public section

namespace DimSum

namespace universes

/-- The level of small witnesses (Shrink and the events of small interaction trees). -/
@[rocq_alias dimsum.core.universes.TypeBelowState]
abbrev TypeBelowState.{b} := Type b

/-- The state universe contains the universe of small witnesses. -/
@[rocq_alias dimsum.core.universes.TypeState]
abbrev TypeState.{b} := Type (b+1)

@[rocq_alias dimsum.core.universes.TypeEvent]
abbrev TypeEvent.{e} := Type e

/-- Ordinals can branch over every state type. -/
@[rocq_alias dimsum.core.universes.TypeOrdinal]
abbrev TypeOrdinal.{b} := Type (b+2)

/-- At a joint use instantiate o with max (b+2) r for the desired resource level r. -/
@[rocq_alias dimsum.core.universes.TypeOfe]
abbrev TypeOfe.{o} := Type o

end universes

export universes (TypeBelowState TypeState TypeEvent TypeOrdinal TypeOfe)

end DimSum
