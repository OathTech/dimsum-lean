module

/-! A Rocq "-" argument can constrain search when given. Lean's
`outParam` always erases it. Keep `semiOutParam` on the class and use
these wrappers in default instances only for missing results. Each
participating rule supplies its own instance, so Lean checks the
synthesis order against the concrete class. -/

@[expose] public section

namespace DimSum

/-- Infer the omitted argument of a rule. Direct searches with a
specified result use the original class and may select a different rule. -/
class RuleResult {α : Sort _} (C : α → Prop) (a : outParam α) : Prop where
  selected : C a

/-- Two outputs may be given independently. The key picks
the known one, or returns unit when both must be inferred. -/
class RuleResults {α : Type _} {β : Type _} {K : Type _} (C : α → β → Prop)
    (key : α → β → K) (k : K) (a : outParam α) (b : outParam β) : Prop where
  selected : C a b

end DimSum
