module

/-! Binder groups in the Spec and Hotpot notations. -/

public section
namespace DimSum
open Lean

syntax choiceBinder := bracketedExplicitBinders <|> binderIdent

/-- As for Lean's explicit binders, with support for the mixed
typed and inferred sequence `(x : Bool) y` in spec.v. -/
meta def expandChoices (f : Term) (xs : Array (TSyntax ``choiceBinder)) (t : Term) :
    MacroM Term := do
  let mut body := t.raw
  for x in xs.reverse do
    let a := x.raw[0]
    if a.getKind == ``bracketedExplicitBinders then
      body ← expandBracketedBindersAux f #[a] body
    else
      body ← expandExplicitBindersAux f #[a] none body
  return ⟨body⟩

end DimSum
