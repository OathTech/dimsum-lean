module

public import Iris.Std.RocqPorting

/-! A reduction barrier for large, closed lists and maps. -/

@[expose] public section
namespace DimSum

@[rocq_alias Corelib.ssr.ssreflect.master_key]
-- A match on Lean's Unit reduces even with an opaque scrutinee (structure eta).
-- The empty summand leaves exactly one key and keeps the match suspended.
opaque master_key : Sum Unit Empty := .inl ()

@[rocq_alias Corelib.ssr.ssreflect.locked]
def locked {A : Type _} (x : A) : A := match master_key with
  | .inl _ => x
  | .inr e => nomatch e

@[rocq_alias Corelib.ssr.ssreflect.lock]
theorem lock {A : Type _} (x : A) : x = locked x := by
  unfold locked
  cases master_key with
  | inl => rfl
  | inr e => cases e

end DimSum
