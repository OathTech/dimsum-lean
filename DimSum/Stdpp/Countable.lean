/-
Integer freshness and injections adapted from std++ at 4bfcd9aa (infinite.v and countable.v).
Copyright: std++ developers and contributors. See LICENSE.stdpp.
-/
module

public import DimSum.Stdpp
public import Iris.Std.Positives

/-! Countable keys and the concrete integer fresh-name policy used by Rec. -/

@[expose] public section

namespace DimSum

attribute [scoped instance] lexOrd

open Pos.Countable

instance : Pos.Countable Unit where
  encode _ := .xH
  decode _ := some ()
  decode_encode _ := rfl

instance : Pos.Countable UInt8 where
  encode b := encode b.toNat
  decode p := (decode p).map UInt8.ofNat
  decode_encode _ := by simp [decode_encode]

instance {A B : Type} [Pos.Countable A] [Pos.Countable B] : Pos.Countable (A × B) where
  encode v := encode [encode v.1,encode v.2]
  decode p := do
    let [x,y] ← (decode p : Option (List Pos)) | none
    return (← decode x, ← decode y)
  decode_encode v := by simp [decode_encode]

instance {A B : Type} [Pos.Countable A] [Pos.Countable B] : Pos.Countable (A ⊕ B) where
  encode
    | .inl x => .xO (encode x)
    | .inr y => .xI (encode y)
  decode
    | .xO p => (decode p).map Sum.inl
    | .xI p => (decode p).map Sum.inr
    | .xH => none
  decode_encode v := by cases v <;> simp [decode_encode]

@[rocq_alias stdpp.countable.inj_countable, instance_reducible]
def inj_countable {A B : Type} [Pos.Countable A]
    (f : B → A) (g : A → Option B) (h : ∀ x, g (f x) = some x) : Pos.Countable B where
  encode x := encode (f x)
  decode p := (decode p).bind g
  decode_encode x := by rw [decode_encode,Option.bind_some,h]

@[rocq_alias stdpp.infinite.inj_infinite, instance_reducible]
def inj_infinite {A B : Type _} [Infinite A] (f : A → B) (g : B → Option A)
    (h : ∀ x, g (f x) = some x) : Infinite B where
  fresh xs := f (Infinite.fresh (xs.filterMap g))
  is_fresh xs hm := Infinite.is_fresh (xs.filterMap g) (List.mem_filterMap.mpr ⟨_,hm,h _⟩)
  perm hp := congrArg f (Infinite.perm (hp.filterMap g))

@[rocq_alias stdpp.infinite.Z_infinite]
instance Z_infinite : Infinite Int where
  fresh xs := xs.foldr (fun z m => max (z + 1) m) 0
  is_fresh xs := by
    let f := fun z m : Int => max (z + 1) m
    have bound (ys : List Int) (i : Int) (hi : i ∈ ys) : i < ys.foldr f 0 := by
      induction ys with
      | nil => cases hi
      | cons y ys ih =>
        change i < max (y + 1) (ys.foldr f 0)
        rcases List.mem_cons.mp hi with h | h
        · omega
        · have := ih h
          omega
    intro h
    exact (Int.lt_irrefl _) (bound xs _ h)
  perm hp := hp.foldr_eq' (fun _ _ _ _ _ => by omega) 0

end DimSum
