/-
Key encodings, integer freshness and injections adapted from std++ at 4bfcd9aa (infinite.v and countable.v).
Copyright: std++ developers and contributors. See third_party/stdpp/LICENSE.
-/
module

public import DimSum.Stdpp.Strings

/-! Countable keys and the concrete integer fresh-name policy used by Rec. -/

@[expose] public section

namespace DimSum

attribute [scoped instance] lexOrd

open Pos.Countable

@[rocq_alias stdpp.countable.unit_countable]
scoped instance unit_countable : Pos.Countable Unit where
  encode _ := .xH
  decode _ := some ()
  decode_encode _ := rfl

@[rocq_alias stdpp.countable.bool_countable]
scoped instance bool_countable : Pos.Countable Bool where
  encode b := if b then .xH else .xO .xH
  decode
    | .xH => some true
    | _ => some false
  decode_encode b := by cases b <;> rfl

@[rocq_alias stdpp.countable.sum_countable]
scoped instance sum_countable {A B : Type} [Pos.Countable A] [Pos.Countable B] :
    Pos.Countable (A ⊕ B) where
  encode
    | .inl x => .xO (encode x)
    | .inr y => .xI (encode y)
  decode
    | .xO p => (decode p).map Sum.inl
    | .xI p => (decode p).map Sum.inr
    | .xH => none
  decode_encode v := by cases v <;> simp [decode_encode]

/-! ## Interleaving pairs of positives (countable.v 176–249) -/

namespace Stdpp

@[rocq_alias stdpp.countable.prod_encode_fst]
def prod_encode_fst : Pos → Pos
  | .xH => .xH
  | .xO p => (prod_encode_fst p).xO.xO
  | .xI p => (prod_encode_fst p).xO.xI

@[rocq_alias stdpp.countable.prod_encode_snd]
def prod_encode_snd : Pos → Pos
  | .xH => .xO .xH
  | .xO p => (prod_encode_snd p).xO.xO
  | .xI p => (prod_encode_snd p).xI.xO

@[rocq_alias stdpp.countable.prod_encode]
def prod_encode : Pos → Pos → Pos
  | .xH, .xH => .xI .xH
  | .xO p, .xH => (prod_encode_fst p).xI.xO
  | .xI p, .xH => (prod_encode_fst p).xI.xI
  | .xH, .xO q => (prod_encode_snd q).xO.xI
  | .xH, .xI q => (prod_encode_snd q).xI.xI
  | .xO p, .xO q => (prod_encode p q).xO.xO
  | .xO p, .xI q => (prod_encode p q).xI.xO
  | .xI p, .xO q => (prod_encode p q).xO.xI
  | .xI p, .xI q => (prod_encode p q).xI.xI

@[rocq_alias stdpp.countable.prod_decode_fst]
def prod_decode_fst : Pos → Option Pos
  | .xO (.xO p) | .xO (.xI p) => (prod_decode_fst p).map Pos.xO
  | .xI (.xO p) | .xI (.xI p) => some ((prod_decode_fst p).elim .xH Pos.xI)
  | .xO .xH => none
  | .xI .xH | .xH => some .xH

@[rocq_alias stdpp.countable.prod_decode_snd]
def prod_decode_snd : Pos → Option Pos
  | .xO (.xO p) | .xI (.xO p) => (prod_decode_snd p).map Pos.xO
  | .xO (.xI p) | .xI (.xI p) => some ((prod_decode_snd p).elim .xH Pos.xI)
  | .xO .xH | .xI .xH => some .xH
  | .xH => none

@[rocq_alias stdpp.countable.prod_decode_encode_fst]
theorem prod_decode_encode_fst (p q : Pos) : prod_decode_fst (prod_encode p q) = some p := by
  have h₁ (a : Pos) : prod_decode_fst (prod_encode_fst a) = some a := by
    induction a <;> simp [prod_encode_fst,prod_decode_fst, *]
  have h₂ (a : Pos) : prod_decode_fst (prod_encode_snd a) = none := by
    induction a <;> simp [prod_encode_snd,prod_decode_fst, *]
  induction p generalizing q <;> cases q <;> simp [prod_encode,prod_decode_fst, *]

@[rocq_alias stdpp.countable.prod_decode_encode_snd]
theorem prod_decode_encode_snd (p q : Pos) : prod_decode_snd (prod_encode p q) = some q := by
  have h₁ (a : Pos) : prod_decode_snd (prod_encode_snd a) = some a := by
    induction a <;> simp [prod_encode_snd,prod_decode_snd, *]
  have h₂ (a : Pos) : prod_decode_snd (prod_encode_fst a) = none := by
    induction a <;> simp [prod_encode_fst,prod_decode_snd, *]
  induction p generalizing q <;> cases q <;> simp [prod_encode,prod_decode_snd, *]

end Stdpp

open Stdpp in
@[rocq_alias stdpp.countable.prod_countable]
scoped instance prod_countable {A B : Type} [Pos.Countable A] [Pos.Countable B] :
    Pos.Countable (A × B) where
  encode z := prod_encode (encode z.1) (encode z.2)
  decode p := do
    let x ← (prod_decode_fst p).bind decode
    let y ← (prod_decode_snd p).bind decode
    return (x,y)
  decode_encode z := by simp [prod_decode_encode_fst,prod_decode_encode_snd,decode_encode]

@[rocq_alias stdpp.countable.Z_countable]
scoped instance Z_countable : Pos.Countable Int where
  encode
    | .ofNat 0 => .xH
    | .ofNat (n + 1) => (Pos.ofNat n).xO
    | .negSucc n => (Pos.ofNat n).xI
  decode p := some (match p with
    | .xH => 0
    | .xO n => .ofNat n.toNat
    | .xI n => .negSucc (n.toNat - 1))
  decode_encode x := by
    cases x with
    | ofNat n => cases n <;> simp [Pos.toNat_ofNat]
    | negSucc => simp [Pos.toNat_ofNat]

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
