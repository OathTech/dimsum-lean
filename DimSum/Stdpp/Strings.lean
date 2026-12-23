/-
Adapted from std++ at 4bfcd9aa (strings.v 36–95 and 131–135).
Copyright: std++ developers and contributors. See third_party/stdpp/LICENSE.
-/
module

public import DimSum.Stdpp
public import Iris.Std.Positives

/-! The std++ positive encoding of strings of eight-bit characters. -/

@[expose] public section
namespace DimSum
namespace Stdpp

@[rocq_alias stdpp.strings.bool_cons_pos]
def bool_cons_pos (b : Bool) (p : Pos) : Pos := if b then p.xI else p.xO

def writeBits : (n : Nat) → BitVec n → Pos → Pos
  | 0, _, p => p
  | n + 1, v, p => bool_cons_pos (v.getLsbD 0) (writeBits n (v.extractLsb' 1 n) p)

@[rocq_alias stdpp.strings.ascii_cons_pos]
def ascii_cons_pos (c : UInt8) := writeBits 8 c.toBitVec

@[rocq_alias stdpp.strings.string_to_pos]
def string_to_pos : Ident → Pos
  | [] => .xH
  | c :: cs => ascii_cons_pos c (string_to_pos cs)

/-- Read low bits first. A positive that ends before a complete byte
does not contribute a final character. -/
def readBits : (n : Nat) → Pos → Option (BitVec n × Pos)
  | 0, p => some (0, p)
  | _ + 1, .xH => none
  | n + 1, .xO p => (readBits n p).map fun (v,q) => (v.concat false, q)
  | n + 1, .xI p => (readBits n p).map fun (v,q) => (v.concat true, q)

theorem readBits_writeBits (n : Nat) (v : BitVec n) (p : Pos) :
    readBits n (writeBits n v p) = some (v,p) := by
  induction n with
  | zero => simp [writeBits,readBits]; ext i h; omega
  | succ n ih =>
    have h : (v.extractLsb' 1 n).concat (v.getLsbD 0) = v := by
      ext i hi
      cases i with
      | zero => rw [BitVec.getElem_concat_zero, BitVec.getLsbD_eq_getElem]
      | succ i =>
        rw [BitVec.getElem_concat, dite_eq_right (by omega), BitVec.getElem_extractLsb']
        rw [Nat.add_sub_cancel,Nat.add_comm 1 i,BitVec.getLsbD_eq_getElem]
    unfold writeBits bool_cons_pos
    cases hb : v.getLsbD 0 <;> rw [hb] at h <;> simp [readBits,ih,h]

theorem readBits_size {p q : Pos} {n : Nat} {v : BitVec n}
    (h : readBits n p = some (v,q)) : sizeOf p = sizeOf q + n := by
  induction n generalizing p with
  | zero => cases h; rfl
  | succ n ih =>
    cases p <;> simp only [readBits, Option.map_eq_some_iff] at h
    · obtain ⟨⟨w,r⟩,hr,he⟩ := h
      cases he
      rw [Pos.xI.sizeOf_spec,ih hr]; omega
    · obtain ⟨⟨w,r⟩,hr,he⟩ := h
      cases he
      rw [Pos.xO.sizeOf_spec,ih hr]; omega
    · contradiction

@[rocq_alias stdpp.strings.pos_to_string]
def pos_to_string (p : Pos) : Ident :=
  match _h : readBits 8 p with
  | none => []
  | some (v,q) => UInt8.ofBitVec v :: pos_to_string q
termination_by sizeOf p
decreasing_by have := readBits_size _h; omega

theorem pos_to_string_cons (c : UInt8) (p : Pos) :
    pos_to_string (ascii_cons_pos c p) = c :: pos_to_string p := by
  rw [ascii_cons_pos,pos_to_string]
  split <;> rename_i h <;> rw [readBits_writeBits] at h <;> cases h
  rfl

@[rocq_alias stdpp.strings.pos_to_string_string_to_pos]
theorem pos_to_string_string_to_pos (s : Ident) : pos_to_string (string_to_pos s) = s := by
  induction s with
  | nil => rw [pos_to_string]; rfl
  | cons c cs ih => rw [string_to_pos,pos_to_string_cons,ih]

end Stdpp

@[rocq_alias stdpp.strings.Ascii.countable]
scoped instance ascii_countable : Pos.Countable UInt8 where
  encode c := Stdpp.string_to_pos [c]
  decode p := (Stdpp.pos_to_string p).head?
  decode_encode c := by rw [Stdpp.pos_to_string_string_to_pos]; rfl

@[rocq_alias stdpp.strings.String.countable]
scoped instance string_countable : Pos.Countable Ident where
  encode := Stdpp.string_to_pos
  decode p := some (Stdpp.pos_to_string p)
  decode_encode x := congrArg some (Stdpp.pos_to_string_string_to_pos x)

end DimSum
