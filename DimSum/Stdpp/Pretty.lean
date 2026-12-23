/-
Adapted from std++ at 4bfcd9aa (pretty.v).
Copyright: std++ developers and contributors. See third_party/stdpp/LICENSE.
-/
module

public import DimSum.Stdpp

/-! Injectivity of decimal pretty printing for compiler identifiers. -/

@[expose] public section

namespace DimSum

@[rocq_alias stdpp.pretty.pretty_N_char_inj]
theorem pretty_N_char_inj (x y : Nat) (hx : x < 10) (hy : y < 10)
    (h : pretty_N_char x = pretty_N_char y) : x = y := by
  have hd : ∀ a b : Fin 10, pretty_N_char a = pretty_N_char b → a.val = b.val := by decide
  exact hd ⟨x, hx⟩ ⟨y, hy⟩ h

@[rocq_alias stdpp.pretty.pretty_N_go_0]
theorem pretty_N_go_0 (s : Ident) : pretty_N_go 0 s = s := by rw [pretty_N_go]; rfl

@[rocq_alias stdpp.pretty.pretty_N_go_ne_0]
theorem pretty_N_go_ne_0 (x : Nat) (s : Ident) (hs : s ≠ [48]) : pretty_N_go x s ≠ [48] := by
  induction x using Nat.strongRecOn generalizing s with
  | ind x ih =>
    by_cases hx : x = 0
    · rw [hx, pretty_N_go_0]; exact hs
    rw [pretty_N_go_step _ (Nat.pos_of_ne_zero hx)]
    by_cases h : x < 10
    · apply ih _ (by omega)
      intro he
      have h0 := pretty_N_char_inj _ 0 (Nat.mod_lt x (by decide)) (by decide)
        (List.cons.inj he).1
      omega
    rw [pretty_N_go_step _ (show 0 < x / 10 by omega)]
    exact ih _ (by omega) _ (by simp)

private theorem prettyGoLength (x : Nat) (s : Ident) : s.length ≤ (pretty_N_go x s).length := by
  induction x using Nat.strongRecOn generalizing s with
  | ind x ih =>
    by_cases hx : x = 0
    · rw [hx, pretty_N_go_0]; exact Nat.le_refl _
    rw [pretty_N_go_step _ (Nat.pos_of_ne_zero hx)]
    exact Nat.le_trans (Nat.le_succ _) (ih (x / 10) (by omega) (pretty_N_char (x % 10) :: s))

private theorem prettyGoInj (x y : Nat) (s t : Ident) (h : pretty_N_go x s = pretty_N_go y t)
    (hl : s.length = t.length) : x = y ∧ s = t := by
  induction x using Nat.strongRecOn generalizing y s t with
  | ind x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx <;> rcases Nat.eq_zero_or_pos y with rfl | hy
    · rw [pretty_N_go_0, pretty_N_go_0] at h; exact ⟨rfl, h⟩
    · rw [pretty_N_go_0, pretty_N_go_step t hy] at h
      have hh := prettyGoLength (y / 10) (pretty_N_char (y % 10) :: t)
      rw [← h, List.length_cons] at hh
      omega
    · rw [pretty_N_go_0, pretty_N_go_step s hx] at h
      have hh := prettyGoLength (x / 10) (pretty_N_char (x % 10) :: s)
      rw [h, List.length_cons] at hh
      omega
    rw [pretty_N_go_step s hx, pretty_N_go_step t hy] at h
    obtain ⟨he, hc⟩ := ih _ (by omega) _ _ _ h (by simp [hl])
    obtain ⟨hd, ht⟩ := List.cons.inj hc
    have hm := pretty_N_char_inj _ _ (Nat.mod_lt x (by decide)) (Nat.mod_lt y (by decide)) hd
    exact ⟨by omega, ht⟩

@[rocq_alias stdpp.pretty.pretty_N_inj]
instance pretty_N_inj : Inj Eq Eq pretty_N where
  inj x y h := by
    unfold pretty_N at h
    split at h <;> split at h
    · omega
    · exact (pretty_N_go_ne_0 y [] (by decide) h.symm).elim
    · exact (pretty_N_go_ne_0 x [] (by decide) h).elim
    exact (prettyGoInj _ _ _ _ h rfl).1

end DimSum
