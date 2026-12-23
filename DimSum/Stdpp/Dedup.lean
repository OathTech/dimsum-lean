/-
Adapted from std++ at 4bfcd9aa (list_basics.v, list_relations.v).
Copyright: std++ developers and contributors. See third_party/stdpp/LICENSE.
-/
module

public import DimSum.Stdpp

/-! Remove duplicates keeping the last occurrence, as required by place assignment. -/

@[expose] public section
namespace DimSum
variable {A : Type _} [DecidableEq A]

@[rocq_alias stdpp.list_basics.remove_dups]
def remove_dups : List A → List A
  | [] => []
  | x :: l => if x ∈ l then remove_dups l else x :: remove_dups l

@[rocq_alias stdpp.list_relations.elem_of_remove_dups]
theorem elem_of_remove_dups (l : List A) (x : A) : x ∈ remove_dups l ↔ x ∈ l := by
  induction l with
  | nil => simp [remove_dups]
  | cons y l ih =>
    rw [remove_dups,List.mem_cons]
    split
    · rw [ih]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ ‹y ∈ l›) id⟩
    · rw [List.mem_cons,ih]

@[rocq_alias stdpp.list_relations.NoDup_remove_dups]
theorem NoDup_remove_dups (l : List A) : (remove_dups l).Nodup := by
  induction l with
  | nil => exact .nil
  | cons y l ih =>
    rw [remove_dups]
    split
    · exact ih
    · rw [List.nodup_cons,elem_of_remove_dups]
      exact ⟨by assumption,ih⟩

@[rocq_alias stdpp.list_relations.submseteq_cons_l]
theorem submseteq_cons_l {B : Type _} (x : B) (l k : List B) :
    x :: l ⊆+ k ↔ ∃ k', k.Perm (x :: k') ∧ l ⊆+ k' := by
  constructor
  · intro hs
    obtain ⟨_, hp, hs⟩ := Submseteq.iff_subperm.mp hs
    obtain ⟨l', h⟩ := hs.exists_perm_append
    exact ⟨l ++ l', h.trans (hp.append_right l'),
      Submseteq.iff_subperm.mpr ⟨l, .refl _, List.sublist_append_left _ _⟩⟩
  · rintro ⟨k', hp, hs⟩
    exact .trans (.skip x hs) (Submseteq.iff_subperm.mpr hp.symm.subperm)

end DimSum
