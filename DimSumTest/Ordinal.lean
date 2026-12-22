module

import DimSum.Ordinal

namespace DimSumTest.Ordinal

open DimSum

-- A choice over all finite ordinals has no finite upper bound.
example (n : Nat) : ¬ oChoice Nat nat_to_ord ⊆ nat_to_ord n := by
  intro h
  exact o_not_le_S (nat_to_ord n) (o_le.trans (.choice_r (n+1) (o_le.refl _)) h)

-- The precedence of choices in the two nested recursors is observable in the raw tree.
example (T U : Type) (f : T → Ordinal.{0}) (g : U → Ordinal.{0}) :
    o_min (oChoice T f) (oChoice U g) = oChoice T (fun x => o_min (f x) (oChoice U g)) := rfl

example (f : Bool → Ordinal.{0}) :
    o_min oO (oChoice Bool f) = oChoice Bool (fun b => o_min oO (f b)) := rfl

-- Mutual ordering respects a redundant choice, even with different constructors.
example : oO ≈ oChoice Unit (fun _ => oO) ∧ oO ≠ oChoice Unit (fun _ => oO) :=
  ⟨And.intro o_le.O (.choice_l fun _ => .O), fun h => by cases h⟩

universe b

-- Branch over the entire smaller universe, then over an arbitrary state-sized type.
example : TypeState.{b} := TypeBelowState.{b}
example : TypeOrdinal.{b} := TypeState.{b}
example : TypeOfe.{b+2} := Ordinal.{b+1}
example (S : TypeState.{b}) : Ordinal.{b+1} :=
  oChoice S fun _ => oChoice TypeBelowState.{b} fun _ => oO

#print axioms DimSum.o_le_preorder
#print axioms DimSum.o_min_mono
#print axioms DimSum.o_min_comm
#print axioms DimSum.o_min_assoc
#print axioms DimSum.o_min_id
#print axioms DimSum.o_lt_S
#print axioms DimSum.o_lt_ind

end DimSumTest.Ordinal
