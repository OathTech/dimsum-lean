module

public import Iris.BI.BigOp.BigSepMap

/-! Changes of value type in a separating conjunction over a map. -/

@[expose] public section
namespace DimSum.IrisAdapter
open Iris Iris.Algebra.BigOpM Iris.Std Iris.BI
local stepindex Nat

variable {PROP : Type _} [BI PROP]
local bi PROP

@[rocq_alias iris.bi.big_op.big_sepM_fmap]
theorem bigSepM_fmap {A B K M} [LawfulFiniteMap M K]
    (f : A → B) (Φ : K → B → PROP) (m : M A) :
    ([∗map] k ↦ y ∈ PartialMap.map f m, Φ k y) =
      [∗map] k ↦ y ∈ m, Φ k (f y) :=
  bigOpM_map_eq f Φ m

end DimSum.IrisAdapter
