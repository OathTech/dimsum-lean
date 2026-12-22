import DimSum.Examples.Rec

namespace DimSumTest.Rec

open DimSum DimSum.Examples Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap

example (f : Ident) : static_provs f [true,false] = [ProvStatic f 0,ProvStatic f 1] := by
  rw [show [true,false] = [true] ++ [false] from rfl,static_provs_snoc]
  rfl

example (s X : GSet Prov) (p : Prov) (hp : p ∈ s) :
    ∃ q, (fresh_map s X : GMap Prov Prov) !! p = some q ∧ is_ProvBlock q ∧ q ∉ X := by
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp
    ((fresh_map_lookup_is_Some (M := GMap Prov) s X p).mpr hp)
  exact ⟨q,hq,fresh_map_is_Block s X _ _ hq,(fresh_map_lookup_Some s X _ _ hq).2⟩

variable [params : RecLabelParams]

-- One binder shadows the outer variable in the body only.
example (x : Ident) (v : RecVal) :
    subst x v (LetE x (Call (Var x) [Var x]) (Var x)) = LetE x (Call (Val v) [Val v]) (Var x) := by
  simp [subst]

-- Sequential substitution takes the first entry for duplicate names.
example (x : Ident) (a b : RecVal) :
    subst_map (ofList [(x,a),(x,b)]) (Var x) = Val a := by
  erw [← subst_l_subst_map [x,x] [a,b] _ rfl]
  simp [subst_l,subst]

example (K : List ExprEctx) (v : RecVal) (b b' : Bool) :
    expr_fill K (Waiting b) = expr_fill [CallCtx v [v] [],LoadCtx] (Waiting b') →
    K = [CallCtx v [v] [],LoadCtx] ∧ b = b' := expr_fill_Waiting_inj _ _ _ _

example (x : Ident) (v : RecVal) (e : RecExpr) :
    rec_expr_depth (subst x v (Call e [Load (Var x)])) = rec_expr_depth (Call e [Load (Var x)]) :=
  rec_expr_depth_subst _ _ _

#print axioms DimSum.Examples.fresh_map_is_Block
#print axioms DimSum.Examples.NoDup_static_provs
#print axioms DimSum.Examples.expr_ind
#print axioms DimSum.Examples.subst_map_subst_map
#print axioms DimSum.Examples.subst_l_subst_map
#print axioms DimSum.Examples.expr_fill_item_no_val_inj
#print axioms DimSum.Examples.expr_fill_Waiting_inj
#print axioms DimSum.Examples.is_static_expr_expr_fill
#print axioms DimSum.Examples.rec_expr_depth_ind
#print axioms DimSum.Examples.rec_expr_depth_subst
#print axioms DimSum.Examples.fndef_eq

end DimSumTest.Rec
