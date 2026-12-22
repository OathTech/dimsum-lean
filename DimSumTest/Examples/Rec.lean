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

-- Empty allocated blocks are observable in the provenance map even after free.
example (h : HeapState) (bs : GSet block_id) (n : Int) :
    let l := heap_fresh bs h
    h_blocks (heap_free (heap_alloc h l n) l) !! l.1 = some ∅ := by
  intro l
  rw [h_blocks_free,lookup_alter_eq,h_blocks_heap_alloc _ _ _ (heap_fresh_is_fresh bs h),
    get?_insert_eq rfl]
  rfl

example (h : HeapState) (p : Prov) :
    h_blocks (heap_remove_prov h p) !! p = none := by
  rw [h_blocks_heap_remove_prov,get?_delete_eq rfl]

example (h : HeapState) (l : Loc) (v : RecVal) (hl : h.h_heap !! l = none) :
    (heap_update h l v).h_heap !! l = none := by
  dsimp only [heap_update]
  rw [lookup_alter_eq,hl]
  rfl

example (b : GMap Prov (GMap Int RecVal)) :
    heap_from_blocks (h_blocks (heap_from_blocks b)) = heap_from_blocks b :=
  heap_from_blocks_h_blocks _

#print axioms DimSum.lookup_map_uncurry
#print axioms DimSum.Examples.heap_state_blocks_eq
#print axioms DimSum.Examples.big_sepM_zero_block
#print axioms DimSum.Examples.heap_update_big_update
#print axioms DimSum.Examples.h_blocks_heap_update_block
#print axioms DimSum.Examples.h_blocks_heap_alloc
#print axioms DimSum.Examples.h_blocks_free
#print axioms DimSum.Examples.h_blocks_heap_remove_prov
#print axioms DimSum.Examples.h_blocks_heap_merge
#print axioms DimSum.Examples.h_blocks_heap_from_blocks
#print axioms DimSum.Examples.heap_from_blocks_h_blocks

end DimSumTest.Rec
