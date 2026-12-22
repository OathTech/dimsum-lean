module

public import DimSum.Examples.Rec

@[expose] public section

namespace DimSumTest.Rec

open DimSum DimSum.Examples Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap

example : decide (ProvBlock 0 = ProvStatic [] 0) = false := by
  fail_if_success with_unfolding_all rfl
  exact decide_eq_false (by intro h; cases h)

-- The tag, the sign of a block and the interleaved pair are all observable.
example : (Pos.Countable.encode (ProvBlock 1)).toNat = 4 := rfl
example : (Pos.Countable.encode (ProvBlock (-1))).toNat = 6 := rfl
example : (Pos.Countable.encode (ProvStatic [255,0] (-1))).toNat = 8589978303 := rfl
example (l : Loc) : Pos.Countable.decode (Pos.Countable.encode l) = some l :=
  Pos.Countable.decode_encode _

example :
    let s : GSet Prov := LawfulSet.ofList [ProvBlock 1, ProvBlock 0, ProvBlock (-1)]
    let f : GMap Prov Prov := fresh_map s (∅ : GSet Prov)
    f !! ProvBlock (-1) = some (ProvBlock 0) ∧ f !! ProvBlock 0 = some (ProvBlock 2) :=
  ⟨rfl,rfl⟩

#print axioms DimSum.map_fold_eq_of_get
#print axioms DimSum.Stdpp.pos_to_string_string_to_pos
#print axioms DimSum.Stdpp.prod_decode_encode_fst
#print axioms DimSum.Stdpp.prod_decode_encode_snd
#print axioms DimSum.Examples.prov_countable

example (f : Ident) : static_provs f [true,false] = [ProvStatic f 0,ProvStatic f 1] := by
  rw [show [true,false] = [true] ++ [false] from rfl,static_provs_snoc]
  rfl

example (s X : GSet Prov) (p : Prov) (hp : p ∈ s) :
    ∃ q, (fresh_map s X : GMap Prov Prov) !! p = some q ∧ is_ProvBlock q ∧ q ∉ X := by
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp
    ((fresh_map_lookup_is_Some (M := GMap Prov) s X p).mpr hp)
  exact ⟨q,hq,fresh_map_is_Block s X _ _ hq,(fresh_map_lookup_Some s X _ _ hq).2⟩

section Generic
variable [params : RecLabelParams]

example (e : RecEvent) (vs : List RecVal) (h : HeapState) :
    ∃ vs' h', event_set_vals_heap e vs' h' = event_set_vals_heap e vs h := by
  split!

example (e : RecEvent) (vs : List RecVal) (h : HeapState) (s : label_state) :
    ∃ vs' h' s', event_set_vals_heap_label_state e vs' h' s' =
      event_set_vals_heap_label_state e vs h s := by
  split!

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

-- Free removes the cells but leaves the block unavailable for fresh allocation.
example :
    let l : Loc := (ProvBlock 4,0)
    heap_fresh ∅ (heap_free (heap_alloc ∅ l 1) l) = (ProvBlock 5,0) := by with_unfolding_all rfl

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

example (h : HeapState) (bs : GSet block_id) (xs : List Int) :
    xs.length = (heap_fresh_list xs bs h).length := by
  obtain ⟨_,ha⟩ := heap_alloc_list_fresh xs bs h
  exact heap_alloc_list_length _ _ _ _ ha

example (f : Ident) (s : Ident × Int) :
    fds_init_heap (<[f := [s]]>∅) !! ProvStatic f 0 = some (zero_block s.2) := by
  rw [fds_init_heap_insert _ _ _ (get?_empty _),fds_init_heap_empty,map_union_empty,
    fd_init_heap_lookup_Some]
  exact ⟨0,s,rfl,rfl,rfl⟩

example (l : Loc) (ι : label) (z : Int) :
    eval_binop OffsetOp (ValLoc l ι) (ValNum z) = some (ValLoc (l +ₗ z) ι) := rfl

example (f : Ident) (vs : List RecVal) (h : HeapState) (ς : label_state) (v : RecVal) :
    event_set_vals_heap (ERReturn v h ς) [] h = ERReturn (ValNum 0) h ς ∧
    vals_of_event (event_set_vals_heap (ERCall f [] h ς) vs h) = vs := ⟨rfl,rfl⟩

example (K : List ExprEctx) (h : HeapState) (ς : label_state) (fns : GMap Ident FnDef)
    (v : RecVal) (P : RecState.{1} → Prop) (ev : Option rec_event)
    (hp : prim_step (Rec (expr_fill K (ReturnExt false (Val v))) h ς fns) ev P) :
    ev = (¡ERReturn v h ς) ∧ P (Rec (expr_fill K (Waiting false)) h ς fns) := by
  obtain ⟨_,hs,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (by solve_sub_redexes_are_values) rfl
  cases hs
  exact ⟨rfl,_,_,_,_,rfl,rfl⟩

#print axioms DimSum.map_fold_insert_L
#print axioms DimSum.Examples.heap_alloc_list_fresh
#print axioms DimSum.Examples.heap_range_dom_h_block
#print axioms DimSum.Examples.heap_preserved_alloc
#print axioms DimSum.Examples.fds_init_heap_lookup_Some
#print axioms DimSum.Examples.fds_init_heap_union
#print axioms DimSum.Examples.fds_init_heap_disj
#print axioms DimSum.Examples.step_by_val
#print axioms DimSum.Examples.prim_step_inv_head
#print axioms DimSum.Examples.rec_vis_no_all

example (fn : FnDef) :
    (rec_static_init.{1} (PartialMap.map fndef_to_static_fndef (<[[] := fn]>∅))).st_fns !! [] = some fn := by
  dsimp only [rec_static_init,rec_init]
  rw [get?_map,get?_map,get?_insert_eq rfl,Option.map_some,Option.map_some,static_fndef_to_fndef_to_static_fndef]

example (v : RecVal) (es : List RecExpr) (e : RecExpr) (x : Ident) :
    RecExprFill (Call (Val v) (Val v :: Store e (Var x) :: es))
      [StoreLCtx (Var x),CallCtx v [v] es] e := inferInstance

-- Two occurrences of the very same value. The requested context matters.
section
variable (v : RecVal)

example : RecExprFill (Store (Val v) (Val v)) [StoreLCtx (Val v)] (Val v) := inferInstance
example : RecExprFill (Store (Val v) (Val v)) [StoreRCtx v] (Val v) := inferInstance
example : RecExprFill (Store (Val v) (Val v)) [] (Store (Val v) (Val v)) := inferInstance
example : RecExprFill (Store (Val v) (Val v)) ([] ++ [StoreLCtx (Val v)]) (Val v) := inferInstance
example : RecExprFill (Store (Val v) (Val v)) ([] ++ [StoreRCtx v]) (Val v) := inferInstance
example : RecExprFill (Store (Val v) (Val v)) [StoreLCtx (Val v)] (Val v) := by
  have h := (inferInstance : RecExprFill (Store (Val v) (Val v)) [StoreLCtx (Val v)] _)
  fail_if_success have : RecExprFill (Store (Val v) (Val v)) [LoadCtx] (Val v) := inferInstance
  exact h

example : RecExprFill (Store (Val v) (Val v)) [StoreRCtx v] (Val v) := by
  have h := (inferInstance : RecExprFill (Store (Val v) (Val v)) _ (Val v))
  exact h

example : RecExprFill (Store (Val v) (Val v)) [StoreRCtx v] (Val v) := by
  have h := (inferInstance : RecExprFill (Store (Val v) (Val v)) _ _)
  exact h
example (K : List ExprEctx) (e : RecExpr) : RecExprFill (expr_fill K e) K e := inferInstance
example (K : List ExprEctx) (e : RecExpr) :
    RecExprFill (expr_fill ([] ++ K) e) K e := inferInstance
example (K : List ExprEctx) (e : RecExpr) :
    RecExprFill (expr_fill ([] ++ ([] ++ K)) e) K e := inferInstance

example (K : List ExprEctx) (b : Bool) (e : RecExpr) :
    RecExprFill (expr_fill ([] ++ K) (ReturnExt b e)) (ReturnExtCtx b :: K) e := inferInstance
example (K : List ExprEctx) (b : Bool) (e : RecExpr) :
    RecExprFill (expr_fill ([] ++ K) (ReturnExt b e)) (ReturnExtCtx b :: K) e := by
  have h := (inferInstance : RecExprFill (expr_fill ([] ++ K) (ReturnExt b e)) (ReturnExtCtx b :: K) _)
  exact h
end

-- A value can still be the expression under the call frame. Keep
-- the first argument, the last one and the traversal order distinct.
section
variable (u v w : RecVal)

example : AsVals [Val u,Val v,Val w] [] (some (Val u,[Val v,Val w])) := by
  have first := (inferInstance : AsVals [Val u,Val v,Val w] [] (some _))
  fail_if_success have : AsVals [Val u,Val v,Val w] [u] (some (Val u,_)) := inferInstance
  exact first

example : AsVals [Val u,Val v,Val w] [u] (some (Val v,[Val w])) := by
  have middle := (inferInstance : AsVals [Val u,Val v,Val w] [_] (some (Val _,[_])))
  exact middle

example : AsVals [Val u,Val v,Val w] [u,v] (some (Val w,[])) := by
  have preferred := (inferInstance : AsVals [Val u,Val v,Val w] _ (some _))
  fail_if_success have : AsVals [Val u,Val v,Val w] _ _ := inferInstance
  fail_if_success have : AsVals _ _ (some (Val w,[])) := inferInstance
  exact preferred

example (vs : List RecVal) : AsVals (Val u :: vs.map Val) (u :: vs) none := by
  have allVals := (inferInstance : AsVals (Val u :: vs.map Val) _ none)
  exact allVals
end

namespace NamedSteps

variable (a b : Int)
    (fns : GMap Ident FnDef) (h : HeapState) (s : label_state)

def myAdd := AddOp
def myVal (z : Int) : RecExpr := Val (ValNum z)

example (op : RecBinOp) (v : RecVal) (he : eval_binop op (ValNum a) (ValNum b) = some v) :
    (Rec (BinOp (myVal a) op (myVal b)) h s fns)
    -{rec_trans.{1}}-> (fun _ _ Q => Q (Rec (Val v) h s fns)) := by
  tstep_i
  intro _ _ _
  exact ⟨v,he,id⟩

def namedGuard (b : Bool) : RecVal := ValBool b
def suspended (a b : Int) : RecExpr := BinOp (myVal a) myAdd (myVal b)

-- Keep suspended branches intact.
example (e : RecExpr) (flag : Bool) :
    (Rec (If (Val (namedGuard flag)) (suspended a b) e) h s fns)
    -{rec_trans.{1}}-> (fun _ _ Q => Q (Rec (if flag then suspended a b else e) h s fns)) := by
  tstep_i
  intro _ R _ hr
  guard_hyp hr :ₛ R (Rec (expr_fill [] (if flag then suspended a b else e)) h s fns)
  exact hr

example (n : Ordinal.{1}) (x : RecState.{1})
    (hs : Rec (Val (ValNum (a + b))) h s fns ⪯{rec_trans,rec_trans,n,true} x) :
    Rec (suspended a b) h s fns ⪯{rec_trans,rec_trans,n,false} x := by
  tstep_i
  exact hs

example (n : Ordinal.{1}) (x : RecState.{1})
    (hs : x ⪯{rec_trans,rec_trans,n,false} Rec (Val (ValNum (a + b))) h s fns) :
    x ⪯{rec_trans,rec_trans,n,false} Rec (suspended a b) h s fns := by
  tstep_s
  intro x y hx hy
  cases hx
  cases hy
  exact hs

example (n : Ordinal.{1}) (x : RecState.{1})
    (hs : Rec (Val (ValNum (a + b))) h s fns ⪯{rec_trans,rec_trans,n,true} x) :
    Rec (suspended a b) h s fns ⪯{rec_trans,rec_trans,n,false} x := by
  tstep_both
  apply TTraceEnd
  · exact hs
  · exact Std.Refl.refl _

-- The local step on the named term has precedence.
example (P : (Bool → Option rec_event → ((RecState.{1} → Prop) → Prop) → Prop) → Prop)
    [hi : TStepI rec_trans.{1} (Rec (BinOp (myVal a) myAdd (myVal b)) h s fns) P]
    (hp : ∀ G, P G) :
    Rec (BinOp (myVal a) myAdd (myVal b)) h s fns -{rec_trans.{1}}-> (fun _ _ _ => False) := by
  tstep_i
  apply hp

end NamedSteps

-- With the call frame exposed, both searches match the requested output.
example (f : Ident) (v : RecVal) (a b : Int) (K : List ExprEctx)
    (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state) :
    TStepI rec_trans.{1}
      (Rec (expr_fill K (Call (Val (ValFn f)) [Val v,BinOp (Val (ValNum a)) AddOp (Val (ValNum b))])) h ς fns)
      (fun G => G true none (fun G' =>
        G' (Rec (expr_fill (([] ++ [CallCtx (ValFn f) [v] []]) ++ K) (Val (ValNum (a + b)))) h ς fns))) := inferInstance

-- With it filled back in, eauto_tstep must first compute the output.
example (f : Ident) (v : RecVal) (a b : Int) (K : List ExprEctx)
    (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state) :
    TStepI rec_trans.{1}
      (Rec (expr_fill K (Call (Val (ValFn f)) [Val v,BinOp (Val (ValNum a)) AddOp (Val (ValNum b))])) h ς fns)
      (fun G => G true none (fun G' =>
        G' (Rec (expr_fill K (Call (Val (ValFn f)) [Val v,Val (ValNum (a + b))])) h ς fns))) := by
  eauto_tstep

example (f : Ident) (vs : List RecVal) (h : HeapState) (ς : label_state) :
    Rec (Call (Val (ValFn f)) (vs.map Val)) h ς ∅ -{rec_trans.{0}, ¡ERCall f vs h ς}->ₛ
      (· = Rec (Waiting true) h ς ∅) := by
  tstep_s
  exact .inr ⟨get?_empty _,rfl,rfl⟩

#print axioms DimSum.Examples.static_fndef_to_fndef_to_static_fndef
#print axioms DimSum.Examples.rec_step_Waiting_i
#print axioms DimSum.Examples.rec_step_Call_i
#print axioms DimSum.Examples.rec_step_Call_s
#print axioms DimSum.Examples.rec_step_Call_Ub_s
#print axioms DimSum.Examples.rec_step_BinopAdd_i
#print axioms DimSum.Examples.rec_step_BinopOffset_s
#print axioms DimSum.Examples.rec_step_AllocA_i
#print axioms DimSum.Examples.rec_step_FreeA_s

#print axioms DimSum.Examples.rec_proof
#print axioms DimSum.Examples.rec_prepost_proof

section Fold

open Iris Iris.BI Iris.ORA
local stepindex Nat

def sumFn : FnDef :=
  ⟨[],[],[],BinOp (Val (ValNum 10)) AddOp (Val (ValNum 11)),rfl⟩

def resultFn : FnDef :=
  ⟨[],[],[],Val (ValNum 21),rfl⟩

theorem fold_constants (f : Ident) :
    trefines (rec_mod.{1} (<[f := sumFn]>∅)) (rec_mod (<[f := resultFn]>∅)) := by
  apply rec_proof
  · intro k; rw [get?_insert_none_iff,get?_insert_none_iff]
  intro n Ki Ks g fn vs h ς hf
  rcases get?_insert_some_iff.mp hf with ⟨rfl,rfl⟩ | ⟨_,hm⟩
  case inr => rw [get?_empty] at hm; contradiction
  refine ⟨resultFn,get?_insert_eq rfl,rfl,?_⟩
  intro hl _ ret
  dsimp only [sumFn,resultFn,subst_static,subst_l,List.map_nil]
  tstep_i
  rintro ls ιs h' ς' ha hl
  refine ⟨by simp,?_⟩
  tstep_s
  refine ⟨ls,ιs,h',ς',ha,hl,?_⟩
  intro _
  simp only [List.map_nil,List.nil_append,subst_l,List.zip_nil_right]
  tstep_i
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
  tstep_s
  intro h'' ς'' hfree lfree
  tstep_i
  refine ⟨h'',ς'',hfree,lfree,?_⟩
  exact ret _ _ _ _ _ _ _ _ (o_le.refl _) rfl rfl rfl

private def sameResource (_ : Bool) (a b : Unit × UPred Unit) := a.2 = b.2

private instance (b : Bool) : Trans (sameResource b) (sameResource b) (sameResource b) where
  trans := Eq.trans

theorem fold_constants_wrapped (f : Ident)
    (unique : ∀ ς ς₁ ς₂, label_state_call f ς ς₁ → label_state_call f ς ς₂ → ς₁ = ς₂) :
    trefines (rec_mod.{1} (<[f := sumFn]>∅))
      (prepost_mod prepost_id.{0} prepost_id (rec_mod.{1} (<[f := resultFn]>∅)) () iprop(True)) := by
  apply rec_prepost_proof.{1} sameResource
  · exact rfl
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ _ h => h
  intro n Ki Ks g fn vs h ς s r _ hf
  rcases get?_insert_some_iff.mp hf with ⟨rfl,rfl⟩ | ⟨_,hm⟩
  case inr => rw [get?_empty] at hm; contradiction
  intro r' hsat
  obtain ⟨ς',hc⟩ := label_state_call_inhabited _ ς
  refine ⟨vs,h,ς,ς',resultFn,rfl,get?_insert_eq rfl,hc,fun hl => ⟨hl,?_⟩⟩
  intro ςi hi _ ret
  cases unique _ _ _ hc hi
  dsimp only [sumFn,resultFn,subst_static,subst_l,List.map_nil]
  tstep_i
  rintro ls ιs h' ς' ha hl
  refine ⟨by simp,?_⟩
  tstep_s
  refine ⟨ls,ιs,h',ς',ha,hl,?_⟩
  intro _
  simp only [List.map_nil,List.nil_append,subst_l,List.zip_nil_right]
  tstep_i
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
  tstep_s
  intro h'' ς'' hfree lfree
  tstep_i
  refine ⟨h'',ς'',hfree,lfree,?_⟩
  apply ret _ _ _ _ _ _ _ _ _ _ (o_le.refl _)
  exact ⟨r,rfl,rfl,hsat⟩

#print axioms fold_constants
#print axioms fold_constants_wrapped

end Fold

open Iris.Std.LawfulFiniteMap

theorem fold_constants_contextual (f : Ident) :
    rec_ctx_refines.{1} (<[f := sumFn]>∅) (<[f := resultFn]>∅) := by
  refine rec_trefines_implies_ctx_refines _ _ ?_ ?_ (fold_constants f)
  · apply LawfulSet.ext
    intro k
    by_cases he : f = k
    · rw [mem_dom_set,mem_dom_set,get?_insert_eq he,get?_insert_eq he]
      rfl
    rw [mem_dom_set,mem_dom_set,get?_insert_ne he,get?_insert_ne he]
  rw [map_insert,map_insert]
  rfl

example (p : SeqProductCase) (cs : List SeqProductCase) (e : RecEvent) (l r : GSet Ident) :
    linkFunctionalF (rec_link_filter l r) p cs e = rec_link_filterF l r p cs e := rfl

example (f : Ident) (vs : List RecVal) (h : HeapState) (ς : label_state) (cs : List SeqProductCase) :
    rec_link_filterF {f} ∅ none cs (ERCall f vs h ς) =
      some ((some SPLeft,none::cs),ERCall f vs h ς) := by
  simp [rec_link_filterF,guard]

example (v : RecVal) (h : HeapState) (ς : label_state) (cs : List SeqProductCase) :
    rec_link_filterF ∅ ∅ (some SPRight) (some SPLeft::cs) (ERReturn v h ς) =
      some ((some SPLeft,cs),ERReturn v h ς) := rfl

example (f : Ident) (h : HeapState) (ς : label_state) :
    rec_link_filterF {f} ∅ (some SPLeft) [] (ERCall f [] h ς) = none := by
  simp [rec_link_filterF,guard,failure]

example (v : RecVal) (h : HeapState) (ς : label_state) :
    rec_link_filterF ∅ ∅ (some SPLeft) [] (ERReturn v h ς) = none := rfl

example (f : Ident) (h : HeapState) (P : RecClosedState.{0} → Prop)
    (hs : RecClosedStep (RCRecvCall1 f [ValBool true] h) none P) : ∀ y, ¬P y := by
  cases hs
  rintro _ ⟨vs,he,_⟩
  cases vs <;> simp at he

end Generic

section Default
attribute [local instance] default_rec_label_params

example (f : Ident) : trefines (rec_mod.{1} (<[f := sumFn]>∅))
    (prepost_mod prepost_id.{0} prepost_id (rec_mod.{1} (<[f := resultFn]>∅)) () iprop(True)) :=
  fold_constants_wrapped f (by intro _ x y _ _; cases x; cases y; rfl)

end Default

#print axioms fold_constants_contextual
#print axioms DimSum.Examples.rec_closed_filter_vis_no_all
#print axioms DimSum.Examples.rec_linking_det
#print axioms DimSum.Examples.rec_syn_link_refines_link
#print axioms DimSum.Examples.rec_link_refines_syn_link
#print axioms DimSum.Examples.rec_trefines_implies_ctx_refines
#print axioms DimSum.Examples.rec_link_comm
#print axioms DimSum.Examples.rec_mod_respectfulIO
#print axioms DimSum.Examples.label_state_alloc_zip_with_fmap

end DimSumTest.Rec
