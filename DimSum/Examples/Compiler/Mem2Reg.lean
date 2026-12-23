/-
DimSum, dimsum_examples/compiler/mem2reg.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
public import DimSum.Examples.RecHeapBij2
import all DimSum.Examples.RecHeapBij2
import DimSum.Stdpp.Deletion
import DimSum.Examples.Compiler.Monad
import DimSum.Examples.Compiler.LinearRec
public import DimSum.Examples.Compiler.Linearize

/-! Promoting local variables to let bindings in Linear Rec. -/

@[expose] public section

namespace DimSum.Examples

open scoped CompilerRun

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS
local stepindex Nat
attribute [local instance] default_rec_label_params
universe s

namespace cr2a_mem2reg

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.error]
inductive Error
  | UsedAsLoc
  | NotSupported

attribute [rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.UsedAsLoc] Error.UsedAsLoc
attribute [rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.NotSupported] Error.NotSupported
export Error (UsedAsLoc NotSupported)

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.M]
abbrev M := compiler_monad Unit (fn_compiler_monoid (Option VarVal)) Error

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.is_var]
def is_var (e : VarVal) (x : Ident) : Bool :=
  match e with
  | VVar y => decide (x = y)
  | VVal _ => false

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.is_var_dec]
theorem is_var_dec (v : VarVal) (x : Ident) : is_var v x = decide (v = VVar x) := by
  cases v <;> simp [is_var, eq_comm]

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.lexpr_op_pass]
def lexpr_op_pass (x : Ident) : LExprOp → M LExprOp
  | LVarVal v => do
    cassert UsedAsLoc (v ≠ VVar x)
    pure (LVarVal v)
  | LBinOp v₁ o v₂ => do
    cassert UsedAsLoc (v₁ ≠ VVar x)
    cassert UsedAsLoc (v₂ ≠ VVar x)
    pure (LBinOp v₁ o v₂)
  | LLoad v =>
    if is_var v x then pure (LVarVal v) else pure (LLoad v)
  | LStore v₁ v₂ => do
    cassert UsedAsLoc (v₂ ≠ VVar x)
    if is_var v₁ x then
      cappend (fun _ => some v₂)
      pure (LVarVal v₂)
    else pure (LStore v₁ v₂)
  | LCall f args => do
    cassert UsedAsLoc (f ≠ VVar x)
    cassert UsedAsLoc (∀ v ∈ args, v ≠ VVar x)
    pure (LCall f args)

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.LLetM]
def LLetM (x : Ident) (v : Option VarVal) (e : LExpr) : LExpr :=
  match v with
  | none => e
  | some w => LLetE x (LVarVal w) e

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.pass]
def pass (x : Ident) : LExpr → M LExpr
  | LLetE v e₁ e₂ => do
    if decide (v = x) then
      let e₁' ← lexpr_op_pass x e₁
      pure (LLetE v e₁' e₂)
    else
      let p ← cscope (lexpr_op_pass x e₁)
      let e₂' ← pass x e₂
      cassert NotSupported (p.2 none ≠ some (VVar v))
      pure (LLetE v p.1 (LLetM x (p.2 none) e₂'))
  | LIf e₁ e₂ e₃ => do
    let p ← cscope (lexpr_op_pass x e₁)
    let e₂' ← pass x e₂
    let e₃' ← pass x e₃
    pure (LIf p.1 (LLetM x (p.2 none) e₂') (LLetM x (p.2 none) e₃'))
  | LEnd e => do
    let e' ← lexpr_op_pass x e
    pure (LEnd e')

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.pass_single_var]
def pass_single_var (x : Ident) (e : LExpr) (vars : List (Ident × Int)) :
    LExpr × List (Ident × Int) :=
  let res := crun () (pass x e)
  match list_find (fun y => y.1 = x) vars with
  | none => (e, vars)
  | some (i, _) =>
    match res.c_result with
    | CSuccess e' => (LLetE x (LVarVal (VVal (StaticValNum 0))) e', vars.eraseIdx i)
    | CError _ => (e, vars)

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.pass_body]
def pass_body (e : LExpr) (vars : List (Ident × Int)) : LExpr × List (Ident × Int) :=
  vars.foldr (fun xn rv => pass_single_var xn.1 rv.1 rv.2) (e, vars)

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.pass_fn]
def pass_fn (f : LFnDef) : LFnDef :=
  let (e, vars) := pass_body f.lfd_body f.lfd_vars
  ⟨f.lfd_args, f.lfd_static_vars, vars, e⟩

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.pass_fn_args]
theorem pass_fn_args (f : LFnDef) : (pass_fn f).lfd_args = f.lfd_args := rfl

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.pass_fn_statics]
theorem pass_fn_statics (f : LFnDef) : (pass_fn f).lfd_static_vars = f.lfd_static_vars := rfl

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.test_opt_fn]
def test_opt_fn (f : FnDef) :=
  let s := fndef_to_static_fndef f
  let c := cr2a_linearize.pass_fn s
  let d := pass_fn <$> c
  d

local notation "idn" => Ident.ofString

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.test_fn_1]
def test_fn_1 : FnDef :=
  ⟨[idn "y"], [(idn "static", 42)], [(idn "x", 4)],
    LetE (idn "_") (Store (Var (idn "x")) (Val (ValNum 1))) (Load (Var (idn "x"))), rfl⟩

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.test_fn_2]
def test_fn_2 : FnDef :=
  ⟨[idn "y"], [(idn "static", 42)], [(idn "x", 4), (idn "z", 4)],
    LetE (idn "_") (Store (Var (idn "x")) (Val (ValNum 1)))
      (LetE (idn "_") (Store (Var (idn "z")) (Val (ValNum 1)))
        (BinOp (Load (Var (idn "x"))) AddOp (Var (idn "z")))), rfl⟩

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.test_fn_3]
def test_fn_3 : FnDef :=
  ⟨[idn "y"], [(idn "static", 42)], [(idn "x", 4)],
    BinOp (BinOp (Var (idn "y")) OffsetOp (Val (ValNum 2))) AddOp
      (Call (Val (ValFn (idn "f"))) [Load (Var (idn "x")), Val (ValNum 1)]), rfl⟩

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.test_fn_4]
def test_fn_4 : FnDef :=
  ⟨[idn "x"], [(idn "static", 42)], [(idn "y", 1)],
    LetE (idn "_") (Store (Var (idn "y")) (Var (idn "x")))
      (BinOp (Load (Var (idn "y"))) AddOp (Load (Var (idn "y")))), rfl⟩

noncomputable section verification
local bi (UPred heap_bijUR)

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.lexpr_tsim_var_val]
theorem lexpr_tsim_var_val (v : VarVal) (es ei : RecExpr) (Ks Ki : List ExprEctx)
    (vss vsi : GMap Ident RecVal) (x : Ident) (n : Ordinal.{s}) (hi hs : HeapState)
    (fns₁ fns₂ : GMap Ident FnDef) (rf : uPred_small heap_bijUR) (r : UPred heap_bijUR)
    [hfs : RecExprFill es Ks (subst_map vss (var_val_to_expr v))]
    [hfi : RecExprFill ei Ki (subst_map vsi (var_val_to_expr v))]
    (hd : (FiniteMap.dom_set vss : GSet Ident) ⊆ FiniteMap.dom_set vsi) (hne : v ≠ VVar x)
    (hsat : satisfiable iprop(([∗map] _k ↦ vi;vs ∈ (delete vsi x);(delete vss x), val_in_bij vi vs) ∗ r))
    (cont : ∀ v' w', subst_map vsi (var_val_to_expr v) = Val v' →
      subst_map vss (var_val_to_expr v) = Val w' →
      satisfiable iprop(([∗map] _k ↦ vi;vs ∈ (delete vsi x);(delete vss x), val_in_bij vi vs) ∗ val_in_bij v' w' ∗ r) →
      Rec (expr_fill Ki (Val v')) hi () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n, true}
        ((SMProg,Rec (expr_fill Ks (Val w')) hs () fns₂),((PPInside,()),rf))) :
    Rec ei hi () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n, true} ((SMProg,Rec es hs () fns₂),((PPInside,()),rf)) := by
  obtain ⟨rfl⟩ := hfs
  obtain ⟨rfl⟩ := hfi
  cases v with
  | VVar y =>
    simp only [var_val_to_expr, subst_map] at cont ⊢
    cases he : vss !! y with
    | none => tstep_s
    | some v =>
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
        (mem_dom_set.mp (hd y (mem_dom_set.mpr (Option.isSome_of_eq_some he))))
      rw [hw]
      refine cont w v (by rw [hw]) (by rw [he]) ?_
      have hxy : x ≠ y := by rintro rfl; contradiction
      iSatMono hsat
      iintro ⟨#hm,hr⟩
      iframe hm hr
      iapply bigSepM2_lookup ((get?_delete_ne hxy).trans hw) ((get?_delete_ne hxy).trans he) $$ hm
  | VVal w =>
    refine cont _ _ rfl rfl ?_
    iSatMono hsat
    iintro ⟨hm,hr⟩
    iframe
    cases w <;> simp only [static_val_to_val,val_in_bij] <;> ipureintro <;> trivial

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.lexpr_tsim_var_val_call]
theorem lexpr_tsim_var_val_call (vs' ws' : List RecVal) (ys : List VarVal) (es ei : RecExpr)
    (Ks Ki : List ExprEctx) (vss vsi : GMap Ident RecVal) (x : Ident)
    (n : Ordinal.{s}) (hi hs : HeapState) (fns₁ fns₂ : GMap Ident FnDef)
    (rf : uPred_small heap_bijUR) (fi fs : RecVal) (r : UPred heap_bijUR)
    [hfi : RecExprFill ei Ki (Call (Val fi) (vs'.map Val ++ (ys.map var_val_to_expr).map (subst_map vsi)))]
    [hfs : RecExprFill es Ks (Call (Val fs) (ws'.map Val ++ (ys.map var_val_to_expr).map (subst_map vss)))]
    (hd : (FiniteMap.dom_set vss : GSet Ident) ⊆ FiniteMap.dom_set vsi)
    (hall : ∀ v ∈ ys, v ≠ VVar x)
    (hsat : satisfiable iprop(([∗map] _k ↦ vi;vs ∈ (delete vsi x);(delete vss x), val_in_bij vi vs) ∗
      ([∗list] _j ↦ v;w ∈ vs';ws', val_in_bij v w) ∗ r))
    (cont : ∀ (vs ws : List RecVal),
      satisfiable iprop(([∗map] _k ↦ vi;vs ∈ (delete vsi x);(delete vss x), val_in_bij vi vs) ∗
        ([∗list] _j ↦ v;w ∈ vs' ++ vs;ws' ++ ws, val_in_bij v w) ∗ r) →
      Rec (expr_fill Ki (Call (Val fi) ((vs' ++ vs).map Val))) hi () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n, true}
        ((SMProg,Rec (expr_fill Ks (Call (Val fs) ((ws' ++ ws).map Val))) hs () fns₂),((PPInside,()),rf))) :
    Rec ei hi () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n, true} ((SMProg,Rec es hs () fns₂),((PPInside,()),rf)) := by
  obtain ⟨rfl⟩ := hfi
  obtain ⟨rfl⟩ := hfs
  induction ys generalizing vs' ws' with
  | nil =>
    specialize cont [] []
    simp only [List.map_nil, List.append_nil] at cont ⊢
    exact cont hsat
  | cons y ys ih =>
    refine @lexpr_tsim_var_val y _ _ _ _ vss vsi x n hi hs fns₁ fns₂ rf _
      (rec_expr_fill_expr_fill _ Ks _ _ (he := rec_expr_fill_expr_fill _
        [CallCtx fs ws' ((ys.map var_val_to_expr).map (subst_map vss))] _ _ (he := rec_expr_fill_end _)))
      (rec_expr_fill_expr_fill _ Ki _ _ (he := rec_expr_fill_expr_fill _
        [CallCtx fi vs' ((ys.map var_val_to_expr).map (subst_map vsi))] _ _ (he := rec_expr_fill_end _)))
      hd (hall _ (.head _)) hsat ?_
    clear hsat
    intro v w _ _ hsat
    simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
    have happ (xs : List RecVal) (x : RecVal) (l : List RecExpr) :
        xs.map Val ++ Val x :: l = (xs ++ [x]).map Val ++ l := by simp
    rw [happ, happ]
    refine ih (vs' ++ [v]) (ws' ++ [w]) (fun a ha => hall a (.tail _ ha)) ?_ ?_
    · iSatMono hsat
      iintro ⟨hm,hv,hl,hr⟩
      iframe
      iapply bigSepL2_nil.mpr
      itrivial
    intro vs ws hvs
    simp only [List.append_assoc] at hvs ⊢
    exact cont (v::vs) (w::ws) hvs

section Operations
private def OpSim (es' : LExprOp) : Prop :=
  ∀ (ei' : LExprOp) (Ki : List ExprEctx) (Ks : List ExprEctx)
    (x : Ident) (k : Int) (l : Loc) (ι : label)
    (n : Ordinal.{s}) (hi hs : HeapState) (fns₁ fns₂ : GMap Ident FnDef) (INV : UPred heap_bijUR)
    (vsi vss : GMap Ident RecVal) (wi ws : RecVal) (r rf : UPred heap_bijUR)
    (f : Option VarVal → Option VarVal)
    (_hc : rec_heap_bij_call n fns₁ fns₂ INV)
    (_cont : ∀ w₁ w₂, (((f none).map var_val_to_expr).map (subst_map vsi)).getD (Val wi) = Val w₁ →
      rec_heap_bij_return n fns₁ fns₂ Ki Ks
        iprop(r ∗ (l.1 ↦∗hs (<[(0 : Int) := w₂]>(zero_block k))) ∗ val_in_bij w₁ w₂) INV)
    (_hsat : satisfiable iprop(([∗map] _k ↦ vi;vs ∈ (delete vsi x);(delete vss x), val_in_bij vi vs) ∗
      heap_bij_inv hi hs [] ∗ val_in_bij wi ws ∗ (l.1 ↦∗hs (<[(0 : Int) := ws]>(zero_block k))) ∗
      INV ∗ r ∗ rf))
    (_hxs : vss !! x = some (ValLoc l ι)) (_hxi : vsi !! x = some wi)
    (_hd : (FiniteMap.dom_set vss : GSet Ident) ⊆ FiniteMap.dom_set vsi) (_hl : l.2 = 0)
    (_hr : crun () (lexpr_op_pass x es') = CResult () f (CSuccess ei')),
    Rec (expr_fill Ki (subst_map vsi (lexpr_op_to_expr ei'))) hi () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n, true}
      ((SMProg,Rec (expr_fill Ks (subst_map vss (lexpr_op_to_expr es'))) hs () fns₂),
        ((PPInside,()),uPred_shrink rf))

private theorem opVal (v : VarVal) : OpSim.{s} (LVarVal v) := by
  intro ei' Ki Ks x k l ι n hi hs fns₁ fns₂ INV vsi vss wi ws r rf f hc cont hsat hxs hxi hd hl hr
  simp [lexpr_op_pass, Bind.bind, Pure.pure, _root_.and_assoc] at hr
  obtain ⟨hv, rfl, rfl⟩ := hr
  simp only [lexpr_op_to_expr]
  refine lexpr_tsim_var_val v _ _ _ _ vss vsi x n hi hs fns₁ fns₂ (uPred_shrink rf) _
    hd hv hsat ?_
  intro v₁ v₂ _ _ hsat'
  apply cont wi ws rfl n v₁ v₂ hi hs rf true (o_le.refl _)
  iSatMono hsat'
  iintro ⟨-,hv,hb,hw,hl,hi,hr,hrf⟩
  iframe

private theorem opBin (a : VarVal) (op : RecBinOp) (b : VarVal) :
    OpSim.{s} (LBinOp a op b) := by
  intro ei' Ki Ks x k l ι n hi hs fns₁ fns₂ INV vsi vss wi ws r rf f hc cont hsat hxs hxi hd hl hr
  simp [lexpr_op_pass, Bind.bind, Pure.pure, _root_.and_assoc] at hr
  obtain ⟨ha, hb, rfl, rfl⟩ := hr
  simp only [lexpr_op_to_expr, subst_map]
  refine lexpr_tsim_var_val a _ _ _ _ vss vsi x n
    hi hs fns₁ fns₂ (uPred_shrink rf) _ hd ha hsat ?_
  intro v₁ w₁ _ _ h₁
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  refine lexpr_tsim_var_val b _ _ _ _ vss vsi x n
    hi hs fns₁ fns₂ (uPred_shrink rf) _ hd hb h₁ ?_
  intro v₂ w₂ _ _ h₂
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  tstep_s
  intro w he
  iSatStart h₂
  iintro ⟨-,hv₂,hv₁,hb,hw,hl,hi,hr,hrf⟩
  ihave ⟨%v,%hv,hv⟩ := eval_binop_bij op w₁ w₂ v₁ v₂ w he $$ hv₁ hv₂
  iSatStop hsat'
  tstep_i
  refine ⟨v, hv, ?_⟩
  apply cont wi ws rfl _ _ _ _ _ _ _ (o_le.refl _)
  iSatMono hsat'
  iframe

private theorem opLoad (v : VarVal) : OpSim.{s} (LLoad v) := by
  intro ei' Ki Ks x k l ι n hi hs fns₁ fns₂ INV vsi vss wi ws r rf f hc cont hsat hxs hxi hd hl hr
  rw [lexpr_op_pass, is_var_dec] at hr
  by_cases hv : v = VVar x
  · subst v
    simp [Pure.pure] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp only [lexpr_op_to_expr, var_val_to_expr, subst_map, hxs, hxi]
    tstep_s
    intro l' ι' w he hlook
    cases he
    apply cont wi ws rfl _ _ _ _ _ _ _ (o_le.refl _)
    iSatMono hsat
    iintro ⟨-,hb,#hw,hblock,hi,hr,hrf⟩
    ihave %he := heap_bij_inv_lookup_block_s l.1 _ _ _ [] _ $$ hb hblock
    rw [h_block_lookup2, he, hl, get?_insert_eq rfl] at hlook
    cases hlook
    iframe hb hw hblock hi hr hrf
  simp [hv, Pure.pure] at hr
  obtain ⟨rfl, rfl⟩ := hr
  simp only [lexpr_op_to_expr, subst_map]
  refine lexpr_tsim_var_val v _ _ _ _ vss vsi x n
    hi hs fns₁ fns₂ (uPred_shrink rf) _ hd hv hsat ?_
  intro v₁ v₂ _ _ hsat'
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  tstep_s
  rintro l' ⟨⟩ w rfl hlook
  iSatStart hsat'
  iintro ⟨-,hv,hb,hw,hblock,hi,hr,hrf⟩
  cases v₁ <;> try (simp only [val_in_bij]; icases hv with %h; contradiction)
  rename_i li t _
  rw [show val_in_bij (ValLoc li t) (ValLoc l' ()) = loc_in_bij li l' from rfl]
  ihave ⟨%u,%hu,#hu⟩ := heap_bij_inv_lookup hi hs li l' w [] hlook (by simp) $$ hb hv
  iSatStop hsat''
  tstep_i
  refine ⟨u, hu, ?_⟩
  apply cont wi ws rfl _ _ _ _ _ _ _ (o_le.refl _)
  iSatMono hsat''
  iframe hb hu hw hblock hi hr hrf

private theorem opStore (a b : VarVal) : OpSim.{s} (LStore a b) := by
  intro ei' Ki Ks x k l ι n hi hs fns₁ fns₂ INV vsi vss wi ws r rf f hc cont hsat hxs hxi hd hl hr
  simp only [lexpr_op_pass, is_var_dec] at hr
  by_cases ha : a = VVar x
  · subst a
    simp [Bind.bind, Pure.pure, _root_.and_assoc] at hr
    obtain ⟨hb, rfl, rfl⟩ := hr
    simp only [lexpr_op_to_expr, subst_map, show var_val_to_expr (VVar x) = Var x from rfl, hxs]
    refine lexpr_tsim_var_val b _ _ _ _ vss vsi x n
      hi hs fns₁ fns₂ (uPred_shrink rf) _ hd hb hsat ?_
    intro w₁ w₂ he _ hsat'
    simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
    tstep_s
    intro l' ι' he' halive
    cases he'
    apply cont w₁ w₂ he _ _ _ _ _ _ _ (o_le.refl _)
    iSatMonoBupd hsat'
    iintro ⟨-,#hv,hb,-,hblock,hi,hr,hrf⟩
    imod heap_bij_inv_update_in_block_s hi hs l w₂ [] _ halive $$ hb hblock with ⟨hb,hblock⟩
    imodintro
    rw [hl, insert_insert_same]
    iframe hb hv hblock hi hr hrf
  simp [ha, Bind.bind, Pure.pure, _root_.and_assoc] at hr
  obtain ⟨hb, rfl, rfl⟩ := hr
  simp only [lexpr_op_to_expr, subst_map]
  refine lexpr_tsim_var_val a _ _ _ _ vss vsi x n
    hi hs fns₁ fns₂ (uPred_shrink rf) _ hd ha hsat ?_
  intro w₁ w₂ _ _ h₁
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  refine lexpr_tsim_var_val b _ _ _ _ vss vsi x n
    hi hs fns₁ fns₂ (uPred_shrink rf) _ hd hb h₁ ?_
  intro u₁ u₂ _ _ h₂
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  tstep_s
  rintro l' ⟨⟩ rfl halive
  iSatStartBupd h₂
  iintro ⟨-,#hu,hv,hb,hw,hblock,hi,hr,hrf⟩
  cases w₁ <;> try (simp only [val_in_bij]; icases hv with %h; contradiction)
  rename_i li t _
  rw [show val_in_bij (ValLoc li t) (ValLoc l' ()) = loc_in_bij li l' from rfl]
  ihave %halive' := heap_bij_inv_alive hi hs li l' [] halive (by simp) $$ hb hv
  imod heap_bij_inv_update hi hs li l' u₁ u₂ [] (by simp) halive $$ hb hv hu with hb
  imodintro
  iSatStop hsat'
  tstep_i
  refine ⟨halive', ?_⟩
  apply cont wi ws rfl _ _ _ _ _ _ _ (o_le.refl _)
  iSatMono hsat'
  iframe hb hw hu hblock hi hr hrf

private theorem opCall (a : VarVal) (args : List VarVal) :
    OpSim.{s} (LCall a args) := by
  intro ei' Ki Ks x k l ι n hi hs fns₁ fns₂ INV vsi vss wi ws r rf f hc cont hsat hxs hxi hd hl hr
  simp [lexpr_op_pass, Bind.bind, Pure.pure, _root_.and_assoc] at hr
  obtain ⟨ha, hargs, rfl, rfl⟩ := hr
  simp only [lexpr_op_to_expr, subst_map, subst_map_mapArgs]
  refine lexpr_tsim_var_val a _ _ _ _ vss vsi x n
    hi hs fns₁ fns₂ (uPred_shrink rf) _ hd ha hsat ?_
  intro w₁ w₂ _ _ h₁
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  refine @lexpr_tsim_var_val_call [] [] args _ _ Ks Ki vss vsi x n hi hs fns₁ fns₂
    (uPred_shrink rf) w₁ w₂
    iprop(val_in_bij w₁ w₂ ∗ heap_bij_inv hi hs [] ∗ val_in_bij wi ws ∗
      (l.1 ↦∗hs (<[(0 : Int) := ws]>(zero_block k))) ∗ INV ∗ r ∗ rf)
    (rec_expr_fill_expr_fill _ Ki _ _ (he := rec_expr_fill_end _))
    (rec_expr_fill_expr_fill _ Ks _ _ (he := rec_expr_fill_end _)) hd hargs ?_ ?_
  · iSatMono h₁
    iintro ⟨hm,h⟩
    iframe
    iapply bigSepL2_nil.mpr
    itrivial
  intro vs us h₂
  simp only [List.nil_append] at h₂ ⊢
  tstep_s
  rintro g rfl
  iSatStart h₂
  iintro ⟨-,ha,hf,hb,hw,hblock,hi,hr,hrf⟩
  cases w₁ <;> try (simp only [val_in_bij]; icases hf with %h; contradiction)
  rename_i name _
  rw [show val_in_bij (ValFn name) (ValFn g) = iprop(⌜name = g⌝) from rfl]
  icases hf with %he
  subst name
  iSatStop hsat'
  have hall (vs : List RecVal) : List.Forall₂ (fun e v => e = Val v) (vs.map Val) vs := by
    induction vs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons rfl ih
  refine hc n g _ _ Ki Ks (vs.map Val) (us.map Val) vs us hi hs _
    iprop(r ∗ (l.1 ↦∗hs (<[(0 : Int) := ws]>(zero_block k))) ∗ val_in_bij wi ws)
    rf inferInstance inferInstance (o_le.refl _) (hall _) (hall _) ?_
    (fun v₁ v₂ hi hs rf => cont wi ws rfl n v₁ v₂ hi hs rf true (o_le.refl _))
  iSatMono hsat'
  iframe

end Operations

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.pass_lexpr_op_correct]
theorem pass_lexpr_op_correct (ei' : LExprOp) (Ki : List ExprEctx) (ei : RecExpr) (Ks : List ExprEctx)
    (es : RecExpr) (es' : LExprOp) (x : Ident) (k : Int) (l : Loc) (ι : label)
    (n : Ordinal.{s}) (hi hs : HeapState) (fns₁ fns₂ : GMap Ident FnDef) (INV : UPred heap_bijUR)
    (vsi vss : GMap Ident RecVal) (wi ws : RecVal) (r rf : UPred heap_bijUR)
    (f : Option VarVal → Option VarVal)
    [hfs : RecExprFill es Ks (subst_map vss (lexpr_op_to_expr es'))]
    [hfi : RecExprFill ei Ki (subst_map vsi (lexpr_op_to_expr ei'))]
    (hc : rec_heap_bij_call n fns₁ fns₂ INV)
    (cont : ∀ w₁ w₂, (((f none).map var_val_to_expr).map (subst_map vsi)).getD (Val wi) = Val w₁ →
      rec_heap_bij_return n fns₁ fns₂ Ki Ks
        iprop(r ∗ (l.1 ↦∗hs (<[(0 : Int) := w₂]>(zero_block k))) ∗ val_in_bij w₁ w₂) INV)
    (hsat : satisfiable iprop(([∗map] _k ↦ vi;vs ∈ (delete vsi x);(delete vss x), val_in_bij vi vs) ∗
      heap_bij_inv hi hs [] ∗ val_in_bij wi ws ∗ (l.1 ↦∗hs (<[(0 : Int) := ws]>(zero_block k))) ∗
      INV ∗ r ∗ rf))
    (hxs : vss !! x = some (ValLoc l ι)) (hxi : vsi !! x = some wi)
    (hd : (FiniteMap.dom_set vss : GSet Ident) ⊆ FiniteMap.dom_set vsi) (hl : l.2 = 0)
    (hr : crun () (lexpr_op_pass x es') = CResult () f (CSuccess ei')) :
    Rec ei hi () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n, true} ((SMProg,Rec es hs () fns₂),((PPInside,()),uPred_shrink rf)) := by
  rw [hfi.rec_expr_fill_proof, hfs.rec_expr_fill_proof]
  have ho : OpSim.{s} es' := by
    cases es' with
    | LVarVal v => exact opVal v
    | LBinOp a op b => exact opBin a op b
    | LLoad a => exact opLoad a
    | LStore a b => exact opStore a b
    | LCall a args => exact opCall a args
  exact ho ei' Ki Ks x k l ι n hi hs fns₁ fns₂ INV vsi vss wi ws r rf f
    hc cont hsat hxs hxi hd hl hr

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.LLetM_sim]
theorem LLetM_sim (Ki Ks : List ExprEctx) (vsi vss : GMap Ident RecVal) (x : Ident)
    (o : Option VarVal) (ei es : LExpr) (n : Ordinal.{s}) (hi hs : HeapState)
    (fns₁ fns₂ : GMap Ident FnDef) (rf : uPred_small heap_bijUR) (vi wi : RecVal)
    (hi' : vsi !! x = some vi)
    (he : ((o.map var_val_to_expr).map (subst_map vsi)).getD (Val vi) = Val wi)
    (hsim : Rec (expr_fill Ki (subst_map (<[x := wi]>vsi) (lexpr_to_expr ei))) hi () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n, true}
      ((SMProg,Rec (expr_fill Ks (subst_map vss (lexpr_to_expr es))) hs () fns₂),((PPInside,()),rf))) :
    Rec (expr_fill Ki (subst_map vsi (lexpr_to_expr (LLetM x o ei)))) hi () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n, true}
      ((SMProg,Rec (expr_fill Ks (subst_map vss (lexpr_to_expr es))) hs () fns₂),((PPInside,()),rf)) := by
  cases o with
  | some v =>
    simp only [Option.map_some, Option.getD_some] at he
    simp only [LLetM, lexpr_to_expr, lexpr_op_to_expr, subst_map, he]
    tstep_i
    rw [← subst_subst_map_delete]
    exact hsim
  | none =>
    cases he
    rw [insert_get? hi'] at hsim
    exact hsim

section Pass

private def BodySim (es' : LExpr) : Prop :=
  ∀ (r rf : UPred heap_bijUR) (ei' : LExpr) (Ki : List ExprEctx)
    (Ks : List ExprEctx) (x : Ident) (l : Loc) (n : Ordinal.{s})
    (k : Int) (h h' : HeapState) (fns₁ fns₂ : GMap Ident FnDef) (INV : UPred heap_bijUR)
    (vsi vss : GMap Ident RecVal) (vi vs : RecVal) (r_p : Option VarVal → Option VarVal)
    (_hl : l.2 = 0)
    (_hc : rec_heap_bij_call n fns₁ fns₂ INV)
    (_cont : ∀ w, rec_heap_bij_return n fns₁ fns₂ Ki Ks
      iprop(r ∗ (l.1 ↦∗hs (<[(0 : Int) := w]>(zero_block k)))) INV)
    (_hxs : vss !! x = some (ValLoc l ())) (_hxi : vsi !! x = some vi)
    (_hd : (FiniteMap.dom_set vss : GSet Ident) ⊆ FiniteMap.dom_set vsi)
    (_hsat : satisfiable iprop(heap_bij_inv h h' [] ∗
      (l.1 ↦∗hs (<[(0 : Int) := vs]>(zero_block k))) ∗ val_in_bij vi vs ∗
      ([∗map] _k ↦ vi;vs ∈ (delete vsi x);(delete vss x), val_in_bij vi vs) ∗ INV ∗ r ∗ rf))
    (_hr : crun () (pass x es') = CResult () r_p (CSuccess ei')),
    Rec (expr_fill Ki (subst_map vsi (lexpr_to_expr ei'))) h () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n, true}
      ((SMProg,Rec (expr_fill Ks (subst_map vss (lexpr_to_expr es'))) h' () fns₂),
        ((PPInside,()),uPred_shrink rf))

private theorem domInsert {vss vsi : GMap Ident RecVal}
    (hd : (FiniteMap.dom_set vss : GSet Ident) ⊆ FiniteMap.dom_set vsi) (x : Ident) (vi vs : RecVal) :
    (FiniteMap.dom_set (<[x := vs]>vss) : GSet Ident) ⊆ FiniteMap.dom_set (<[x := vi]>vsi) := by
  intro y hy
  rw [mem_dom_set,get?_insert_isSome] at hy ⊢
  exact hy.imp_right fun h => ⟨h.1,mem_dom_set.mp (hd y (mem_dom_set.mpr h.2))⟩

private theorem domUpdate {vss vsi : GMap Ident RecVal}
    (hd : (FiniteMap.dom_set vss : GSet Ident) ⊆ FiniteMap.dom_set vsi) (x : Ident) (vi : RecVal) :
    (FiniteMap.dom_set vss : GSet Ident) ⊆ FiniteMap.dom_set (<[x := vi]>vsi) := by
  intro y hy
  rw [mem_dom_set, get?_insert_isSome]
  by_cases e : x = y
  · exact .inl e
  exact .inr ⟨e, mem_dom_set.mp (hd _ hy)⟩

private theorem bodyEnd (op : LExprOp) : BodySim.{s} (LEnd op) := by
  intro r rf ei' Ki Ks x l n k h h' fns₁ fns₂ INV vsi vss vi vs r_p hl hc cont hxs hxi hd hsat hr
  simp [pass, Bind.bind, Pure.pure, _root_.and_assoc] at hr
  obtain ⟨⟨⟩, _, op', hop, rfl, rfl⟩ := hr
  simp only [lexpr_to_expr]
  refine pass_lexpr_op_correct op' _ _ _ _ op x k l () n h h' fns₁ fns₂ INV vsi vss
    vi vs r rf r_p hc ?_ ?_ hxs hxi hd hl hop
  · intro w₁ w₂ _ n' v₁ v₂ h₁ h₂ rf' b hn hret
    apply cont w₂ n' v₁ v₂ h₁ h₂ rf' b hn
    iSatMono hret
    iintro ⟨hb,hv,hi,⟨hr,hl,-⟩,hrf⟩
    iframe
  iSatMono hsat
  iintro ⟨hb,hl,hv,hm,hi,hr,hrf⟩
  iframe

private theorem bodyLet (y : Ident) (op : LExprOp) {e : LExpr} (ih : BodySim.{s} e) :
    BodySim.{s} (LLetE y op e) := by
  intro r rf ei' Ki Ks x l n k h h' fns₁ fns₂ INV vsi vss vi vs r_p hl hc cont hxs hxi hd hsat hr
  rw [pass] at hr
  by_cases hy : y = x
  · subst y
    simp [Bind.bind, Pure.pure, _root_.and_assoc] at hr
    obtain ⟨⟨⟩, _, op', hop, rfl, rfl⟩ := hr
    simp only [lexpr_to_expr, subst_map]
    refine pass_lexpr_op_correct op' _ _ _ _ op x k l ()
      n h h' fns₁ fns₂ INV vsi vss vi vs iprop(([∗map] _k ↦ vi;vs ∈ (delete vsi x);(delete vss x), val_in_bij vi vs) ∗ r) rf r_p
      hc ?_ ?_ hxs hxi hd hl hop
    case refine_2 =>
      iSatMono hsat
      iintro ⟨hb,hl,hv,#hm,hi,hr,hrf⟩
      iframe hb hl hv hm hi hr hrf
    intro w₁ w₂ hdef n' v₁ v₂ h₁ h₂ rf' flag hn hret
    simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
    tstep_s
    tstep_i
    rw [← subst_subst_map_delete, ← subst_subst_map_delete]
    refine @rec_heap_bij_sim_refl_static INV (<[x := v₂]>vss) (<[x := v₁]>vsi)
      (lexpr_to_expr e) _ _ h₁ h₂ n' true Ki Ks fns₁ fns₂
      iprop(r ∗ (l.1 ↦∗hs (<[(0 : Int) := w₂]>(zero_block k)))) rf'
      inferInstance inferInstance (domInsert hd x v₁ v₂) (rec_heap_bij_call_mono _ _ _ _ _ hc hn)
      (rec_heap_bij_return_mono _ _ _ _ _ _ _ _ (cont w₂) hn) (lexpr_is_static _) ?_
    iSatMono hret
    iintro ⟨hb,hv,hi,⟨⟨hm,hr⟩,hl,-⟩,hrf⟩
    iframe hb hi hr hl hrf
    iapply bigSepM2_insert_delete.mpr
    iframe
  simp [hy, Bind.bind, Pure.pure, _root_.and_assoc, -Prod.exists] at hr
  obtain ⟨⟨⟩, _, p, hp, f, ⟨⟨⟩, _, e', he, hne, rfl, rfl⟩, rfl⟩ := hr
  obtain ⟨hop, rfl⟩ := (cscope_success ..).mp hp
  simp only [lexpr_to_expr, subst_map]
  refine pass_lexpr_op_correct p.1 _ _ _ _ op x k l ()
    n h h' fns₁ fns₂ INV vsi vss vi vs iprop(([∗map] _k ↦ vi;vs ∈ (delete vsi x);(delete vss x), val_in_bij vi vs) ∗ r) rf p.2
    hc ?_ ?_ hxs hxi hd hl hop
  case refine_2 =>
    iSatMono hsat
    iintro ⟨hb,hl,hv,#hm,hi,hr,hrf⟩
    iframe hb hl hv hm hi hr hrf
  intro w₁ w₂ hdef n' v₁ v₂ h₁ h₂ rf' flag hn hret
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  tstep_s
  tstep_i
  rw [← subst_subst_map_delete, ← subst_subst_map_delete]
  refine LLetM_sim Ki Ks _ _ x (p.2 none) e' e n' h₁ h₂ fns₁ fns₂ (uPred_shrink rf') vi w₁
    ((get?_insert_ne hy).trans hxi) ?_ ?_
  · cases ho : p.2 none with
    | none => rw [ho] at hdef; exact hdef
    | some a =>
      rw [ho] at hne hdef
      cases a with
      | VVal => exact hdef
      | VVar z =>
        have hyz : y ≠ z := by rintro rfl; contradiction
        simpa only [Option.map_some, Option.getD_some, var_val_to_expr, subst_map, get?_insert_ne hyz]
          using hdef
  refine ih r rf' e' Ki Ks x l n' k h₁ h₂ fns₁ fns₂ INV (<[x := w₁]>(<[y := v₁]>vsi))
    (<[y := v₂]>vss) w₁ w₂ f hl (rec_heap_bij_call_mono _ _ _ _ _ hc hn)
    (fun w => rec_heap_bij_return_mono _ _ _ _ _ _ _ _ (cont w) hn)
    ((get?_insert_ne hy).trans hxs) (get?_insert_eq rfl)
    (domUpdate (domInsert hd y v₁ v₂) x w₁) ?_ he
  iSatMono hret
  iintro ⟨hb,hv,hi,⟨⟨hm,hr⟩,hl,hw⟩,hrf⟩
  iframe hb hi hr hl hw hrf
  rw [delete_insert, delete_insert_of_ne hy, delete_insert_of_ne hy]
  iapply bigSepM2_insert_elim (Φ := fun _ => val_in_bij) (i := y) $$ hv hm

private theorem bodyIf (op : LExprOp) {a b : LExpr} (ha : BodySim.{s} a) (hb : BodySim.{s} b) :
    BodySim.{s} (LIf op a b) := by
  intro r rf ei' Ki Ks x l n k h h' fns₁ fns₂ INV vsi vss vi vs r_p hl hc cont hxs hxi hd hsat hr
  simp [pass, Bind.bind, Pure.pure, _root_.and_assoc, -Prod.exists] at hr
  obtain ⟨⟨⟩, _, p, hp, _, ⟨⟨⟩, f, a', hra, g, ⟨⟨⟩, _, b', hrb, rfl, rfl⟩, rfl⟩, rfl⟩ := hr
  obtain ⟨hop, rfl⟩ := (cscope_success ..).mp hp
  simp only [lexpr_to_expr, subst_map]
  refine pass_lexpr_op_correct p.1 _ _ _ _ op x k l ()
    n h h' fns₁ fns₂ INV vsi vss vi vs iprop(([∗map] _k ↦ vi;vs ∈ (delete vsi x);(delete vss x), val_in_bij vi vs) ∗ r) rf p.2
    hc ?_ ?_ hxs hxi hd hl hop
  case refine_2 =>
    iSatMono hsat
    iintro ⟨hb,hl,hv,#hm,hi,hr,hrf⟩
    iframe hb hl hv hm hi hr hrf
  intro w₁ w₂ hdef n' v₁ v₂ h₁ h₂ rf' flag hn hret
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  tstep_s
  rintro d rfl
  have he : v₁ = ValBool d := by
    iSatStart hret
    iintro ⟨-,hv,-⟩
    cases v₁ <;> simp only [val_in_bij] <;> icases hv with %he
    all_goals try contradiction
    iSatStop
    rw [he]
  subst v₁
  tstep_i
  have hsat' : satisfiable iprop(heap_bij_inv h₁ h₂ [] ∗
      (l.1 ↦∗hs (<[(0 : Int) := w₂]>(zero_block k))) ∗ val_in_bij w₁ w₂ ∗
      ([∗map] _k ↦ vi;vs ∈ (delete (<[x := w₁]>vsi) x);(delete vss x), val_in_bij vi vs) ∗
      INV ∗ r ∗ rf') := by
    iSatMono hret
    iintro ⟨hb,-,hi,⟨⟨hm,hr⟩,hl,hw⟩,hrf⟩
    rw [delete_insert]
    iframe
  cases d
  · apply LLetM_sim Ki Ks vsi vss x (p.2 none) b' b n' h₁ h₂ fns₁ fns₂ _ vi w₁ hxi hdef
    exact hb r rf' b' Ki Ks x l n' k h₁ h₂ fns₁ fns₂ INV _ vss w₁ w₂ g hl
      (rec_heap_bij_call_mono _ _ _ _ _ hc hn)
      (fun w => rec_heap_bij_return_mono _ _ _ _ _ _ _ _ (cont w) hn)
      hxs (get?_insert_eq rfl) (domUpdate hd x w₁) hsat' hrb
  apply LLetM_sim Ki Ks vsi vss x (p.2 none) a' a n' h₁ h₂ fns₁ fns₂ _ vi w₁ hxi hdef
  exact ha r rf' a' Ki Ks x l n' k h₁ h₂ fns₁ fns₂ INV _ vss w₁ w₂ f hl
    (rec_heap_bij_call_mono _ _ _ _ _ hc hn)
    (fun w => rec_heap_bij_return_mono _ _ _ _ _ _ _ _ (cont w) hn)
    hxs (get?_insert_eq rfl) (domUpdate hd x w₁) hsat' hra

end Pass

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.pass_correct]
theorem pass_correct (r rf : UPred heap_bijUR) (ei' : LExpr) (Ki : List ExprEctx) (ei : RecExpr)
    (Ks : List ExprEctx) (es : RecExpr) (es' : LExpr) (x : Ident) (l : Loc) (n : Ordinal.{s})
    (k : Int) (h h' : HeapState) (fns₁ fns₂ : GMap Ident FnDef) (INV : UPred heap_bijUR)
    (vsi vss : GMap Ident RecVal) (vi vs : RecVal) (r_p : Option VarVal → Option VarVal)
    [hfs : RecExprFill es Ks (subst_map vss (lexpr_to_expr es'))]
    [hfi : RecExprFill ei Ki (subst_map vsi (lexpr_to_expr ei'))]
    (hl : l.2 = 0)
    (hc : rec_heap_bij_call n fns₁ fns₂ INV)
    (cont : ∀ w, rec_heap_bij_return n fns₁ fns₂ Ki Ks
      iprop(r ∗ (l.1 ↦∗hs (<[(0 : Int) := w]>(zero_block k)))) INV)
    (hxs : vss !! x = some (ValLoc l ())) (hxi : vsi !! x = some vi)
    (hd : (FiniteMap.dom_set vss : GSet Ident) ⊆ FiniteMap.dom_set vsi)
    (hsat : satisfiable iprop(heap_bij_inv h h' [] ∗
      (l.1 ↦∗hs (<[(0 : Int) := vs]>(zero_block k))) ∗ val_in_bij vi vs ∗
      ([∗map] _k ↦ vi;vs ∈ (delete vsi x);(delete vss x), val_in_bij vi vs) ∗ INV ∗ r ∗ rf))
    (hr : crun () (pass x es') = CResult () r_p (CSuccess ei')) :
    Rec ei h () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n, true}
      ((SMProg,Rec es h' () fns₂),((PPInside,()),uPred_shrink rf)) := by
  rw [hfi.rec_expr_fill_proof, hfs.rec_expr_fill_proof]
  have all : ∀ e, BodySim.{s} e := by
    intro e
    induction e with
    | LLetE y op e ih => exact bodyLet y op ih
    | LIf op a b ha hb => exact bodyIf op ha hb
    | LEnd op => exact bodyEnd op
  exact all es' r rf ei' Ki Ks x l n k h h' fns₁ fns₂ INV vsi vss vi vs r_p hl hc cont hxs hxi hd hsat hr

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.pass_lookup_singleton]
theorem pass_lookup_singleton (f g : Ident) (fn : LFnDef) (fn' : FnDef)
    (h : (PartialMap.map lfndef_to_fndef (<[f := fn]>∅) : GMap Ident FnDef) !! g = some fn') :
    fn' = lfndef_to_fndef fn ∧ f = g := by
  rw [get?_map] at h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  rcases get?_insert_some_iff.mp hv with ⟨rfl, rfl⟩ | ⟨_, he⟩
  · exact ⟨rfl, rfl⟩
  rw [get?_empty] at he
  contradiction

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.heap_alloc_list_app]
theorem heap_alloc_list_app (vs₁ vs₂ : List Int) (ls : List Loc) (h₁ h₂ : HeapState)
    (ha : heap_alloc_list (vs₁ ++ vs₂) ls h₁ h₂) :
    ∃ h ls₁ ls₂, ls = ls₁ ++ ls₂ ∧ ls₁.length = vs₁.length ∧
      heap_alloc_list vs₁ ls₁ h₁ h ∧ heap_alloc_list vs₂ ls₂ h h₂ := by
  induction vs₁ generalizing ls h₁ with
  | nil => exact ⟨h₁, [], ls, rfl, rfl, ⟨rfl, rfl⟩, ha⟩
  | cons v vs ih =>
    rw [List.cons_append, heap_alloc_list] at ha
    obtain ⟨l, ls', rfl, hf, ha⟩ := ha
    obtain ⟨h, ls₁, ls₂, rfl, hlen, h₁, h₂⟩ := ih _ _ ha
    exact ⟨h, l::ls₁, ls₂, rfl, congrArg Nat.succ hlen, ⟨_, _, rfl, hf, h₁⟩, h₂⟩

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.heap_bij_alloc_elim]
theorem heap_bij_alloc_elim (vs : List Int) (l : Loc) (ls li : List Loc) (i : Nat)
    (h₁ h₂ : HeapState) (n : Int) (h h' : HeapState)
    (hl : ls[i]? = some l) (hv : vs[i]? = some n)
    (ai : heap_alloc_list (vs.eraseIdx i) li h₁ h') (as' : heap_alloc_list vs ls h₂ h) :
    heap_bij_inv h₁ h₂ [] ⊢ |==> (heap_bij_inv h' h [] ∗ (l.1 ↦∗hs zero_block n) ∗
      [∗list] _j ↦ u;v ∈ li;ls.eraseIdx i, loc_in_bij u v) := by
  rw [List.eraseIdx_eq_take_drop_succ] at ai
  obtain ⟨hi, hi'⟩ := List.getElem?_eq_some_iff.mp hv
  have split : vs.take i ++ n :: vs.drop (i+1) = vs := by
    rw [← hi', ← List.singleton_append, ← List.append_assoc, List.take_append_getElem hi,
      List.take_append_drop]
  rw [← split] at as'
  obtain ⟨hi₁, li₁, li₂, rfl, hli, ai₁, ai₂⟩ := heap_alloc_list_app _ _ _ _ _ ai
  obtain ⟨hs₁, ls₁, ls₂, rfl, hls, as₁, as₂⟩ := heap_alloc_list_app _ _ _ _ _ as'
  obtain ⟨u, ls₂, rfl, hf, as₂⟩ := as₂
  have he : li₁.length = ls₁.length := hli.trans hls.symm
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)] at hls
  rw [List.getElem?_append_right (Nat.le_of_eq hls), hls, Nat.sub_self] at hl
  cases hl
  rw [List.eraseIdx_append, ite_eq_right (by omega), hls, Nat.sub_self, List.eraseIdx_cons_zero]
  iintro hb
  imod heap_bij_inv_alloc_list _ _ _ _ _ _ _ ai₁ as₁ $$ hb with ⟨hb, h₁⟩
  imod heap_bij_inv_alloc_s _ _ _ _ _ hf $$ hb with ⟨hb, hc⟩
  imod heap_bij_inv_alloc_list _ _ _ _ _ _ _ ai₂ as₂ $$ hb with ⟨hb,h₂⟩
  imodintro
  iframe hb hc
  iapply (bigSepL2_append (.inl he)).mpr
  iframe

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.heap_bij_free_elim]
theorem heap_bij_free_elim (lis lss : List (Loc × Int)) (hi hs hs' : HeapState)
    (w : RecVal) (l : Loc) (k : Int) (i : Nat) (xsi xss : List Int)
    (hi₀ hi₀' hs₀ hs₀' : HeapState)
    (hf : heap_free_list lss hs hs')
    (ai : heap_alloc_list xsi (lis.map Prod.fst) hi₀ hi₀')
    (as' : heap_alloc_list xss (lss.map Prod.fst) hs₀ hs₀')
    (hl : lss[i]? = some (l,k))
    (he : lis.map Prod.snd = (lss.map Prod.snd).eraseIdx i) :
    ⊢ heap_bij_inv hi hs [] -∗ l.1 ↦∗hs (<[(0 : Int) := w]>(zero_block k)) -∗
      ([∗list] _j ↦ li;ls ∈ lis.map Prod.fst;(lss.map Prod.fst).eraseIdx i, loc_in_bij li ls) ==∗
      ∃ hi', ⌜heap_free_list lis hi hi'⌝ ∗ heap_bij_inv hi' hs' [] := by
  induction lss generalizing i lis hi hs hs' hi₀ hs₀ xsi xss with
  | nil => simp at hl
  | cons p lss ih =>
    rcases p with ⟨ls, z⟩
    obtain ⟨_, hr, hf⟩ := hf
    obtain _|⟨xs, xss⟩ := xss
    · cases as'.1
    obtain ⟨ls', ls'', he', fs, as'⟩ := as'
    cases he'
    cases i with
    | zero =>
      cases hl
      simp only [List.map_cons, List.eraseIdx_cons_zero] at he ⊢
      iintro hb hl hls
      imod heap_bij_inv_free_s _ _ _ _ _ $$ hb hl with ⟨hb,-⟩
      iapply heap_bij_inv_free_list _ _ _ _ _ _ _ _ _ _ _ _ _ hf he rfl rfl ai as' $$ hb hls
    | succ i =>
      obtain _|⟨⟨li, z'⟩,lis⟩ := lis
      · cases he
      simp only [List.map_cons, List.eraseIdx_cons_succ, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      obtain _|⟨xi, xsi⟩ := xsi
      · cases ai.1
      obtain ⟨li', li'', hi', fi, ai⟩ := ai
      cases hi'
      simp only [List.map_cons, List.eraseIdx_cons_succ, bigSepL2_cons.to_eq]
      iintro hb hl ⟨hx, hls⟩
      ihave %hri := heap_bij_inv_range hi hs li ls z' [] fs.2.1 hr (by simp) $$ hb hx
      imod heap_bij_inv_free hi hs li ls [] z' (by simp) fi.2.1 fs.2.1 hr $$ hb hx with hb
      imod ih _ _ _ _ _ _ _ _ _ hf ai as' hl he $$ hb hl hls with ⟨%hi',%hf',hb⟩
      imodintro
      iexists hi'
      iframe
      ipureintro
      exact ⟨fi.2.2, hri, hf'⟩

section Function

private theorem localsRel (x : Ident) (k : Int) (vars : List (Ident × Int))
    (i : Nat) (li ls : List Loc) (ti : List label)
    (hl : vars[i]? = some (x,k)) (hs : vars.length = ls.length) (ht : li.length = ti.length) :
    ([∗list] _j ↦ u;v ∈ li;ls.eraseIdx i, loc_in_bij u v) ⊢
    [∗map] _j ↦ u;v ∈
      (delete (ofList (((vars.map Prod.fst).eraseIdx i).zip (List.zipWith ValLoc li ti)) :
        GMap Ident RecVal) x);
      (delete (ofList ((vars.map Prod.fst).zip
        (List.zipWith ValLoc ls ((vars.map Prod.snd).map (fun _ => ())))) : GMap Ident RecVal) x),
        val_in_bij u v := by
  iintro h
  iinduction vars generalizing %i %ls %li %ti %hs %ht %hl h with
  | nil => simp at hl
  | cons p vars ih =>
    rcases p with ⟨y,z⟩
    obtain _|⟨s,ls⟩ := ls
    · cases hs
    have hlen := Nat.succ.inj hs
    cases i with
    | zero =>
      cases hl
      simp only [List.map_cons, List.eraseIdx_cons_zero, List.zipWith_cons_cons, List.zip_cons_cons,
        ofList_cons, delete_insert]
      ihave %he := bigSepL2_length $$ h
      iapply big_sepM2_delete_2 (fun _ => val_in_bij) _ _ _ (fun _ => inferInstance)
      iapply big_sepM2_list_to_map_2 _ _ val_in_bij inferInstance _
      · simp (disch := simp only [List.length_map, List.length_zipWith]; omega) only [List.map_fst_zip]
      simp (disch := simp only [List.length_map, List.length_zipWith]; omega) only [List.map_snd_zip]
      iapply localsVal _ _ _ _ ht (by simp [hlen]) he $$ h
    | succ i =>
      ihave %he := bigSepL2_length $$ h
      simp only [List.eraseIdx_cons_succ,List.length_cons] at he
      obtain _|⟨u,li⟩ := li
      · cases he
      obtain _|⟨t,ti⟩ := ti
      · cases ht
      simp only [List.map_cons, List.eraseIdx_cons_succ, List.zipWith_cons_cons,
        List.zip_cons_cons, ofList_cons, bigSepL2_cons.to_eq]
      icases h with ⟨hu,h⟩
      by_cases hy : y = x
      · subst y
        rw [delete_insert,delete_insert]
        iapply ih $$ %i %ls %li %ti %hlen %(Nat.succ.inj ht) %hl h
      rw [delete_insert_of_ne hy,delete_insert_of_ne hy]
      iapply bigSepM2_insert_elim (Φ := fun _ => val_in_bij) (i := y) $$ [hu] [h]
      · simp only [val_in_bij]
        iexact hu
      iapply ih $$ %i %ls %li %ti %hlen %(Nat.succ.inj ht) %hl h

private def bindings (f : Ident) (args : List Ident) (statics vars : List (Ident × Int))
    (vs : List RecVal) (ls : List Loc) (ts : List label) : List (Ident × RecVal) :=
  args.zip vs ++ (statics.map Prod.fst).zip
    (List.zipWith ValLoc (static_locs f statics) (static_labels f (statics.map Prod.snd) ())) ++
    (vars.map Prod.fst).zip (List.zipWith ValLoc ls ts)

private theorem bindingKeys (f : Ident) (args : List Ident) (statics vars : List (Ident × Int))
    (vs : List RecVal) (ls : List Loc) (ts : List label)
    (hv : vs.length = args.length) (hs : vars.length = ls.length) (ht : ls.length = ts.length) :
    (bindings f args statics vars vs ls ts).map Prod.fst =
      args ++ (statics.map Prod.fst ++ vars.map Prod.fst) := by
  simp (disch := simp [hv, hs, ht, static_locs, static_provs_length, static_labels_length]) only
    [bindings, List.map_append, List.append_assoc, List.map_fst_zip]

private theorem envRel (f x : Ident) (args : List Ident) (statics vars : List (Ident × Int))
    (i : Nat) (k : Int) (vi vs : List RecVal) (li ls : List Loc) (ti : List label)
    (hl : vars[i]? = some (x,k)) (hn : (args ++ (statics.map Prod.fst ++ vars.map Prod.fst)).Nodup)
    (hvi : vi.length = args.length) (hvs : vs.length = args.length)
    (hs : vars.length = ls.length) (ht : li.length = ti.length) :
    ⊢ ([∗list] _j ↦ u;v ∈ vi;vs, val_in_bij u v) -∗
      ([∗list] l ∈ static_locs f statics, loc_in_bij l l) -∗
      ([∗list] _j ↦ u;v ∈ li;ls.eraseIdx i, loc_in_bij u v) -∗
      [∗map] _j ↦ u;v ∈ (delete (ofList (bindings f args statics (vars.eraseIdx i) vi li ti) : GMap Ident RecVal) x);
        (delete (ofList (bindings f args statics vars vs ls ((vars.map Prod.snd).map (fun _ => ()))) :
        GMap Ident RecVal) x), val_in_bij u v := by
  have hx : x ∉ args := by
    intro h
    exact (List.nodup_append.mp hn).2.2 x h x
      (List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_of_getElem? hl,rfl⟩)) rfl
  have ha (v : List RecVal) (hv : v.length = args.length) :
      (ofList (args.zip v) : GMap Ident RecVal) !! x = none := by
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro w hw
    have h := (list_to_map_lookup_is_Some (M := GMap Ident) (args.zip v) x).mp ⟨w,hw⟩
    obtain ⟨a,ha⟩ := h
    apply hx
    rw [← List.map_fst_zip (Nat.le_of_eq hv.symm)]
    exact List.mem_map.mpr ⟨_,ha,rfl⟩
  have he : (static_locs f statics).length = (static_labels f (statics.map Prod.snd) ()).length := by
    rw [static_locs, List.length_map, static_provs_length, static_labels_length, List.length_map]
  simp only [bindings, list_to_map_app, delete_union, delete_of_get? (ha vi hvi),
    delete_of_get? (ha vs hvs), list_fmap_delete]
  iintro hv hs hl
  iapply big_sepM2_union _ _ _ _ (fun _ => val_in_bij) inferInstance $$ [hv hs] [hl]
  · iapply big_sepM2_union _ _ _ _ (fun _ => val_in_bij) inferInstance $$ [hv] [hs]
    · iapply big_sepM2_list_to_map_2 _ _ val_in_bij inferInstance _
      · rw [List.map_fst_zip (Nat.le_of_eq hvi.symm), List.map_fst_zip (Nat.le_of_eq hvs.symm)]
      rw [List.map_snd_zip (Nat.le_of_eq hvi), List.map_snd_zip (Nat.le_of_eq hvs)]
      iexact hv
    iapply big_sepM2_delete_2 (fun _ => val_in_bij) _ _ _ (fun _ => inferInstance)
    iapply big_sepM2_list_to_map_2 _ _ val_in_bij inferInstance rfl
    rw [List.map_snd_zip (by simp [static_locs,static_provs_length,static_labels_length])]
    iapply staticVal _ _ he $$ hs
  iapply localsRel x k vars i li ls ti hl hs ht $$ hl

private theorem bindingLookup (f x : Ident) (args : List Ident) (statics vars : List (Ident × Int))
    (i : Nat) (k : Int) (vs : List RecVal) (ls : List Loc) (l : Loc)
    (hv : vars[i]? = some (x,k)) (hl : ls[i]? = some l) (hn : (args ++ (statics.map Prod.fst ++ vars.map Prod.fst)).Nodup)
    (hvs : vs.length = args.length) (hs : vars.length = ls.length) :
    (ofList (bindings f args statics vars vs ls ((vars.map Prod.snd).map (fun _ => ()))) :
        GMap Ident RecVal) !! x = some (ValLoc l ()) := by
  rw [list_to_map_lookup_Some_NoDup]
  · rw [← List.mem_iff_getElem?]
    apply List.mem_append_right
    apply List.mem_of_getElem? (i := i)
    rw [List.zip, List.getElem?_zipWith, List.getElem?_map, hv, List.getElem?_zipWith,
      hl, List.getElem?_map, List.getElem?_map, hv]
    rfl
  rw [bindingKeys _ _ _ _ _ _ _ hvs hs (by simp [hs])]
  exact hn

private theorem bindingDom (f x : Ident) (args : List Ident) (statics vars : List (Ident × Int))
    (i : Nat) (k : Int) (vi vs : List RecVal) (li ls : List Loc) (ti : List label)
    (hl : vars[i]? = some (x,k)) (hvi : vi.length = args.length) (hvs : vs.length = args.length)
    (hi : (vars.eraseIdx i).length = li.length) (hs : vars.length = ls.length)
    (ht : li.length = ti.length) :
    (FiniteMap.dom_set (ofList (bindings f args statics vars vs ls ((vars.map Prod.snd).map (fun _ => ()))) :
        GMap Ident RecVal) : GSet Ident) ⊆
      FiniteMap.dom_set (<[x := ValNum 0]>(ofList (bindings f args statics (vars.eraseIdx i) vi li ti) : GMap Ident RecVal)) := by
  have hx : (vars.map Prod.fst)[i]? = some x := by rw [List.getElem?_map,hl]; rfl
  rw [dom_insert_L,dom_list_to_map_L,dom_list_to_map_L,bindingKeys _ _ _ _ _ _ _ hvs hs (by simp [hs]),
    bindingKeys _ _ _ _ _ _ _ hvi hi ht, list_fmap_delete]
  intro y hy
  rw [← LawfulSet.mem_ofList, List.mem_append, List.mem_append,
    (delete_Permutation _ i x hx).mem_iff, List.mem_cons] at hy
  rw [mem_union, mem_singleton, ← LawfulSet.mem_ofList, List.mem_append, List.mem_append]
  exact hy.elim (fun h => .inr (.inl h)) (fun h => h.elim (fun s => .inr (.inr (.inl s)))
    (Or.imp_right fun a => .inr (.inr a)))

private theorem returnAfterFree (n : Ordinal.{s}) (fns₁ fns₂ : GMap Ident FnDef)
    (Ki Ks : List ExprEctx) (r INV : UPred heap_bijUR)
    (sizes : List Int) (i : Nat) (k : Int) (l : Loc) (li ls : List Loc) (hi hi' hs hs' : HeapState)
    (hl : ls[i]? = some l) (hv : sizes[i]? = some k)
    (ai : heap_alloc_list (sizes.eraseIdx i) li hi hi') (as' : heap_alloc_list sizes ls hs hs')
    (hk : rec_heap_bij_return n fns₁ fns₂ Ki Ks r INV) (w : RecVal) :
    rec_heap_bij_return n fns₁ fns₂ (FreeACtx (li.zip (sizes.eraseIdx i)) :: Ki)
      (FreeACtx (ls.zip sizes) :: Ks)
      iprop((r ∗ [∗list] _j ↦ u;v ∈ li;ls.eraseIdx i, loc_in_bij u v) ∗
        l.1 ↦∗hs (<[(0 : Int) := w]>(zero_block k))) INV := by
  have hin := heap_alloc_list_length _ _ _ _ ai
  have hsn := heap_alloc_list_length _ _ _ _ as'
  intro n' u v a b rf' flag hn hsat
  simp only [expr_fill_cons,expr_fill_item]
  tstep_s
  rintro b' ⟨⟩ hf _
  tstep_i
  iSatStartBupd hsat
  iintro ⟨hb,hv,hi,⟨⟨hr,hl⟩,hx⟩,hrf⟩
  ihave hw := heap_bij_free_elim (li.zip (sizes.eraseIdx i)) (ls.zip sizes)
    a b b' w l k i (sizes.eraseIdx i) sizes hi hi' hs hs' hf
    (by rw [List.map_fst_zip (Nat.le_of_eq hin.symm)]; exact ai)
    (by rw [List.map_fst_zip (Nat.le_of_eq hsn.symm)]; exact as')
    (by rw [List.zip, List.getElem?_zipWith,hl,hv])
    (by rw [List.map_snd_zip (Nat.le_of_eq hin),List.map_snd_zip (Nat.le_of_eq hsn)]) $$ hb
  simp only [List.map_fst_zip (Nat.le_of_eq hin.symm),List.map_fst_zip (Nat.le_of_eq hsn.symm)]
  imod hw $$ hx hl with ⟨%a',%hf',hb⟩
  imodintro
  iSatStop hsok
  refine ⟨a',(),hf',by trivial,?_⟩
  apply hk _ _ _ _ _ _ _ hn
  iSatMono hsok
  iframe

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.pass_correct_refines]
theorem pass_correct_refines (f x : Ident) (args : List Ident) (static_vars vars : List (Ident × Int))
    (exprs : LExpr) (i : Nat) (k : Int) (cont : Option VarVal → Option VarVal) (expri : LExpr)
    (hv : vars[i]? = some (x,k)) (hn : (args ++ (static_vars.map Prod.fst ++ vars.map Prod.fst)).Nodup)
    (hr : crun () (pass x exprs) = CResult () cont (CSuccess expri)) :
    trefines (linear_rec_mod.{s} (<[f := ⟨args,static_vars,vars.eraseIdx i,
      LLetE x (LVarVal (VVal (StaticValNum 0))) expri⟩]>∅))
      (rec_heap_bij (fd_init_heap f static_vars) (linear_rec_mod (<[f := ⟨args,static_vars,vars,exprs⟩]>∅))) := by
  let INV := iprop([∗list] l ∈ static_locs f static_vars, loc_in_bij l l)
  let fi : LFnDef := ⟨args,static_vars,vars.eraseIdx i,LLetE x (LVarVal (VVal (StaticValNum 0))) expri⟩
  let fs : LFnDef := ⟨args,static_vars,vars,exprs⟩
  refine rec_heap_bij_proof INV (PartialMap.map lfndef_to_fndef (<[f := fi]>∅))
    (PartialMap.map lfndef_to_fndef (<[f := fs]>∅)) (fd_init_heap f static_vars) ?_ ?_ ?_ ?_
  · rw [map_insert,map_insert,map_empty,dom_insert_L,dom_insert_L]
  · intro g fn hg
    obtain ⟨rfl,rfl⟩ := pass_lookup_singleton f g fi fn hg
    exact ⟨lfndef_to_fndef fs,by rw [get?_map,get?_insert_eq rfl]; rfl,rfl,rfl⟩
  · intro hi hs
    iintro hinit hb
    iapply heap_bij_inv_share_init hi hs f static_vars $$ hb hinit
  intro n Ki Ks g fn₁ fn₂ vi vs hi hs r rf hfi hfs
  obtain ⟨rfl,rfl⟩ := pass_lookup_singleton f g fi fn₁ hfi
  obtain ⟨rfl,_⟩ := pass_lookup_singleton f f fs fn₂ hfs
  rw [map_insert,map_insert,map_empty]
  intro hvi hvs hsat hc hk
  dsimp only [fi,fs,lfndef_to_fndef] at hvi hvs ⊢
  tstep_both
  rintro li ti hi' ⟨⟩ ai hli
  tstep_trace
  let ls := heap_fresh_list (vars.map Prod.snd) ∅ hs
  let ts := (vars.map Prod.snd).map (fun _ => ())
  obtain ⟨hs',as'⟩ := heap_alloc_list_fresh (vars.map Prod.snd) ∅ hs
  refine ⟨ls,ts,hs',(),as',label_state_alloc_list_default _ _,?_⟩
  intro hp
  refine TTraceEnd ?_ .nil
  refine ⟨?_,?_⟩
  · rw [list_fmap_delete]
    exact fun z hz => hp z ((List.eraseIdx_sublist _ _).subset hz)
  have hsn := heap_alloc_list_length _ ls _ _ as'
  have hin := heap_alloc_list_length _ _ _ _ ai
  have hit := label_state_alloc_list_length _ _ _ _ _ hli hin
  have hti := hin.symm.trans hit
  have hts : ls.length = ts.length := hsn.symm.trans (List.length_map _).symm
  rw [List.length_map] at hsn hin hit
  have hsl : (static_locs f static_vars).length = static_vars.length := by
    rw [static_locs,List.length_map,static_provs_length]
  have hst := static_labels_length f (static_vars.map Prod.snd) ()
  rw [List.length_map] at hst
  simp only [subst_static,List.nil_append]
  simp (disch := first | omega | simp only [List.length_map,List.length_zipWith]; omega) only
    [subst_l_subst_map, ← subst_map_subst_map, ← list_to_map_app]
  simp only [lexpr_to_expr,lexpr_op_to_expr,var_val_to_expr,static_val_to_val,subst_map]
  tstep_i
  rw [← subst_subst_map_delete]
  have hi'lt := (List.getElem?_eq_some_iff.mp hv).1
  have hi'ls : i < ls.length := by omega
  let l := ls[i]
  have hl : ls[i]? = some l := List.getElem?_eq_getElem hi'ls
  have hz : (vars.map Prod.snd)[i]? = some k := by rw [List.getElem?_map,hv]; rfl
  let vsi : GMap Ident RecVal := <[x := ValNum 0]>(ofList (bindings f args static_vars (vars.eraseIdx i) vi li ti) : GMap Ident RecVal)
  let vss : GMap Ident RecVal := (ofList (bindings f args static_vars vars vs ls ((vars.map Prod.snd).map (fun _ => ()))) :
        GMap Ident RecVal)
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  refine @pass_correct
    iprop(r ∗ [∗list] _j ↦ u;v ∈ li;ls.eraseIdx i, loc_in_bij u v) rf expri
    _ _ _ _ exprs x l n k hi' hs' _ _ INV vsi vss (ValNum 0) (ValNum 0) cont
    (rec_expr_fill_expr_fill _ Ks _ _ (he := rec_expr_fill_FreeA _ _ _ _ (he := rec_expr_fill_end _)))
    (rec_expr_fill_expr_fill _ Ki _ _ (he := rec_expr_fill_FreeA _ _ _ _ (he := rec_expr_fill_end _)))
    (heap_alloc_list_offset_zero _ ls _ _ i l as' hl) hc ?_
    (bindingLookup f x args static_vars vars i k vs ls l hv hl hn hvs hsn)
    (get?_insert_eq rfl) (bindingDom f x args static_vars vars i k vi vs li ls ti hv hvi hvs hin hsn hti)
    ?_ hr
  · clear hsat
    rw [list_fmap_delete] at ai ⊢
    exact returnAfterFree n _ _ Ki Ks r INV _ i k l li ls hi hi' hs hs' hl hz ai as' hk
  rw [zero_block_insert_zero k 0 ⟨by decide,hp k (List.mem_of_getElem? hz)⟩]
  iSatMonoBupd hsat
  iintro ⟨hb,hv,#hs,hr,hrf⟩
  rw [list_fmap_delete] at ai
  imod heap_bij_alloc_elim _ l ls li i hi hs k hs' hi' hl hz ai as' $$ hb with ⟨hb,hx,#hl⟩
  imodintro
  iframe hb hx hl hs hr hrf
  isplit
  · simp only [val_in_bij]
    ipureintro
    trivial
  unfold vsi vss
  rw [delete_insert]
  iapply envRel f x args static_vars vars i k vi vs li ls ti hv hn hvi hvs hsn hti $$ hv hs hl

private theorem singletonHeap (f : Ident) (fn : LFnDef) :
    fds_init_heap (PartialMap.map fd_static_vars (PartialMap.map lfndef_to_fndef
      (<[f := fn]>∅ : GMap Ident LFnDef))) = fd_init_heap f fn.lfd_static_vars := by
  rw [map_insert, map_insert, map_empty, map_empty, fds_init_heap_insert _ _ _ (get?_empty _),
    fds_init_heap_empty, map_union_empty]
  rfl

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.pass_single_var_correct]
theorem pass_single_var_correct (f x : Ident) (args : List Ident) (static_vars : List (Ident × Int))
    (exprs : LExpr) (varss : List (Ident × Int)) (expri : LExpr) (varsi : List (Ident × Int))
    (hn : (args ++ (static_vars.map Prod.fst ++ varss.map Prod.fst)).Nodup)
    (hr : pass_single_var x exprs varss = (expri,varsi)) :
    trefines (linear_rec_mod.{s} (<[f := ⟨args,static_vars,varsi,expri⟩]>∅))
      (let fns : GMap Ident LFnDef := <[f := ⟨args,static_vars,varss,exprs⟩]>∅
       rec_heap_bij (fds_init_heap (PartialMap.map fd_static_vars
         (PartialMap.map lfndef_to_fndef fns))) (linear_rec_mod fns)) := by
  unfold pass_single_var at hr
  dsimp only at hr
  rcases hf : list_find (fun y => y.1 = x) varss with _ | ⟨i,y,k⟩ <;> rw [hf] at hr
  · cases hr; exact rec_heap_bij_refl _
  rcases hc : crun () (pass x exprs) with ⟨⟨⟩,cont,e|e⟩ <;> rw [hc] at hr <;> cases hr
  · obtain ⟨hl,he,_⟩ := (list_find_Some _ _ _ _).mp hf
    change y = x at he
    subst y
    dsimp only
    rw [singletonHeap]
    exact pass_correct_refines _ _ _ _ _ _ i k cont _ hl hn hc
  exact rec_heap_bij_refl _

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.pass_single_vars]
theorem pass_single_vars (x : Ident) (es ei : LExpr) (varss varsi : List (Ident × Int))
    (hr : pass_single_var x es varss = (ei,varsi)) : varsi ⊆ varss := by
  unfold pass_single_var at hr
  dsimp only at hr
  rcases hf : list_find (fun y => y.1 = x) varss with _ | ⟨i,y,k⟩ <;> rw [hf] at hr
  · cases hr; exact fun _ h => h
  rcases hc : (crun () (pass x es)).c_result with e | e <;> rw [hc] at hr <;> cases hr
  · exact (submseteq_delete varss i).subset
  exact fun _ h => h

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.pass_single_nodup]
theorem pass_single_nodup (x : Ident) (es ei : LExpr) (varss varsi : List (Ident × Int))
    (hn : (varss.map Prod.fst).Nodup)
    (hr : pass_single_var x es varss = (ei,varsi)) : (varsi.map Prod.fst).Nodup := by
  unfold pass_single_var at hr
  dsimp only at hr
  rcases hf : list_find (fun y => y.1 = x) varss with _ | ⟨i,y,k⟩ <;> rw [hf] at hr
  · cases hr; exact hn
  rcases hc : (crun () (pass x es)).c_result with e | e <;> rw [hc] at hr <;> cases hr
  · rw [list_fmap_delete]
    exact NoDup_delete i _ hn
  exact hn

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.foldr_pass_single_vars]
theorem foldr_pass_single_vars (exprs : LExpr) (varss : List (Ident × Int)) (expri : LExpr)
    (varsi L : List (Ident × Int))
    (hr : L.foldr (fun xn rv => pass_single_var xn.1 rv.1 rv.2) (exprs,varss) = (expri,varsi)) :
    varsi ⊆ varss := by
  revert hr
  induction L generalizing expri varsi with
  | nil => intro h; cases h; exact fun _ h => h
  | cons p L ih =>
    rcases p with ⟨x,z⟩
    rw [List.foldr_cons]
    rcases he : L.foldr (fun xn rv => pass_single_var xn.1 rv.1 rv.2) (exprs,varss) with ⟨e,vars⟩
    rw [he]
    intro h
    exact (pass_single_vars x e expri vars varsi h).trans (ih e vars he)

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.foldr_pass_single_nodup]
theorem foldr_pass_single_nodup (exprs : LExpr) (varss : List (Ident × Int)) (expri : LExpr)
    (varsi L : List (Ident × Int))
    (hn : (varss.map Prod.fst).Nodup)
    (hr : L.foldr (fun xn rv => pass_single_var xn.1 rv.1 rv.2) (exprs,varss) = (expri,varsi)) :
    (varsi.map Prod.fst).Nodup := by
  revert hr
  induction L generalizing expri varsi with
  | nil => intro h; cases h; exact hn
  | cons p L ih =>
    rcases p with ⟨x,z⟩
    rw [List.foldr_cons]
    rcases he : L.foldr (fun xn rv => pass_single_var xn.1 rv.1 rv.2) (exprs,varss) with ⟨e,vars⟩
    rw [he]
    exact pass_single_nodup x e expri vars varsi (ih e vars he)

private theorem nodupSubset (args : List Ident) (static_vars varss vars : List (Ident × Int))
    (hn : (args ++ (static_vars.map Prod.fst ++ varss.map Prod.fst)).Nodup) (h : vars ⊆ varss) (hv : (vars.map Prod.fst).Nodup) :
    (args ++ (static_vars.map Prod.fst ++ vars.map Prod.fst)).Nodup := by
  rw [← List.append_assoc, List.nodup_append] at hn ⊢
  refine ⟨hn.1,hv,?_⟩
  intro x hx y hy
  exact hn.2.2 x hx y (List.map_subset _ h hy)

private theorem foldCorrect (f : Ident) (args : List Ident) (static_vars : List (Ident × Int))
    (exprs : LExpr) (varss : List (Ident × Int)) (expri : LExpr)
    (varsi L : List (Ident × Int))
    (hr : L.foldr (fun xn rv => pass_single_var xn.1 rv.1 rv.2) (exprs,varss) = (expri,varsi))
    (hn : (args ++ (static_vars.map Prod.fst ++ varss.map Prod.fst)).Nodup) :
    trefines (linear_rec_mod.{s} (<[f := ⟨args,static_vars,varsi,expri⟩]>∅))
      (rec_heap_bij_N L.length (fd_init_heap f static_vars)
        (linear_rec_mod (<[f := ⟨args,static_vars,varss,exprs⟩]>∅))) := by
  revert hr
  induction L generalizing expri varsi with
  | nil => intro h; cases h; exact trefines.refl _
  | cons p L ih =>
    rcases p with ⟨x,z⟩
    rw [List.foldr_cons]
    rcases he : L.foldr (fun xn rv => pass_single_var xn.1 rv.1 rv.2) (exprs,varss) with ⟨e,vars⟩
    rw [he]
    intro h
    have sub := foldr_pass_single_vars exprs varss e vars L he
    have nd := foldr_pass_single_nodup exprs varss e vars L
      (List.nodup_append.mp (List.nodup_append.mp hn).2.1).2.1 he
    have single := pass_single_var_correct.{s} f x args static_vars e vars expri varsi
      (nodupSubset args static_vars varss vars hn sub nd) h
    dsimp only at single
    rw [singletonHeap] at single
    exact single.trans (rec_heap_bij_trefines _ _ _ (ih e vars he))

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.pass_body_correct]
theorem pass_body_correct (f : Ident) (args : List Ident) (static_vars varss : List (Ident × Int))
    (exprs expri : LExpr) (varsi : List (Ident × Int))
    (hr : pass_body exprs varss = (expri,varsi))
    (hn : (args ++ (static_vars.map Prod.fst ++ varss.map Prod.fst)).Nodup) :
    trefines (linear_rec_mod.{s} (<[f := ⟨args,static_vars,varsi,expri⟩]>∅))
      (rec_heap_bij_N varss.length (fd_init_heap f static_vars)
        (linear_rec_mod (<[f := ⟨args,static_vars,varss,exprs⟩]>∅))) :=
  foldCorrect f args static_vars exprs varss expri varsi varss hr hn

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.pass_fn_vars]
theorem pass_fn_vars (f : LFnDef) : (pass_fn f).lfd_vars ⊆ f.lfd_vars :=
  foldr_pass_single_vars f.lfd_body f.lfd_vars (pass_fn f).lfd_body (pass_fn f).lfd_vars
    f.lfd_vars rfl

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.pass_fn_static_vars]
theorem pass_fn_static_vars (f : LFnDef) : (pass_fn f).lfd_static_vars = f.lfd_static_vars := rfl

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.NoDup_pass_fn]
theorem NoDup_pass_fn (f : LFnDef) (hn : (f.lfd_args ++ (f.lfd_static_vars.map Prod.fst ++ f.lfd_vars.map Prod.fst)).Nodup) :
    ((pass_fn f).lfd_args ++ ((pass_fn f).lfd_static_vars.map Prod.fst ++ (pass_fn f).lfd_vars.map Prod.fst)).Nodup := by
  rw [pass_fn_args,pass_fn_static_vars]
  apply nodupSubset _ _ _ _ hn (pass_fn_vars f)
  exact foldr_pass_single_nodup f.lfd_body f.lfd_vars (pass_fn f).lfd_body (pass_fn f).lfd_vars
    f.lfd_vars (List.nodup_append.mp (List.nodup_append.mp hn).2.1).2.1 rfl

@[rocq_alias dimsum.examples.compiler.mem2reg.cr2a_mem2reg.pass_fn_correct]
theorem pass_fn_correct (f : Ident) (fn : LFnDef) (hn : (fn.lfd_args ++ (fn.lfd_static_vars.map Prod.fst ++ fn.lfd_vars.map Prod.fst)).Nodup) :
    trefines (linear_rec_mod.{s} (<[f := pass_fn fn]>∅))
      (rec_heap_bij_N fn.lfd_vars.length (fd_init_heap f fn.lfd_static_vars)
        (linear_rec_mod (<[f := fn]>∅))) :=
  pass_body_correct f fn.lfd_args fn.lfd_static_vars fn.lfd_vars fn.lfd_body
    (pass_fn fn).lfd_body (pass_fn fn).lfd_vars rfl hn

end Function

end verification

end cr2a_mem2reg

end DimSum.Examples
