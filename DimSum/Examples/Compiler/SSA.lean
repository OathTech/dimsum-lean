/-
DimSum, dimsum_examples/compiler/ssa.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
public import DimSum.Examples.Rec
public import DimSum.Stdpp.Pretty
import DimSum.Stdpp.AssocList

/-! Single-assignment renaming of expressions and functions. -/

@[expose] public section

namespace DimSum.Examples

open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap

universe s

@[rocq_alias dimsum.examples.compiler.ssa.ssa_var]
def ssa_var (v : Ident) (n : Nat) : Ident := v ++ [36] ++ pretty_N n

@[rocq_alias dimsum.examples.compiler.ssa.ssa_var_inj]
instance ssa_var_inj : Inj2 Eq Eq Eq ssa_var where
  inj2 x n y m h := by
    have hd : ∀ k, (36 : UInt8) ∉ pretty_N k :=
      fun k hk => (by decide : (36 : UInt8) ∉ digits) (pretty_N_digits k hk)
    rw [string_list_eq,ssa_var,ssa_var,string_to_list_app,string_to_list_app,
      string_to_list_app,string_to_list_app,List.append_assoc,List.append_assoc] at h
    obtain ⟨hv, hn⟩ := app_inj_middle x (pretty_N n) y (pretty_N m) 36 (hd n) (hd m) h
    exact ⟨string_to_list_inj.inj x y hv, pretty_N_inj.inj n m (string_to_list_inj.inj _ _ hn)⟩

namespace cr2a_ssa

@[rocq_alias dimsum.examples.compiler.ssa.cr2a_ssa.state_bind]
def state_bind {S A : Type _} : List (S → S × A) → S → S × List A
  | [], s => (s, [])
  | f :: fs, s =>
    let r₁ := f s
    let r₂ := state_bind fs r₁.1
    (r₂.1, r₁.2 :: r₂.2)

@[rocq_alias dimsum.examples.compiler.ssa.cr2a_ssa.pass]
def pass (ren : GMap Ident Ident) (e : StaticExpr) (s : Nat) : Nat × StaticExpr :=
  match e with
  | SVar v => (s, SVar ((ren !! v).getD v))
  | SVal v => (s, SVal v)
  | SBinOp e₁ o e₂ =>
    let p₁ := pass ren e₁ s
    let p₂ := pass ren e₂ p₁.1
    (p₂.1, SBinOp p₁.2 o p₂.2)
  | SLoad e₁ =>
    let p₁ := pass ren e₁ s
    (p₁.1, SLoad p₁.2)
  | SStore e₁ e₂ =>
    let p₁ := pass ren e₁ s
    let p₂ := pass ren e₂ p₁.1
    (p₂.1, SStore p₁.2 p₂.2)
  | SCall e args =>
    let p₁ := pass ren e s
    let p₂ := state_bind (mapArgs ren args) p₁.1
    (p₂.1, SCall p₁.2 p₂.2)
  | SLetE v e₁ e₂ =>
    let p₁ := pass ren e₁ (s + 1)
    let p₂ := pass (<[v := ssa_var v s]>ren) e₂ p₁.1
    (p₂.1, SLetE (ssa_var v s) p₁.2 p₂.2)
  | SIf e₁ e₂ e₃ =>
    let p₁ := pass ren e₁ s
    let p₂ := pass ren e₂ p₁.1
    let p₃ := pass ren e₃ p₂.1
    (p₃.1, SIf p₁.2 p₂.2 p₃.2)
where
  mapArgs : GMap Ident Ident → List StaticExpr → List (Nat → Nat × StaticExpr)
    | _, [] => []
    | r, a :: rest => pass r a :: mapArgs r rest

@[simp] theorem pass_mapArgs (ren : GMap Ident Ident) (args : List StaticExpr) :
    pass.mapArgs ren args = args.map (pass ren) := by
  induction args with
  | nil => rfl
  | cons a rest ih => rw [pass.mapArgs, List.map_cons, ih]

section ssa
variable [params : RecLabelParams]

@[rocq_alias dimsum.examples.compiler.ssa.cr2a_ssa.test_fn_1]
def test_fn_1 : FnDef :=
  let x := Ident.ofString "x"
  let y := Ident.ofString "y"
  ⟨[x], [(y, 1)], [(y, 1)],
    LetE x (LetE x (Var y) (Var x)) (LetE y (Var x) (LetE x (Var x) (Var x))), rfl⟩

@[rocq_alias dimsum.examples.compiler.ssa.cr2a_ssa.pass_state]
theorem pass_state (ren : GMap Ident Ident) (s : Nat) (e : StaticExpr) :
    (pass ren e s).1 = s + (assigned_vars (static_expr_to_expr e)).length := by
  induction e using static_expr_ind generalizing ren s with
  | call e args ih ihs =>
    simp only [pass, static_expr_to_expr, assigned_vars, assigned_vars_mapArgs,
      static_expr_to_expr_mapArgs, pass_mapArgs, ih, List.length_append, ← Nat.add_assoc]
    generalize s + _ = k
    induction args generalizing k with
    | nil => simp [state_bind]
    | cons x l il =>
      simp only [List.map_cons, state_bind, List.flatten_cons, List.length_append]
      rw [il (fun a ha => ihs a (.tail _ ha)) _, ihs x (.head _), Nat.add_assoc]
  | _ => simp_all only [pass, static_expr_to_expr, assigned_vars, List.length_append,
      List.length_cons, List.length_nil] <;> omega

@[rocq_alias dimsum.examples.compiler.ssa.cr2a_ssa.pass_vars]
theorem pass_vars (ren : GMap Ident Ident) (s : Nat) (e : StaticExpr) :
    assigned_vars (static_expr_to_expr (pass ren e s).2) =
    (assigned_vars (static_expr_to_expr e)).mapIdx (fun n v => ssa_var v (s + n)) := by
  induction e using static_expr_ind generalizing ren s with
  | call e args ih ihs =>
    simp only [pass, static_expr_to_expr, assigned_vars, assigned_vars_mapArgs,
      static_expr_to_expr_mapArgs, pass_mapArgs, ih, pass_state, List.mapIdx_append]
    congr 1
    have shift (a i b : Nat) : a + (i + b) = a + b + i := by omega
    simp only [shift]
    generalize s + (assigned_vars (static_expr_to_expr e)).length = k
    induction args generalizing k with
    | nil => rfl
    | cons x xs il =>
      simp only [List.map_cons, state_bind, List.flatten_cons, List.mapIdx_append]
      rw [ihs _ (.head _), il (fun a ha => ihs a (.tail _ ha)), pass_state]
      simp only [shift]
  | _ =>
    simp_all only [pass, static_expr_to_expr, assigned_vars, pass_state, List.mapIdx_append,
      List.mapIdx_cons, List.mapIdx_nil, List.length_nil, List.length_cons,
      Nat.add_left_comm, Nat.add_comm, Nat.add_assoc, Nat.add_zero, Nat.zero_add]

section correctness
variable {n : Ordinal.{s}} {fns₁ fns₂ : GMap Ident FnDef}

private def Renames (ren : GMap Ident Ident) (vsi vss : GMap Ident RecVal) : Prop :=
  ∀ i v, vss !! i = some v → ∃ i', ren !! i = some i' ∧ vsi !! i' = some v

private def Fresh (vsi : GMap Ident RecVal) (s : Nat) : Prop :=
  ∀ x s', s ≤ s' → vsi !! ssa_var x s' = none

private theorem Fresh.after {vsi : GMap Ident RecVal} {s : Nat} (hv : Fresh vsi s)
    (ren : GMap Ident Ident) (e : StaticExpr) : Fresh vsi (pass ren e s).1 := by
  rw [pass_state]
  exact fun x t ht => hv x t (by omega)

private def PassSim (n : Ordinal.{s}) (fns₁ fns₂ : GMap Ident FnDef) (e : StaticExpr) : Prop :=
  ∀ (es ei : RecExpr) ren s vsi vss h ς Ks Ki
      [RecExprFill es Ks (subst_map vss (static_expr_to_expr e))]
      [RecExprFill ei Ki (subst_map vsi (static_expr_to_expr (pass ren e s).2))],
    Renames ren vsi vss → Fresh vsi s →
    (∀ h' ς' v',
      Rec (expr_fill Ki (Val v')) h' ς' fns₁ ⪯{rec_trans, rec_trans, n, false}
      Rec (expr_fill Ks (Val v')) h' ς' fns₂) →
    Rec ei h ς fns₁ ⪯{rec_trans, rec_trans, n, false} Rec es h ς fns₂

private theorem passVar (x : Ident) : PassSim n fns₁ fns₂ (SVar x) := by
  rintro es ei ren s vsi vss h ς Ks Ki ⟨rfl⟩ ⟨rfl⟩ hvs _ cont
  simp only [pass, static_expr_to_expr, subst_map]
  cases hx : vss !! x with
  | none => tstep_s
  | some v =>
    obtain ⟨y, hy, hv⟩ := hvs _ _ hx
    rw [hy, Option.getD_some, hv]
    exact cont _ _ _

private theorem passBin {a b : StaticExpr} (op : RecBinOp)
    (ha : PassSim n fns₁ fns₂ a) (hb : PassSim n fns₁ fns₂ b) :
    PassSim n fns₁ fns₂ (SBinOp a op b) := by
  rintro es ei ren s vsi vss h ς Ks Ki ⟨rfl⟩ ⟨rfl⟩ hvs fresh cont
  simp only [pass, static_expr_to_expr, subst_map]
  refine ha _ _ ren s vsi vss h ς _ _ hvs fresh ?_
  intro h ς v₁
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  refine hb _ _ ren _ vsi vss h ς _ _ hvs (fresh.after ren a) ?_
  intro h ς v₂
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  tstep_s
  intro v hv
  tstep_i
  exact ⟨v, hv, tsim_mono_b_false _ _ _ _ _ (cont _ _ _)⟩

private theorem passLoad {a : StaticExpr} (ha : PassSim n fns₁ fns₂ a) :
    PassSim n fns₁ fns₂ (SLoad a) := by
  rintro es ei ren s vsi vss h ς Ks Ki ⟨rfl⟩ ⟨rfl⟩ hvs fresh cont
  simp only [pass, static_expr_to_expr, subst_map]
  refine ha _ _ ren s vsi vss h ς _ _ hvs fresh ?_
  intro h ς v
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  tstep_s
  rintro l ι w rfl hw
  tstep_i
  exact ⟨w, hw, tsim_mono_b_false _ _ _ _ _ (cont _ _ _)⟩

private theorem passStore {a b : StaticExpr} (ha : PassSim n fns₁ fns₂ a)
    (hb : PassSim n fns₁ fns₂ b) : PassSim n fns₁ fns₂ (SStore a b) := by
  rintro es ei ren s vsi vss h ς Ks Ki ⟨rfl⟩ ⟨rfl⟩ hvs fresh cont
  simp only [pass, static_expr_to_expr, subst_map]
  refine ha _ _ ren s vsi vss h ς _ _ hvs fresh ?_
  intro h ς v₁
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  refine hb _ _ ren _ vsi vss h ς _ _ hvs (fresh.after ren a) ?_
  intro h ς v₂
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  tstep_s
  rintro l ι rfl hl
  tstep_i
  exact ⟨hl, tsim_mono_b_false _ _ _ _ _ (cont _ _ _)⟩

private theorem passIf {a b c : StaticExpr} (ha : PassSim n fns₁ fns₂ a)
    (hb : PassSim n fns₁ fns₂ b) (hc : PassSim n fns₁ fns₂ c) :
    PassSim n fns₁ fns₂ (SIf a b c) := by
  rintro es ei ren s vsi vss h ς Ks Ki ⟨rfl⟩ ⟨rfl⟩ hvs fresh cont
  simp only [pass, static_expr_to_expr, subst_map]
  refine ha _ _ ren s vsi vss h ς _ _ hvs fresh ?_
  intro h ς v
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  tstep_s
  rintro d rfl
  tstep_i
  apply tsim_mono_b_false
  cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact hc _ _ ren _ vsi vss h ς Ks Ki hvs ((fresh.after ren a).after ren b) cont
  · exact hb _ _ ren _ vsi vss h ς Ks Ki hvs (fresh.after ren a) cont

private theorem passLet (x : Ident) {a b : StaticExpr} (ha : PassSim n fns₁ fns₂ a)
    (hb : PassSim n fns₁ fns₂ b) : PassSim n fns₁ fns₂ (SLetE x a b) := by
  rintro es ei ren s vsi vss h ς Ks Ki ⟨rfl⟩ ⟨rfl⟩ hvs fresh cont
  simp only [pass, static_expr_to_expr, subst_map]
  have hnext : Fresh vsi (s+1) := fun y t ht => fresh y t (by omega)
  refine ha _ _ ren (s+1) vsi vss h ς _ _ hvs hnext ?_
  intro h ς v
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  tstep_i
  tstep_s
  rw [← subst_subst_map_delete, ← subst_subst_map_delete]
  apply tsim_mono_b_false
  refine hb _ _ (<[x := ssa_var x s]>ren) (pass ren a (s+1)).1
    (<[ssa_var x s := v]>vsi) (<[x := v]>vss) h ς Ks Ki ?_ ?_ cont
  · intro i w hw
    rcases get?_insert_some_iff.mp hw with ⟨rfl, rfl⟩ | ⟨hne, hi⟩
    · exact ⟨_, get?_insert_eq rfl, get?_insert_eq rfl⟩
    obtain ⟨j, hj, hv⟩ := hvs _ _ hi
    have hne' : j ≠ ssa_var x s := by
      rintro rfl
      rw [fresh _ _ (Nat.le_refl _)] at hv
      contradiction
    exact ⟨j, (get?_insert_ne hne).trans hj, (get?_insert_ne hne'.symm).trans hv⟩
  intro y t ht
  rw [pass_state] at ht
  apply get?_insert_none_iff.mpr
  refine ⟨fresh _ _ (by omega), fun he => ?_⟩
  have := (ssa_var_inj.inj2 _ _ _ _ he).2
  omega

private theorem passCall {e : StaticExpr} {args : List StaticExpr} (hcall : rec_proof_call n fns₁ fns₂)
    (he : PassSim n fns₁ fns₂ e) (hs : ∀ a ∈ args, PassSim n fns₁ fns₂ a) :
    PassSim n fns₁ fns₂ (SCall e args) := by
  rintro es ei ren s vsi vss h ς Ks Ki ⟨rfl⟩ ⟨rfl⟩ hvs fresh cont
  simp only [pass, static_expr_to_expr, subst_map, pass_mapArgs, static_expr_to_expr_mapArgs,
    subst_map_mapArgs]
  refine he _ _ ren s vsi vss h ς _ _ hvs fresh ?_
  intro h' ς' v
  suffices ∀ t (vs : List RecVal) h ς, Fresh vsi t →
      Rec (expr_fill Ki (Call (Val v) (vs.map Val ++
        (((state_bind (args.map (pass ren)) t).2.map static_expr_to_expr).map (subst_map vsi)))))
        h ς fns₁ ⪯{rec_trans, rec_trans, n, false}
      Rec (expr_fill Ks (Call (Val v) (vs.map Val ++
        ((args.map static_expr_to_expr).map (subst_map vss))))) h ς fns₂ from
    this _ [] h' ς' (fresh.after ren e)
  induction args with
  | nil =>
    intro t vs h ς _
    simp only [List.map_nil, state_bind, List.append_nil]
    tstep_s
    rintro f rfl
    have hall : List.Forall₂ (fun a w => a = Val w) (vs.map Val) vs := by
      induction vs with
      | nil => exact .nil
      | cons _ _ ih => exact .cons rfl ih
    exact hcall n f _ _ Ki Ks (vs.map Val) (vs.map Val) vs vs h h ς ς _
      inferInstance inferInstance (o_le.refl _) hall hall rfl rfl rfl (fun w h ς => cont h ς w)
  | cons a args ih =>
    intro t vs h ς ht
    simp only [List.map_cons, state_bind]
    refine @hs a (.head _) _ _ ren t vsi vss h ς (CallCtx v vs _ :: Ks)
      (CallCtx v vs _ :: Ki) ⟨rfl⟩ ⟨rfl⟩ hvs ht ?_
    intro h ς w
    simpa only [expr_fill_cons, expr_fill_item, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append] using
      ih (fun b hb => hs b (.tail _ hb)) _ (vs ++ [w]) h ς (ht.after ren a)

end correctness

@[rocq_alias dimsum.examples.compiler.ssa.cr2a_ssa.pass_correct]
theorem pass_correct (Ki Ks : List ExprEctx) (ei es : RecExpr) (es' : StaticExpr) (n : Ordinal.{s})
    (h : HeapState) (ς : label_state) (fns₁ fns₂ : GMap Ident FnDef) (s : Nat)
    (vsi vss : GMap Ident RecVal) (ren : GMap Ident Ident)
    [hes : RecExprFill es Ks (subst_map vss (static_expr_to_expr es'))]
    [hei : RecExprFill ei Ki (subst_map vsi (static_expr_to_expr (pass ren es' s).2))]
    (hcall : rec_proof_call n fns₁ fns₂)
    (hvs : ∀ i v, vss !! i = some v → ∃ i', ren !! i = some i' ∧ vsi !! i' = some v)
    (hvars : ∀ x s', s ≤ s' → vsi !! ssa_var x s' = none)
    (cont : ∀ h' ς' v',
      Rec (expr_fill Ki (Val v')) h' ς' fns₁ ⪯{rec_trans, rec_trans, n, false}
      Rec (expr_fill Ks (Val v')) h' ς' fns₂) :
    Rec ei h ς fns₁ ⪯{rec_trans, rec_trans, n, false} Rec es h ς fns₂ := by
  suffices ∀ e, PassSim n fns₁ fns₂ e from
    @this es' es ei ren s vsi vss h ς Ks Ki hes hei hvs hvars cont
  exact static_expr_ind _ passVar (by
    rintro _ _ _ _ _ _ _ _ _ _ _ ⟨rfl⟩ ⟨rfl⟩ _ _ hk
    exact hk _ _ _)
    (fun _ op _ => passBin op) (fun _ => passLoad) (fun _ _ => passStore)
    (fun _ _ _ => passIf) (fun x _ _ => passLet x) (fun _ _ => passCall hcall)

@[rocq_alias dimsum.examples.compiler.ssa.cr2a_ssa.pass_fn]
def pass_fn (f : StaticFnDef) : StaticFnDef :=
  let args := f.sfd_args.mapIdx (fun n v => ssa_var v n)
  let statics := f.sfd_static_vars.mapIdx (fun n v => (ssa_var v.1 (args.length + n), v.2))
  let vars := f.sfd_vars.mapIdx (fun n v => (ssa_var v.1 (args.length + statics.length + n), v.2))
  ⟨args, statics, vars, (pass
    (ofList (f.sfd_args.zip args) ∪ₘ
     ofList ((f.sfd_static_vars.map Prod.fst).zip (statics.map Prod.fst)) ∪ₘ
     ofList ((f.sfd_vars.map Prod.fst).zip (vars.map Prod.fst)))
    f.sfd_body (f.sfd_args.length + f.sfd_static_vars.length + f.sfd_vars.length)).2⟩

omit params in
private theorem sizes (xs : List (Ident × Int)) (g : Nat → Ident × Int → Ident) :
    (xs.mapIdx (fun n v => (g n v, v.2))).map Prod.snd = xs.map Prod.snd := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih => rw [List.mapIdx_cons, List.map_cons, ih (fun n => g (n+1)), List.map_cons]

omit params in
@[rocq_alias dimsum.examples.compiler.ssa.cr2a_ssa.pass_fn_statics_eq_snd]
theorem pass_fn_statics_eq_snd (f : StaticFnDef) :
    (pass_fn f).sfd_static_vars.map Prod.snd = f.sfd_static_vars.map Prod.snd :=
  sizes _ (fun n v => ssa_var v.1 ((f.sfd_args.mapIdx (fun i x => ssa_var x i)).length + n))

omit params in
private theorem renameFst (xs : List (Ident × Int)) (k : Nat) :
    (xs.mapIdx (fun n v => (ssa_var v.1 (n+k), v.2))).map Prod.fst =
      (xs.map Prod.fst).mapIdx (fun n v => ssa_var v (n+k)) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
  rfl

private def names (f : StaticFnDef) :=
  f.sfd_args ++ (f.sfd_static_vars.map Prod.fst ++ f.sfd_vars.map Prod.fst)

omit params in
private theorem passNames (f : StaticFnDef) :
    names (pass_fn f) = (names f).mapIdx (fun n v => ssa_var v n) := by
  simp only [names, pass_fn, List.mapIdx_append, renameFst, List.length_mapIdx, List.length_map,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

omit params in
@[rocq_alias dimsum.examples.compiler.ssa.cr2a_ssa.pass_fn_args_NoDup]
theorem pass_fn_args_NoDup (fn : StaticFnDef) :
    ((pass_fn fn).sfd_args ++ ((pass_fn fn).sfd_static_vars.map Prod.fst ++
      (pass_fn fn).sfd_vars.map Prod.fst)).Nodup := by
  change (names (pass_fn fn)).Nodup
  rw [passNames]
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj he
  rw [List.getElem_mapIdx, List.getElem_mapIdx] at he
  exact (ssa_var_inj.inj2 _ _ _ _ he).2

@[rocq_alias dimsum.examples.compiler.ssa.cr2a_ssa.pass_fn_vars]
theorem pass_fn_vars (f : StaticFnDef) :
    (pass_fn f).sfd_args ++ ((pass_fn f).sfd_static_vars.map Prod.fst ++
      ((pass_fn f).sfd_vars.map Prod.fst ++
        assigned_vars (static_expr_to_expr (pass_fn f).sfd_body))) =
    (f.sfd_args ++ (f.sfd_static_vars.map Prod.fst ++
      (f.sfd_vars.map Prod.fst ++ assigned_vars (static_expr_to_expr f.sfd_body)))).mapIdx
        (fun n v => ssa_var v n) := by
  simp only [pass_fn, pass_vars, List.mapIdx_append, renameFst, List.length_mapIdx, List.length_map,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

private theorem initialRenames (fn : StaticFnDef) (vs : List RecVal)
    (hlen : (names fn).length = vs.length) :
    Renames (ofList ((names fn).zip (names (pass_fn fn))))
      (ofList ((names (pass_fn fn)).zip vs)) (ofList ((names fn).zip vs)) := by
  have hd : (names (pass_fn fn)).Nodup := pass_fn_args_NoDup fn
  have he : (names fn).length = (names (pass_fn fn)).length := by
    rw [passNames, List.length_mapIdx]
  intro i v hi
  obtain ⟨j, hj, hfirst⟩ := (list_to_map_lookup_Some _ _ _).mp hi
  rw [List.map_fst_zip (Nat.le_of_eq hlen)] at hfirst
  obtain ⟨hlt, hx⟩ := List.getElem?_eq_some_iff.mp hj
  rw [List.getElem_zip] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
  rw [List.length_zip] at hlt
  have hlt' : j < (names (pass_fn fn)).length := by omega
  refine ⟨(names (pass_fn fn))[j], ?_, ?_⟩
  · rw [list_to_map_lookup_Some, List.map_fst_zip (Nat.le_of_eq he)]
    refine ⟨j, List.getElem?_eq_some_iff.mpr ⟨by rw [List.length_zip]; omega, ?_⟩, hfirst⟩
    rw [List.getElem_zip]
  rw [list_to_map_lookup_Some_NoDup]
  · refine ⟨j, List.getElem?_eq_some_iff.mpr ⟨by rw [List.length_zip]; omega, ?_⟩⟩
    rw [List.getElem_zip]
  rw [List.map_fst_zip (by omega)]
  exact hd

private theorem initialFresh (fn : StaticFnDef) (vs : List RecVal) :
    Fresh (ofList ((names (pass_fn fn)).zip vs)) (names fn).length := by
  intro x t ht
  cases he : (ofList ((names (pass_fn fn)).zip vs) : GMap Ident RecVal) !! ssa_var x t with
  | none => rfl
  | some v =>
    obtain ⟨j, hj, _⟩ := (list_to_map_lookup_Some _ _ _).mp he
    rw [passNames] at hj
    obtain ⟨hlt, hx⟩ := List.getElem?_eq_some_iff.mp hj
    rw [List.getElem_zip, List.getElem_mapIdx] at hx
    have := (ssa_var_inj.inj2 _ _ _ _ (Prod.mk.inj hx).1).2
    rw [List.length_zip, List.length_mapIdx] at hlt
    omega

private theorem allSubst (fn : StaticFnDef) (vs xs ys : List RecVal)
    (hv : fn.sfd_args.length = vs.length) (hx : fn.sfd_static_vars.length = xs.length)
    (hy : fn.sfd_vars.length = ys.length) :
    subst_l (fn.sfd_vars.map Prod.fst) ys (subst_l (fn.sfd_static_vars.map Prod.fst) xs
      (subst_l fn.sfd_args vs (static_expr_to_expr fn.sfd_body))) =
    subst_map (ofList ((names fn).zip (vs ++ (xs ++ ys)))) (static_expr_to_expr fn.sfd_body) := by
  have hx' : (fn.sfd_static_vars.map Prod.fst).length = xs.length := by rw [List.length_map, hx]
  rw [subst_l_subst_map _ _ _ (by rw [List.length_map, hy]), subst_l_subst_map _ _ _ hx',
    subst_l_subst_map _ _ _ hv, ← subst_map_subst_map, ← subst_map_subst_map,
    names, List.zip_append hv, List.zip_append hx', list_to_map_app, list_to_map_app,
    map_union_assoc]

omit params in
private theorem initialBody (fn : StaticFnDef) :
    (pass_fn fn).sfd_body =
      (pass (ofList ((names fn).zip (names (pass_fn fn)))) fn.sfd_body (names fn).length).2 := by
  rw [names, names, List.zip_append (by simp [pass_fn]), List.zip_append (by simp [pass_fn]),
    list_to_map_app, list_to_map_app, map_union_assoc]
  simp only [List.length_append, List.length_map, ← Nat.add_assoc]
  rfl

@[rocq_alias dimsum.examples.compiler.ssa.cr2a_ssa.pass_fn_correct]
theorem pass_fn_correct (f : Ident) (fn : StaticFnDef) :
    trefines (rec_static_mod.{s} (<[f := pass_fn fn]>∅)) (rec_static_mod (<[f := fn]>∅)) := by
  unfold rec_static_mod rec_static_init
  rw [map_insert, map_empty, map_insert, map_empty]
  apply rec_proof
  · intro i; rw [get?_insert_none_iff, get?_insert_none_iff]
  intro n Ki Ks g fi vs h ς hfi
  rcases get?_insert_some_iff.mp hfi with ⟨rfl, rfl⟩ | ⟨_, hfi⟩
  case inr => rw [get?_empty] at hfi; contradiction
  have hv : (pass_fn fn).sfd_args.length = fn.sfd_args.length := List.length_mapIdx
  have hx : (pass_fn fn).sfd_static_vars.length = fn.sfd_static_vars.length := List.length_mapIdx
  have hy : (pass_fn fn).sfd_vars.length = fn.sfd_vars.length := List.length_mapIdx
  have hs : (pass_fn fn).sfd_vars.map Prod.snd = fn.sfd_vars.map Prod.snd := by
    simp only [pass_fn, sizes]
  refine ⟨static_fndef_to_fndef fn, get?_insert_eq rfl, hv, ?_⟩
  intro hlen call ret
  dsimp only [static_fndef_to_fndef, subst_static] at hlen ⊢
  rw [pass_fn_statics_eq_snd, static_locs, static_provs_eq _ _ _ hx]
  tstep_both
  intro ls ιs h' ς' ha hl
  rw [hs] at ha hl
  tstep_trace
  refine ⟨ls, ιs, h', ς', ha, hl, ?_⟩
  intro hp
  refine TTraceEnd ?_ .nil
  rw [hs, List.nil_append, List.nil_append]
  refine ⟨hp, ?_⟩
  have hm := heap_alloc_list_length _ _ _ _ ha
  have hm' := label_state_alloc_list_length _ _ _ _ _ hl hm
  rw [List.length_map] at hm hm'
  let xs := List.zipWith ValLoc (static_locs f fn.sfd_static_vars)
    (static_labels f (fn.sfd_static_vars.map Prod.snd) ς)
  let ys := List.zipWith ValLoc ls ιs
  have hxs : fn.sfd_static_vars.length = xs.length := by
    simp [xs, static_locs, static_provs_length, static_labels_length]
  have hys : fn.sfd_vars.length = ys.length := by
    rw [show ys = List.zipWith ValLoc ls ιs from rfl, List.length_zipWith, ← hm, ← hm', Nat.min_self]
  have hv' := hv.symm.trans hlen.symm
  erw [allSubst (pass_fn fn) vs xs ys hlen.symm (hx.trans hxs) (hy.trans hys),
    allSubst fn vs xs ys hv' hxs hys]
  rw (occs := .pos [1]) [initialBody]
  apply tsim_mono_b_false
  refine pass_correct _ _ _ _ fn.sfd_body n h' ς' _ _ (names fn).length
    _ _ _ call (initialRenames fn (vs ++ (xs ++ ys)) ?_) (initialFresh fn _) ?_
  · simp only [names, List.length_append, List.length_map, hv', hxs, hys]
  intro h'' ς'' v
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  tstep_s
  intro h₃ ς₃ hf hl
  tstep_i
  exact ⟨h₃, ς₃, hf, hl, ret _ _ _ _ _ _ _ _ (o_le.refl _) rfl rfl rfl⟩

end ssa

end cr2a_ssa

end DimSum.Examples
