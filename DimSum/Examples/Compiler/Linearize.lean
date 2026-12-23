/-
DimSum, dimsum_examples/compiler/linearize.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
import DimSum.Examples.Rec
public import DimSum.Examples.Compiler.Monad
public import DimSum.Examples.Compiler.LinearRec
public import DimSum.Stdpp.Pretty
import DimSum.Stdpp.Submap

/-! Linearizing Rec with fresh temporaries and scoped branch code. -/

@[expose] public section

namespace DimSum.Examples

open scoped CompilerRun

open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap

universe s

@[rocq_alias dimsum.examples.compiler.linearize.tmp_var]
def tmp_var (n : Nat) : Ident := [36] ++ pretty_N n ++ [36]

@[rocq_alias dimsum.examples.compiler.linearize.tmp_var_inj]
instance tmp_var_inj : Inj Eq Eq tmp_var where
  inj x y h := by
    have h' := string_app_inj_r ([36] ++ pretty_N x) ([36] ++ pretty_N y) [36] h
    exact pretty_N_inj.inj _ _ (List.append_cancel_left h')

namespace cr2a_linearize

@[rocq_alias dimsum.examples.compiler.linearize.cr2a_linearize.error]
inductive Error : Prop

@[rocq_alias dimsum.examples.compiler.linearize.cr2a_linearize.M]
abbrev M := compiler_monad Nat (fn_compiler_monoid LExpr) Error

@[rocq_alias dimsum.examples.compiler.linearize.cr2a_linearize.fresh_var]
def fresh_var : M Ident := do
  let n ← cget
  let _ ← cput (n + 1)
  pure (tmp_var n)

@[rocq_alias dimsum.examples.compiler.linearize.cr2a_linearize.pass]
def pass : StaticExpr → M VarVal
  | SVar v => pure (VVar v)
  | SVal v => pure (VVal v)
  | SBinOp e₁ o e₂ => do
    let v₁ ← pass e₁
    let v₂ ← pass e₂
    let v ← fresh_var
    cappend (fun x => LLetE v (LBinOp v₁ o v₂) x)
    pure (VVar v)
  | SLoad e₁ => do
    let v₁ ← pass e₁
    let v ← fresh_var
    cappend (fun x => LLetE v (LLoad v₁) x)
    pure (VVar v)
  | SStore e₁ e₂ => do
    let v₁ ← pass e₁
    let v₂ ← pass e₂
    let v ← fresh_var
    cappend (fun x => LLetE v (LStore v₁ v₂) x)
    pure (VVar v)
  | SCall e₁ args => do
    let v₁ ← pass e₁
    let vs ← cmap (mapArgs args) 0 (fun _ a => a)
    let v ← fresh_var
    cappend (fun x => LLetE v (LCall v₁ vs) x)
    pure (VVar v)
  | SLetE v e₁ e₂ => do
    let v₁ ← pass e₁
    cappend (fun x => LLetE v (LVarVal v₁) x)
    pass e₂
  | SIf e₁ e₂ e₃ => do
    let v₁ ← pass e₁
    let _ ← cget
    let p₂ ← cscope (pass e₂)
    let p₃ ← cscope (pass e₃)
    let v ← fresh_var
    cappend (fun x => LIf (LVarVal v₁)
      (p₂.2 (LLetE v (LVarVal p₂.1) x)) (p₃.2 (LLetE v (LVarVal p₃.1) x)))
    pure (VVar v)
where
  mapArgs : List StaticExpr → List (M VarVal)
    | [] => []
    | e :: l => pass e :: mapArgs l

@[simp] theorem pass_mapArgs (args : List StaticExpr) :
    pass.mapArgs args = args.map pass := by
  induction args with
  | nil => rfl
  | cons e l ih => rw [pass.mapArgs, List.map_cons, ih]

section test
variable [RecLabelParams]

@[rocq_alias dimsum.examples.compiler.linearize.cr2a_linearize.test_fn_1]
def test_fn_1 : FnDef :=
  let x := Ident.ofString "x"
  ⟨[x], [], [], BinOp (BinOp (Var x) OffsetOp (Val (ValNum 2))) AddOp
    (Call (Val (ValFn (Ident.ofString "f"))) [Load (Var x), Val (ValNum 1)]), rfl⟩

end test

@[rocq_alias dimsum.examples.compiler.linearize.cr2a_linearize.pass_state_mono]
theorem pass_state_mono (s : Nat) (es : StaticExpr) (s' : Nat) (ei : LExpr → LExpr) (v : VarVal)
    (h : crun s (pass es) = CResult s' ei (CSuccess v)) : s ≤ s' := by
  induction es using static_expr_ind generalizing s s' ei v with
  | var | val => simp [pass, Pure.pure] at h; omega
  | bin _ _ _ ha hb | store _ _ ha hb =>
    simp [pass, fresh_var, Bind.bind, Pure.pure, and_assoc] at h
    obtain ⟨_, _, _, ha', _, ⟨_, _, _, hb', rfl, _, _⟩, _⟩ := h
    exact Nat.le.step (Nat.le_trans (ha _ _ _ _ ha') (hb _ _ _ _ hb'))
  | load _ ha =>
    simp [pass, fresh_var, Bind.bind, Pure.pure, and_assoc] at h
    obtain ⟨_, _, _, ha', rfl, _, _⟩ := h
    exact Nat.le.step (ha _ _ _ _ ha')
  | cond _ _ _ ha hb hc =>
    simp [pass, fresh_var, Bind.bind, Pure.pure, and_assoc, -Prod.exists] at h
    obtain ⟨_, _, _, hra, _, ⟨_, _, _, hq, _, ⟨_, _, _, hz, rfl, -, -⟩, -⟩, -⟩ := h
    obtain ⟨hrb, -⟩ := (cscope_success ..).mp hq
    obtain ⟨hrc, -⟩ := (cscope_success ..).mp hz
    exact Nat.le.step (Nat.le_trans (ha _ _ _ _ hra)
      (Nat.le_trans (hb _ _ _ _ hrb) (hc _ _ _ _ hrc)))
  | letE _ _ _ ha hb =>
    simp [pass, Bind.bind, and_assoc] at h
    obtain ⟨_, _, _, ha', _, ⟨_, hb', _⟩, _⟩ := h
    exact Nat.le_trans (ha _ _ _ _ ha') (hb _ _ _ _ hb')
  | call e args he hs =>
    simp [pass, fresh_var, Bind.bind, Pure.pure, and_assoc] at h
    obtain ⟨t, _, _, h₁, _, ⟨u, p, vs, h₂, rfl, -, -⟩, -⟩ := h
    refine Nat.le.step (Nat.le_trans (he _ _ _ _ h₁) ?_)
    generalize 0 = m at h₂
    clear h₁
    induction args generalizing t p vs u m with
    | nil => simp [cmap] at h₂; omega
    | cons a l ih =>
      simp [cmap, and_assoc] at h₂
      obtain ⟨_, _, _, ha, _, ⟨_, _, _, hl, rfl, _, _⟩, _⟩ := h₂
      exact Nat.le_trans (hs a (.head _) _ _ _ _ ha)
        (ih (fun x hx => hs x (.tail _ hx)) _ _ _ _ _ hl)

section pass_correct
variable [params : RecLabelParams]

-- Premises and continuation facts at lines 182–194, grouped for the inductions.
private structure Ready (xs : List Ident) (s : Nat) (m : GMap Ident RecVal) : Prop where
  nodup : xs.Nodup
  notmp : ∀ i, tmp_var i ∉ xs
  disj : ∀ v, (m !! v).isSome → v ∉ xs
  bound : ∀ i, (m !! tmp_var i).isSome → i < s

private structure Growth (xs : List Ident) (s t : Nat) (m m' : GMap Ident RecVal) : Prop where
  le : s ≤ t
  sub : m ⊆ m'
  keys : ∀ v, (m' !! v).isSome → (m !! v).isSome ∨ v ∈ xs ∨ ∃ i, v = tmp_var i ∧ i < t

section domains
variable {xs ys : List Ident} {s t u : Nat} {m m' m'' : GMap Ident RecVal}

private theorem Ready.left (h : Ready (xs ++ ys) s m) : Ready xs s m :=
  ⟨(List.nodup_append.mp h.nodup).1,
    fun i hi => h.notmp i (List.mem_append_left _ hi),
    fun v hv hi => h.disj v hv (List.mem_append_left _ hi), h.bound⟩

private theorem Ready.right (h : Ready (xs ++ ys) s m) : Ready ys s m :=
  ⟨(List.nodup_append.mp h.nodup).2.1,
    fun i hi => h.notmp i (List.mem_append_right _ hi),
    fun v hv hi => h.disj v hv (List.mem_append_right _ hi), h.bound⟩

private theorem Ready.perm (h : Ready xs s m) (p : xs.Perm ys) : Ready ys s m :=
  ⟨p.nodup_iff.mp h.nodup, fun i hi => h.notmp i (p.mem_iff.mpr hi),
    fun v hv hi => h.disj v hv (p.mem_iff.mpr hi), h.bound⟩

private theorem Ready.later (h : Ready xs s m) (hle : s ≤ t) : Ready xs t m :=
  { h with bound := fun i hi => Nat.lt_of_lt_of_le (h.bound i hi) hle }

private theorem Growth.refl (xs : List Ident) (s : Nat) (m : GMap Ident RecVal) :
    Growth xs s s m m := ⟨Nat.le_refl _, subset_refl _, fun _ hv => .inl hv⟩

private theorem Growth.more (g : Growth xs s t m m') (h : xs ⊆ ys) : Growth ys s t m m' :=
  ⟨g.le, g.sub, fun v hv => (g.keys v hv).imp_right (Or.imp_left (fun hi => h hi))⟩

private theorem Growth.append (g : Growth xs s t m m') (k : Growth ys t u m' m'') :
    Growth (xs ++ ys) s u m m'' := by
  refine ⟨Nat.le_trans g.le k.le, subset_trans g.sub k.sub, ?_⟩
  intro v hv
  rcases k.keys _ hv with h | h | h
  · rcases g.keys _ h with h | h | ⟨i, rfl, hi⟩
    · exact .inl h
    · exact .inr (.inl (List.mem_append_left _ h))
    · exact .inr (.inr ⟨i, rfl, Nat.lt_of_lt_of_le hi k.le⟩)
  · exact .inr (.inl (List.mem_append_right _ h))
  exact .inr (.inr h)

private theorem Growth.bound (g : Growth xs s t m m') (h : Ready xs s m) (i : Nat)
    (hi : (m' !! tmp_var i).isSome) : i < t := by
  rcases g.keys _ hi with h₁ | h₁ | ⟨j, he, hj⟩
  · exact Nat.lt_of_lt_of_le (h.bound _ h₁) g.le
  · exact (h.notmp _ h₁).elim
  rw [tmp_var_inj.inj _ _ he]
  exact hj

private theorem Ready.after (h : Ready (xs ++ ys) s m) (g : Growth xs s t m m') :
    Ready ys t m' := by
  refine ⟨h.right.nodup, h.right.notmp, ?_, g.bound h.left⟩
  intro v hv hi
  rcases g.keys _ hv with hh | hh | ⟨i, rfl, _⟩
  · exact h.right.disj v hh hi
  · exact (List.nodup_append.mp h.nodup).2.2 _ hh _ hi rfl
  exact h.right.notmp i hi

private theorem Growth.tmp (g : Growth xs s t m m') (h : Ready xs s m) (v : RecVal)
    (hu : t ≤ u) : Growth xs s (u + 1) m (<[tmp_var u := v]>m') := by
  have hf : m' !! tmp_var u = none :=
    Option.not_isSome_iff_eq_none.mp (fun he => Nat.not_lt.mpr hu (g.bound h _ he))
  refine ⟨Nat.le.step (Nat.le_trans g.le hu), subset_trans g.sub (subset_insert hf), ?_⟩
  intro x hx
  rcases get?_insert_isSome.mp hx with rfl | ⟨_, hx⟩
  · exact .inr (.inr ⟨u, rfl, Nat.lt_succ_self _⟩)
  rcases g.keys _ hx with hh | hh | ⟨i, rfl, hi⟩
  · exact .inl hh
  · exact .inr (.inl hh)
  exact .inr (.inr ⟨i, rfl, by omega⟩)

private theorem Ready.letVar {x : Ident} (h : Ready [x] s m) (v : RecVal) :
    Growth [x] s s m (<[x := v]>m) := by
  have hf : m !! x = none := Option.not_isSome_iff_eq_none.mp
    (fun he => h.disj _ he (.head _))
  refine ⟨Nat.le_refl _, subset_insert hf, ?_⟩
  intro y hy
  rcases get?_insert_isSome.mp hy with rfl | ⟨_, hy⟩
  · exact .inr (.inl (.head _))
  exact .inl hy

end domains

section cases
variable {n : Ordinal.{s}} {fns₁ fns₂ : GMap Ident FnDef}

private def LinearSim (n : Ordinal.{s}) (fns₁ fns₂ : GMap Ident FnDef) (e : StaticExpr) : Prop :=
  ∀ (ei' : LExpr) (Ki : List ExprEctx) (ei : LExpr → LExpr) (Ks : List ExprEctx) es h ς v s s' vsi vss
      [RecExprFill es Ks (subst_map vss (static_expr_to_expr e))],
    crun s (pass e) = CResult s' ei (CSuccess v) →
    vss ⊆ vsi → Ready (assigned_vars (static_expr_to_expr e)) s vsi →
    (∀ h' ς' v' vsi', lookup_var_val vsi' v = some v' →
      Growth (assigned_vars (static_expr_to_expr e)) s s' vsi vsi' →
      Rec (expr_fill Ki (subst_map vsi' (lexpr_to_expr ei'))) h' ς' fns₁
          ⪯{rec_trans, rec_trans, n, false}
      Rec (expr_fill Ks (Val v')) h' ς' fns₂) →
    Rec (expr_fill Ki (subst_map vsi (lexpr_to_expr (ei ei')))) h ς fns₁
        ⪯{rec_trans, rec_trans, n, false}
    Rec es h ς fns₂

private theorem linearVar (x : Ident) : LinearSim n fns₁ fns₂ (SVar x) := by
  rintro ei' Ki ei Ks es h ς v s t vsi vss ⟨rfl⟩ hr hsub _ cont
  simp [pass, Pure.pure] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  simp only [static_expr_to_expr, subst_map]
  cases hx : vss !! x with
  | none => tstep_s
  | some w => exact cont _ _ _ _ (lookup_weaken vss vsi _ _ hx hsub) (.refl _ _ _)

private theorem linearVal (x : StaticVal) : LinearSim n fns₁ fns₂ (SVal x) := by
  rintro ei' Ki ei Ks es h ς v s t vsi vss ⟨rfl⟩ hr _ _ cont
  simp [pass, Pure.pure] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  exact cont _ _ _ _ rfl (.refl _ _ _)

private theorem linearLoad {a : StaticExpr} (ha : LinearSim n fns₁ fns₂ a) :
    LinearSim n fns₁ fns₂ (SLoad a) := by
  rintro ei' Ki ei Ks es h ς v s t vsi vss ⟨rfl⟩ hr sub ready cont
  simp [pass, fresh_var, Bind.bind, Pure.pure, and_assoc] at hr
  obtain ⟨u, p, x, hra, rfl, rfl, rfl⟩ := hr
  simp only [static_expr_to_expr, assigned_vars, subst_map] at ready cont ⊢
  refine ha (LLetE (tmp_var u) (LLoad x) ei') Ki p _ _ h ς x s u vsi vss
    hra sub ready ?_
  intro h ς w m hw g
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item,
    lexpr_to_expr, lexpr_op_to_expr, subst_map]
  rw [lookup_var_val_to_expr _ _ _ hw]
  tstep_s
  rintro l ι v' rfl hv
  tstep_i
  refine ⟨v', hv, ?_⟩
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  tstep_i
  rw [← subst_subst_map_delete]
  apply tsim_mono_b _ _ _ _ false
  exact cont _ _ _ _ (get?_insert_eq rfl) (g.tmp ready v' (Nat.le_refl _))

private theorem linearBin {a b : StaticExpr} (op : RecBinOp) (ha : LinearSim n fns₁ fns₂ a)
    (hb : LinearSim n fns₁ fns₂ b) : LinearSim n fns₁ fns₂ (SBinOp a op b) := by
  rintro ei' Ki ei Ks es h ς v s t vsi vss ⟨rfl⟩ hr sub ready cont
  simp [pass, fresh_var, Bind.bind, Pure.pure, and_assoc] at hr
  obtain ⟨r, p, x, hra, _, ⟨u, q, y, hrb, rfl, rfl, rfl⟩, rfl⟩ := hr
  simp only [static_expr_to_expr, assigned_vars, subst_map] at ready cont ⊢
  let tail := LLetE (tmp_var u) (LBinOp x op y) ei'
  refine ha (q tail) Ki p _ _ h ς x s r vsi vss hra sub ready.left ?_
  intro h ς w m hw g
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  refine hb tail Ki q _ _ h ς y r u m vss hrb (subset_trans sub g.sub)
    (ready.after g) ?_
  intro h ς z m' hz g'
  simp only [tail, List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item,
    lexpr_to_expr, lexpr_op_to_expr, subst_map]
  rw [lookup_var_val_to_expr _ _ _ (lookup_var_val_mono _ _ _ _ hw g'.sub),
    lookup_var_val_to_expr _ _ _ hz]
  tstep_s
  intro v' hv
  tstep_i
  refine ⟨v', hv, ?_⟩
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  tstep_i
  rw [← subst_subst_map_delete]
  apply tsim_mono_b _ _ _ _ false
  exact cont _ _ _ _ (get?_insert_eq rfl) ((g.append g').tmp ready v' (Nat.le_refl _))

private theorem linearStore {a b : StaticExpr} (ha : LinearSim n fns₁ fns₂ a)
    (hb : LinearSim n fns₁ fns₂ b) : LinearSim n fns₁ fns₂ (SStore a b) := by
  rintro ei' Ki ei Ks es h ς v s t vsi vss ⟨rfl⟩ hr sub ready cont
  simp [pass, fresh_var, Bind.bind, Pure.pure, and_assoc] at hr
  obtain ⟨r, p, x, hra, _, ⟨u, q, y, hrb, rfl, rfl, rfl⟩, rfl⟩ := hr
  simp only [static_expr_to_expr, assigned_vars, subst_map] at ready cont ⊢
  let tail := LLetE (tmp_var u) (LStore x y) ei'
  refine ha (q tail) Ki p _ _ h ς x s r vsi vss hra sub ready.left ?_
  intro h ς w m hw g
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  refine hb tail Ki q _ _ h ς y r u m vss hrb (subset_trans sub g.sub)
    (ready.after g) ?_
  intro h ς z m' hz g'
  simp only [tail, List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item,
    lexpr_to_expr, lexpr_op_to_expr, subst_map]
  rw [lookup_var_val_to_expr _ _ _ (lookup_var_val_mono _ _ _ _ hw g'.sub),
    lookup_var_val_to_expr _ _ _ hz]
  tstep_s
  rintro l ι rfl hv
  tstep_i
  refine ⟨hv, ?_⟩
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item]
  tstep_i
  rw [← subst_subst_map_delete]
  apply tsim_mono_b _ _ _ _ false
  exact cont _ _ _ _ (get?_insert_eq rfl) ((g.append g').tmp ready z (Nat.le_refl _))

private theorem linearLet (x : Ident) {a b : StaticExpr} (ha : LinearSim n fns₁ fns₂ a)
    (hb : LinearSim n fns₁ fns₂ b) : LinearSim n fns₁ fns₂ (SLetE x a b) := by
  rintro ei' Ki ei Ks es h ς v s t vsi vss ⟨rfl⟩ hr sub ready cont
  simp [pass, Bind.bind, and_assoc] at hr
  obtain ⟨r, p, y, hra, _, ⟨q, hrb, rfl⟩, rfl⟩ := hr
  simp only [static_expr_to_expr, assigned_vars, subst_map, List.cons_append, List.nil_append]
    at ready cont ⊢
  have perm := List.perm_middle (a := x) (l₁ := assigned_vars (static_expr_to_expr a))
    (l₂ := assigned_vars (static_expr_to_expr b))
  have ready' := ready.perm perm.symm
  refine ha (LLetE x (LVarVal y) (q ei')) Ki p _ _ h ς y s r vsi vss
    hra sub ready'.left ?_
  intro h ς w m hw g
  simp only [List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item,
    lexpr_to_expr, lexpr_op_to_expr, subst_map]
  rw [lookup_var_val_to_expr _ _ _ hw]
  tstep_s
  tstep_i
  rw [← subst_subst_map_delete, ← subst_subst_map_delete]
  apply tsim_mono_b_false
  have rest : Ready ([x] ++ assigned_vars (static_expr_to_expr b)) r m := ready'.after g
  have gx := rest.left.letVar w
  refine hb ei' Ki q Ks _ h ς v r t (<[x := w]>m) (<[x := w]>vss) hrb
    (insert_subset_insert (subset_trans sub g.sub)) (rest.after gx) ?_
  intro h ς z m' hz g'
  exact cont h ς z m' hz ((g.append (gx.append g')).more (fun _ hv => perm.mem_iff.mp hv))

private theorem linearIf {a b c : StaticExpr} (ha : LinearSim n fns₁ fns₂ a)
    (hb : LinearSim n fns₁ fns₂ b) (hc : LinearSim n fns₁ fns₂ c) :
    LinearSim n fns₁ fns₂ (SIf a b c) := by
  rintro ei' Ki ei Ks es h ς v s t vsi vss ⟨rfl⟩ hr sub ready cont
  simp [pass, fresh_var, Bind.bind, Pure.pure, and_assoc, -Prod.exists] at hr
  obtain ⟨r, p, x, hra, _, ⟨u, _, q, hq, _, ⟨k, _, z, hz, rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := hr
  obtain ⟨hrb, rfl⟩ := (cscope_success ..).mp hq
  obtain ⟨hrc, rfl⟩ := (cscope_success ..).mp hz
  simp only [static_expr_to_expr, assigned_vars, subst_map] at ready cont ⊢
  let tail := LIf (LVarVal x) (q.2 (LLetE (tmp_var k) (LVarVal q.1) ei'))
    (z.2 (LLetE (tmp_var k) (LVarVal z.1) ei'))
  refine ha tail Ki p _ _ h ς x s r vsi vss hra sub ready.left ?_
  intro h ς w m hw g
  simp only [tail, List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item,
    lexpr_to_expr, lexpr_op_to_expr, subst_map]
  rw [lookup_var_val_to_expr _ _ _ hw]
  tstep_s
  rintro d rfl
  tstep_i
  apply tsim_mono_b_false
  have rest := ready.after g
  have sub' := subset_trans sub g.sub
  cases d <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  · have hu := pass_state_mono _ _ _ _ _ hrb
    refine hc (LLetE (tmp_var k) (LVarVal z.1) ei') Ki z.2 Ks _ h ς z.1 u k m vss
      hrc sub' (rest.right.later hu) ?_
    intro h ς v m' hv g'
    simp only [lexpr_to_expr, lexpr_op_to_expr, subst_map]
    rw [lookup_var_val_to_expr _ _ _ hv]
    tstep_i
    rw [← subst_subst_map_delete]
    apply tsim_mono_b _ _ _ _ false
    have gc : Growth (assigned_vars (static_expr_to_expr c)) r k m m' :=
      ⟨Nat.le_trans hu g'.le, g'.sub, g'.keys⟩
    exact cont _ _ _ _ (get?_insert_eq rfl)
      ((g.append (gc.more (List.subset_append_right _ _))).tmp ready v (Nat.le_refl _))
  · have hk := pass_state_mono _ _ _ _ _ hrc
    refine hb (LLetE (tmp_var k) (LVarVal q.1) ei') Ki q.2 Ks _ h ς q.1 r u m vss
      hrb sub' rest.left ?_
    intro h ς v m' hv g'
    simp only [lexpr_to_expr, lexpr_op_to_expr, subst_map]
    rw [lookup_var_val_to_expr _ _ _ hv]
    tstep_i
    rw [← subst_subst_map_delete]
    apply tsim_mono_b _ _ _ _ false
    exact cont _ _ _ _ (get?_insert_eq rfl)
      ((g.append (g'.more (List.subset_append_left _ _))).tmp ready v hk)

private theorem linearArgs (args : List StaticExpr) (hs : ∀ a ∈ args, LinearSim n fns₁ fns₂ a)
    (ei' : LExpr) (Ki Ks : List ExprEctx) (f : RecVal) (m : Nat) (p : LExpr → LExpr)
    (vs : List VarVal) (s t : Nat) (vsi vss : GMap Ident RecVal)
    (vr : List VarVal) (va : List RecVal) (h : HeapState) (ς : label_state)
    (hr : crun s (cmap (args.map pass) m (fun _ a => a)) = CResult t p (CSuccess vs))
    (sub : vss ⊆ vsi)
    (ready : Ready ((args.map static_expr_to_expr).map assigned_vars).flatten s vsi)
    (hall : List.Forall₂ (fun x v => lookup_var_val vsi x = some v) vr va)
    (cont : ∀ h' ς' va' m',
      List.Forall₂ (fun x v => lookup_var_val m' x = some v) (vr ++ vs) va' →
      Growth ((args.map static_expr_to_expr).map assigned_vars).flatten s t vsi m' →
      Rec (expr_fill Ki (subst_map m' (lexpr_to_expr ei'))) h' ς' fns₁
        ⪯{rec_trans, rec_trans, n, false}
      Rec (expr_fill Ks (Call (Val f) (va'.map Val))) h' ς' fns₂) :
    Rec (expr_fill Ki (subst_map vsi (lexpr_to_expr (p ei')))) h ς fns₁
      ⪯{rec_trans, rec_trans, n, false}
    Rec (expr_fill Ks (Call (Val f) (va.map Val ++
      (args.map static_expr_to_expr).map (subst_map vss)))) h ς fns₂ := by
  induction args generalizing m p vs s vsi vr va h ς with
  | nil =>
    simp [cmap] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    simp only [List.map_nil, List.append_nil] at cont ⊢
    exact cont h ς va vsi hall (.refl _ _ _)
  | cons a l ih =>
    simp [cmap, and_assoc] at hr
    obtain ⟨r, p', x, hra, q, ⟨t, _, ys, hrl, rfl, rfl, rfl⟩, rfl⟩ := hr
    simp only [List.map_cons, List.flatten_cons] at ready cont ⊢
    refine @hs a (.head _) (q ei') Ki p' (CallCtx f va _ :: Ks) _ h ς x s r vsi vss
      ⟨rfl⟩ hra sub ready.left ?_
    intro h ς w m' hw g
    have ha := hall.imp (S := fun x v => lookup_var_val m' x = some v)
      (fun hv => lookup_var_val_mono _ _ _ _ hv g.sub)
    have hc : ∀ h' ς' va' m'',
        List.Forall₂ (fun x v => lookup_var_val m'' x = some v) (vr ++ [x] ++ ys) va' →
        Growth ((l.map static_expr_to_expr).map assigned_vars).flatten r t m' m'' →
        Rec (expr_fill Ki (subst_map m'' (lexpr_to_expr ei'))) h' ς' fns₁
          ⪯{rec_trans, rec_trans, n, false}
        Rec (expr_fill Ks (Call (Val f) (va'.map Val))) h' ς' fns₂ := by
      intro h' ς' va' m'' hargs g'
      rw [List.append_assoc] at hargs
      exact cont h' ς' va' m'' hargs (g.append g')
    simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append, expr_fill_cons, expr_fill_item] using
      ih (fun a ha => hs a (.tail _ ha)) _ q ys r m' (vr ++ [x]) (va ++ [w]) h ς hrl
        (subset_trans sub g.sub) (ready.after g) (ha.append (.cons hw .nil)) hc

private theorem linearCall {a : StaticExpr} {args : List StaticExpr}
    (hcall : rec_proof_call n fns₁ fns₂) (ha : LinearSim n fns₁ fns₂ a)
    (hs : ∀ e ∈ args, LinearSim n fns₁ fns₂ e) : LinearSim n fns₁ fns₂ (SCall a args) := by
  rintro ei' Ki ei Ks es h ς v s t vsi vss ⟨rfl⟩ hr sub ready cont
  simp [pass, fresh_var, Bind.bind, Pure.pure, and_assoc] at hr
  obtain ⟨r, p, x, hra, _, ⟨u, q, ys, hrb, rfl, rfl, rfl⟩, rfl⟩ := hr
  simp only [static_expr_to_expr, static_expr_to_expr_mapArgs, assigned_vars,
    assigned_vars_mapArgs, subst_map, subst_map_mapArgs] at ready cont ⊢
  let tail := LLetE (tmp_var u) (LCall x ys) ei'
  refine ha (q tail) Ki p _ _ h ς x s r vsi vss hra sub ready.left ?_
  intro h ς w m hw g
  refine linearArgs args hs tail Ki Ks w 0 q ys r u m vss [] [] h ς hrb
    (subset_trans sub g.sub) (ready.after g) .nil ?_
  intro h ς vs m' hvs g'
  rw [List.nil_append] at hvs
  simp only [tail, lexpr_to_expr, lexpr_op_to_expr, subst_map, subst_map_mapArgs]
  rw [lookup_var_val_to_expr _ _ _ (lookup_var_val_mono _ _ _ _ hw g'.sub),
    lookup_var_val_to_expr_fmap _ _ _ hvs]
  tstep_s
  rintro f rfl
  have hall : List.Forall₂ (fun e v => e = Val v) (vs.map Val) vs := by
    clear hvs
    induction vs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons rfl ih
  refine hcall n f _ _ (LetECtx (tmp_var u) _ :: Ki) Ks (vs.map Val) (vs.map Val)
    vs vs h h ς ς _ inferInstance inferInstance (o_le.refl _) hall hall rfl rfl rfl ?_
  intro v' h ς
  simp only [expr_fill_cons, expr_fill_item]
  tstep_i
  rw [← subst_subst_map_delete]
  apply tsim_mono_b_false
  exact cont _ _ _ _ (get?_insert_eq rfl) ((g.append g').tmp ready v' (Nat.le_refl _))

end cases

@[rocq_alias dimsum.examples.compiler.linearize.cr2a_linearize.pass_correct]
theorem pass_correct (ei' : LExpr) (Ki : List ExprEctx) (ei : LExpr → LExpr) (Ks : List ExprEctx)
    (es : RecExpr) (es' : StaticExpr) (n : Ordinal.{s}) (h : HeapState) (ς : label_state)
    (fns₁ fns₂ : GMap Ident FnDef) (v : VarVal) (s s' : Nat) (vsi vss : GMap Ident RecVal)
    [hes : RecExprFill es Ks (subst_map vss (static_expr_to_expr es'))]
    (hcall : rec_proof_call n fns₁ fns₂)
    (hr : crun s (pass es') = CResult s' ei (CSuccess v))
    (sub : vss ⊆ vsi)
    (hn : (assigned_vars (static_expr_to_expr es')).Nodup)
    (ht : ∀ i, tmp_var i ∉ assigned_vars (static_expr_to_expr es'))
    (hd : ∀ x, (vsi !! x).isSome → x ∉ assigned_vars (static_expr_to_expr es'))
    (hb : ∀ i, (vsi !! tmp_var i).isSome → i < s)
    (cont : ∀ h' ς' v' vsi', s ≤ s' → lookup_var_val vsi' v = some v' → vsi ⊆ vsi' →
      (∀ x, (vsi' !! x).isSome → (vsi !! x).isSome ∨
        x ∈ assigned_vars (static_expr_to_expr es') ∨ ∃ i, x = tmp_var i ∧ i < s') →
      Rec (expr_fill Ki (subst_map vsi' (lexpr_to_expr ei'))) h' ς' fns₁
        ⪯{rec_trans, rec_trans, n, false}
      Rec (expr_fill Ks (Val v')) h' ς' fns₂) :
    Rec (expr_fill Ki (subst_map vsi (lexpr_to_expr (ei ei')))) h ς fns₁
      ⪯{rec_trans, rec_trans, n, false}
    Rec es h ς fns₂ := by
  have hs : ∀ e, LinearSim n fns₁ fns₂ e := static_expr_ind _ linearVar linearVal
    (fun _ op _ => linearBin op) (fun _ => linearLoad) (fun _ _ => linearStore)
    (fun _ _ _ => linearIf) (fun x _ _ => linearLet x) (fun _ _ => linearCall hcall)
  exact @hs es' ei' Ki ei Ks es h ς v s s' vsi vss hes hr sub ⟨hn, ht, hd, hb⟩
    (fun h ς w m hw g => cont h ς w m g.le hw g.sub g.keys)

@[rocq_alias dimsum.examples.compiler.linearize.cr2a_linearize.pass_fn]
def pass_fn (f : StaticFnDef) : CompilerSuccess Error LFnDef :=
  let x := crun 0 (pass f.sfd_body)
  (fun v => LFnDef.mk f.sfd_args f.sfd_static_vars f.sfd_vars
    (x.c_prog (LEnd (LVarVal v)))) <$> x.c_result

omit params in
@[rocq_alias dimsum.examples.compiler.linearize.cr2a_linearize.pass_fn_args]
theorem pass_fn_args (fn : StaticFnDef) (fn' : LFnDef)
    (hs : pass_fn fn = CSuccess fn') : fn'.lfd_args = fn.sfd_args := by
  unfold pass_fn at hs
  erw [compiler_success_fmap_success] at hs
  obtain ⟨_, _, rfl⟩ := hs
  rfl

omit params in
@[rocq_alias dimsum.examples.compiler.linearize.cr2a_linearize.pass_fn_statics]
theorem pass_fn_statics (fn : StaticFnDef) (fn' : LFnDef)
    (hs : pass_fn fn = CSuccess fn') : fn'.lfd_static_vars = fn.sfd_static_vars := by
  unfold pass_fn at hs
  erw [compiler_success_fmap_success] at hs
  obtain ⟨_, _, rfl⟩ := hs
  rfl

omit params in
@[rocq_alias dimsum.examples.compiler.linearize.cr2a_linearize.pass_fn_vars]
theorem pass_fn_vars (fn : StaticFnDef) (fn' : LFnDef)
    (hs : pass_fn fn = CSuccess fn') : fn'.lfd_vars = fn.sfd_vars := by
  unfold pass_fn at hs
  erw [compiler_success_fmap_success] at hs
  obtain ⟨_, _, rfl⟩ := hs
  rfl

private theorem inputs (a b c : List Ident) (vs ws us : List RecVal)
    (xs : List Ident) (hn : (a ++ (b ++ (c ++ xs))).Nodup)
    (ht : ∀ i, tmp_var i ∉ a ++ (b ++ (c ++ xs))) :
    Ready xs 0 (ofList (a.zip vs) ∪ₘ (ofList (b.zip ws) ∪ₘ ofList (c.zip us))) := by
  rw [← List.append_assoc, ← List.append_assoc] at hn
  simp only [List.mem_append] at ht
  obtain ⟨_, hd, disj⟩ := List.nodup_append.mp hn
  have keys (i : Ident)
      (hi : ((ofList (a.zip vs) ∪ₘ (ofList (b.zip ws) ∪ₘ ofList (c.zip us)) :
        GMap Ident RecVal) !! i).isSome) : i ∈ (a ++ b) ++ c := by
    have key (l : List Ident) (v : List RecVal)
        (h : ((ofList (l.zip v) : GMap Ident RecVal) !! i).isSome) : i ∈ l := by
      obtain ⟨_, hx⟩ := (list_to_map_lookup_is_Some _ _).mp (Option.isSome_iff_exists.mp h)
      exact (List.of_mem_zip hx).1
    rw [lookup_union_is_Some, lookup_union_is_Some] at hi
    rw [List.append_assoc, List.mem_append, List.mem_append]
    exact hi.imp (key _ _) (Or.imp (key _ _) (key _ _))
  refine ⟨hd, fun i hi => ht i (.inr (.inr (.inr hi))),
    fun i hi hx => disj _ (keys i hi) _ hx rfl, ?_⟩
  intro i hi
  have h := keys _ hi
  simp only [List.append_assoc, List.mem_append] at h
  exact (ht i (h.imp_right (Or.imp_right Or.inl))).elim

@[rocq_alias dimsum.examples.compiler.linearize.cr2a_linearize.pass_fn_correct]
theorem pass_fn_correct (f : Ident) (fn : StaticFnDef) (fn' : LFnDef)
    (hs : pass_fn fn = CSuccess fn')
    (hn : (fn.sfd_args ++ (fn.sfd_static_vars.map Prod.fst ++ (fn.sfd_vars.map Prod.fst ++
      assigned_vars (static_expr_to_expr fn.sfd_body)))).Nodup)
    (ht : ∀ i, tmp_var i ∉ fn.sfd_args ++ (fn.sfd_static_vars.map Prod.fst ++
      (fn.sfd_vars.map Prod.fst ++ assigned_vars (static_expr_to_expr fn.sfd_body)))) :
    trefines (linear_rec_mod.{s} (<[f := fn']>∅)) (rec_static_mod (<[f := fn]>∅)) := by
  rcases hr : crun 0 (pass fn.sfd_body) with ⟨s, p, res⟩
  unfold pass_fn at hs
  rw [hr] at hs
  erw [compiler_success_fmap_success] at hs
  obtain ⟨v, hres, rfl⟩ := hs
  dsimp only at hres
  subst res
  unfold linear_rec_mod linear_rec_init rec_static_mod rec_static_init
  rw [map_insert, map_empty, map_insert, map_empty]
  apply rec_proof
  · intro i; rw [get?_insert_none_iff, get?_insert_none_iff]
  intro n Ki Ks g fi vs h ς hfi
  rcases get?_insert_some_iff.mp hfi with ⟨rfl, rfl⟩ | ⟨_, hfi⟩
  case inr => rw [get?_empty] at hfi; contradiction
  refine ⟨static_fndef_to_fndef fn, get?_insert_eq rfl, rfl, ?_⟩
  intro hlen call ret
  dsimp only [static_fndef_to_fndef, lfndef_to_fndef] at hlen ⊢
  rw [subst_l_subst_map _ _ _ hlen.symm, subst_l_subst_map _ _ _ hlen.symm]
  tstep_both
  intro ls ιs h' ς' ha hl
  tstep_trace
  refine ⟨ls, ιs, h', ς', ha, hl, ?_⟩
  intro hp
  refine TTraceEnd ?_ .nil
  refine ⟨hp, ?_⟩
  have hm := heap_alloc_list_length _ _ _ _ ha
  have hm' := label_state_alloc_list_length _ _ _ _ _ hl hm
  rw [List.length_map] at hm hm'
  let ws := List.zipWith ValLoc (static_locs f fn.sfd_static_vars)
    (static_labels f (fn.sfd_static_vars.map Prod.snd) ς)
  let us := List.zipWith ValLoc ls ιs
  have hw : (fn.sfd_static_vars.map Prod.fst).length = ws.length := by
    simp [ws, static_locs, static_provs_length, static_labels_length]
  have hu : (fn.sfd_vars.map Prod.fst).length = us.length := by
    simp [us, ← hm, ← hm']
  unfold us at hu
  unfold ws at hw
  simp only [subst_static, subst_l_subst_map _ _ _ hu, subst_l_subst_map _ _ _ hw,
    ← subst_map_subst_map, ← map_union_assoc, List.nil_append]
  apply tsim_mono_b_false
  have ready := inputs _ _ _ vs ws us _ hn ht
  let K := FreeACtx (ls.zip (fn.sfd_vars.map Prod.snd))
  refine pass_correct (LEnd (LVarVal v)) (K :: Ki) p _ _ fn.sfd_body n h' ς'
    _ _ v 0 s _ _ call hr (subset_refl _) ready.nodup ready.notmp ready.disj ready.bound ?_
  intro h ς w m _ hw _ _
  simp only [K, List.nil_append, List.cons_append, expr_fill_cons, expr_fill_item,
    lexpr_to_expr, lexpr_op_to_expr]
  rw [lookup_var_val_to_expr _ _ _ hw]
  tstep_s
  intro h' ς' hf hl
  tstep_i
  exact ⟨h', ς', hf, hl, ret _ _ _ _ _ _ _ _ (o_le.refl _) rfl rfl rfl⟩

end pass_correct

end cr2a_linearize

end DimSum.Examples
