module

import DimSum.ProofTechniques
import DimSum.Examples.Rec

open DimSum

section
variable (m : ModTrans Nat) (x : m.m_state)

local instance here_s : TStepS m x (fun G => G none (fun Q => Q x)) where
  tsteps_proof _ h := ⟨none,_,h,steps_spec_end m x⟩

local instance here_i : TStepI m x (fun G => G false none (fun Q => Q x)) where
  tstepi_proof _ h := steps_impl_end m x _ ⟨false,_,h,id,fun _ hQ => ⟨x,rfl,hQ⟩⟩

theorem implicit_s : x -{m, none}->ₛ (fun y => x = y) := by
  apply steps_spec_tstep_s; dsimp only
  exact ⟨rfl,rfl⟩

theorem implicit_i : x -{m}-> (fun _ _ _ => True) := by
  apply steps_impl_tstep_i; dsimp only
  exact fun _ _ _ _ => trivial

theorem explicit_s : TStepS m x (fun G => ∃ k, G k (fun Q => x -{m,k}->ₛ Q)) :=
  tstep_s_generic _ _ _

theorem explicit_i : TStepI m x (fun G =>
    x -{m}-> (fun b k Q => G b k (fun R => ∃ y, Q y ∧ R y))) :=
  tstep_i_generic _ _ _

-- The same local rules are still in scope. Select the generic ones by name.
example : x -{m, none}->ₛ (fun y => x = y) := by
  apply steps_spec_tstep_s (h := tstep_s_generic _ m x)
  exact ⟨none, rfl, steps_spec_end _ _ _ rfl⟩

example : x -{m}-> (fun _ _ _ => True) := by
  apply steps_impl_tstep_i (h := tstep_i_generic _ m x)
  apply steps_impl_end
  exact fun _ _ _ => ⟨x, rfl, fun _ => trivial⟩
end

open DimSum.Examples Iris.Std
variable [params : RecLabelParams]

theorem nested (f : Ident) (v : RecVal) (a b : Int) (K : List ExprEctx)
    (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state) :
    TStepI rec_trans.{1}
      (Rec (expr_fill K (Call (Val (ValFn f)) [Val v,BinOp (Val (ValNum a)) AddOp (Val (ValNum b))])) h ς fns)
      (fun G => G true none (fun G' =>
        G' (Rec (expr_fill (([] ++ [CallCtx (ValFn f) [v] []]) ++ K) (Val (ValNum (a + b)))) h ς fns))) := inferInstance

theorem filled (f : Ident) (v : RecVal) (a b : Int) (K : List ExprEctx)
    (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state) :
    TStepI rec_trans.{1}
      (Rec (expr_fill K (Call (Val (ValFn f)) [Val v,BinOp (Val (ValNum a)) AddOp (Val (ValNum b))])) h ς fns)
      (fun G => G true none (fun G' =>
        G' (Rec (expr_fill K (Call (Val (ValFn f)) [Val v,Val (ValNum (a + b))])) h ς fns))) := inferInstance

-- When the same value occurs twice, either context is legitimate.
example (v : RecVal) : RecExprFill (Store (Val v) (Val v)) [StoreLCtx (Val v)] (Val v) ∧
    RecExprFill (Store (Val v) (Val v)) [StoreRCtx v] (Val v) :=
  ⟨rec_expr_fill_StoreL _ _ [] _, rec_expr_fill_StoreR _ _ [] _⟩

example (v : RecVal) : AsVals [Val v, Val v] [] (some (Val v, [Val v])) ∧
    AsVals [Val v, Val v] [v] (some (Val v, [])) :=
  ⟨as_vals_expr_cons _ _, as_vals_cons _ _ [] _⟩
