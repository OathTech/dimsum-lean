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
  tstep_s
  exact ⟨rfl,rfl⟩

theorem implicit_i : x -{m}-> (fun _ _ _ => True) := by
  tstep_i
  exact fun _ _ _ _ => trivial

theorem explicit_s : TStepS m x (fun G => ∃ k, G k (fun Q => x -{m,k}->ₛ Q)) := by
  fail_if_success have : TStepS m x (fun G => G (some 3) (fun Q => Q x)) := by eauto_tstep
  eauto_tstep

theorem explicit_i : TStepI m x (fun G =>
    x -{m}-> (fun b k Q => G b k (fun R => ∃ y, Q y ∧ R y))) := by
  fail_if_success have : TStepI m x (fun G => G true none (fun Q => Q x)) := by eauto_tstep
  eauto_tstep
end

open DimSum.Examples Iris.Std
variable [params : RecLabelParams]

theorem nested (f : Ident) (v : RecVal) (a b : Int) (K : List ExprEctx)
    (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state) :
    TStepI rec_trans.{1}
      (Rec (expr_fill K (Call (Val (ValFn f)) [Val v,BinOp (Val (ValNum a)) AddOp (Val (ValNum b))])) h ς fns)
      (fun G => G true none (fun G' =>
        G' (Rec (expr_fill (([] ++ [CallCtx (ValFn f) [v] []]) ++ K) (Val (ValNum (a + b)))) h ς fns))) := by
  eauto_tstep

theorem filled (f : Ident) (v : RecVal) (a b : Int) (K : List ExprEctx)
    (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state) :
    TStepI rec_trans.{1}
      (Rec (expr_fill K (Call (Val (ValFn f)) [Val v,BinOp (Val (ValNum a)) AddOp (Val (ValNum b))])) h ς fns)
      (fun G => G true none (fun G' =>
        G' (Rec (expr_fill K (Call (Val (ValFn f)) [Val v,Val (ValNum (a + b))])) h ς fns))) := by
  eauto_tstep

section
variable (v : RecVal)

example : RecExprFill (Store (Val v) (Val v)) ([] ++ [StoreLCtx (Val v)]) (Val v) := inferInstance
example : RecExprFill (Store (Val v) (Val v)) ([] ++ [StoreRCtx v]) (Val v) := inferInstance
example : RecExprFill (Store (Val v) (Val v)) [] (Store (Val v) (Val v)) := inferInstance

example : RecExprFill (Store (Val v) (Val v)) [StoreRCtx v] (Val v) := by
  have preferred := (inferInstance : RecExprFill (Store (Val v) (Val v)) _ (Val v))
  exact preferred

example : RecExprFill (Store (Val v) (Val v)) [StoreLCtx (Val v)] (Val v) := by
  fail_if_success have : RecExprFill (Store (Val v) (Val v)) [LoadCtx] (Val v) := inferInstance
  exact inferInstance
end

section
variable (u v w : RecVal)

example : AsVals [Val v,Val v] [] (some (Val v,[Val v])) := by
  have first := (inferInstance : AsVals [Val v,Val v] [] (some _))
  exact first

example : AsVals [Val v,Val v] [v] (some (Val v,[])) := by
  have second := (inferInstance : AsVals [Val v,Val v] [v] (some _))
  have preferred := (inferInstance : AsVals [Val v,Val v] _ (some _))
  have _ : AsVals [Val v,Val v] [v] (some (Val v,[])) := preferred
  exact second

example : AsVals [Val u,Val v] [u,v] none := by
  fail_if_success have : AsVals [Val u,Val v] _ _ := inferInstance
  fail_if_success have : AsVals [Val u,Val v] [u,v] _ := inferInstance
  fail_if_success have : AsVals _ _ (some (Val v,[Val w])) := inferInstance
  fail_if_success have : AsVals _ [] (some (Val v,[Val w])) := inferInstance
  exact inferInstance

example : AsVals [Val u,Val v] [] (some (Val u,[Val v])) := by
  have head := (inferInstance : AsVals [Val u,Val v] _ (some (Val u,_)))
  have tail := (inferInstance : AsVals [Val u,Val v] _ (some (_,[Val v])))
  have _ : AsVals [Val u,Val v] [] (some (Val u,[Val v])) := head
  exact tail

example : AsVals [Val u,Val v,Val w] [u] (some (Val v,[Val w])) := by
  have one := (inferInstance : AsVals [Val u,Val v,Val w] [_] (some _))
  have lastArg := (inferInstance : AsVals [Val u,Val v,Val w] _ (some (_,[_])))
  have _ : AsVals [Val u,Val v,Val w] [u] (some (Val v,[Val w])) := lastArg
  exact one
end
