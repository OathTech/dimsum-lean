module

import DimSum.Examples.Rec
import DimSum.Examples.Asm

open DimSum DimSum.Examples Iris.Std

namespace NamedSteps

variable [params : RecLabelParams] (a b : Int)
    (fns : GMap Ident FnDef) (h : HeapState) (s : label_state)

def myAdd := AddOp

example : RecExprFill (BinOp (Val (ValNum a)) myAdd (Val (ValNum b))) []
    (BinOp (Val (ValNum a)) AddOp (Val (ValNum b))) := by eauto_tstep

example : TStepI rec_trans.{1}
    (Rec (BinOp (Val (ValNum a)) myAdd (Val (ValNum b))) h s fns)
    (fun G => G true none (fun G' => G' (Rec (expr_fill [] (Val (ValNum (a + b)))) h s fns))) := by eauto_tstep

example : (Rec (BinOp (Val (ValNum a)) myAdd (Val (ValNum b))) h s fns)
    -{rec_trans.{1}}-> (fun _ _ Q => Q (Rec (Val (ValNum (a + b))) h s fns)) := by
  tstep_i
  intro _ _ _ hQ
  exact hQ

example : TStepS rec_trans.{1}
    (Rec (BinOp (Val (ValNum a)) myAdd (Val (ValNum b))) h s fns)
    (fun G => G none (fun G' => ∀ x y, ValNum a = ValNum x → ValNum b = ValNum y →
      G' (Rec (expr_fill [] (Val (ValNum (x + y)))) h s fns))) := by eauto_tstep

example : (Rec (BinOp (Val (ValNum a)) myAdd (Val (ValNum b))) h s fns)
    -{rec_trans.{1},none}->ₛ (· = Rec (Val (ValNum (a + b))) h s fns) := by
  tstep_s
  refine ⟨rfl,?_⟩
  intro x y hx hy
  cases hx
  cases hy
  rfl

def myOffset := OffsetOp
def myVal (z : Int) : RecExpr := Val (ValNum z)
def myFn (f : Ident) : RecVal := ValFn f

example (l : Loc) (i : label) : (Rec (BinOp (Val (ValLoc l i)) myOffset (myVal b)) h s fns)
    -{rec_trans.{1}}-> (fun _ _ Q => Q (Rec (Val (ValLoc (l +ₗ b) i)) h s fns)) := by
  tstep_i
  intro _ _ _ hQ
  exact hQ

example (f : Ident) (K : List ExprEctx) :
    (Rec (expr_fill K (Call (Val (myFn f)) [myVal 1,BinOp (myVal a) myAdd (myVal b)])) h s fns)
    -{rec_trans.{1}}-> (fun _ _ Q =>
        Q (Rec (expr_fill K (Call (Val (myFn f)) [myVal 1,myVal (a+b)])) h s fns)) := by
  tstep_i
  intro _ _ _ hQ
  exact hQ

open Iris.Std.PartialMap

def namedWrite (r : Ident) (f : GMap Ident Int → Int) := WriteReg r f
def runWrite (r : Ident) (f : GMap Ident Int → Int) := ARunning [namedWrite r f]

example (rs : GMap Ident Int) (mem : GMap Int (Option Int)) (ins : GMap Int asm_instr)
    (r : Ident) (f : GMap Ident Int → Int) : TStepI asm_trans.{1} ⟨runWrite r f,rs,mem,ins⟩
    (fun G => G true none (fun Q => Q ⟨ARunning [], <[r := f rs]>rs,mem,ins⟩)) := by
  eauto_tstep

example (rs : GMap Ident Int) (mem : GMap Int (Option Int)) (ins : GMap Int asm_instr)
    (r : Ident) (f : GMap Ident Int → Int) : (⟨ARunning [namedWrite r f],rs,mem,ins⟩ : AsmState.{1})
    -{asm_trans, none}->ₛ (· = ⟨ARunning [], <[r := f rs]>rs,mem,ins⟩) := by
  tstep_s
  exact ⟨rfl,rfl⟩

example (rs : GMap Ident Int) (mem : GMap Int (Option Int)) (ins : GMap Int asm_instr)
    (r : Ident) : TStepI asm_trans.{1} ⟨runWrite r (fun _ => 5),rs,mem,ins⟩
    (fun G => G true none (fun Q => Q ⟨ARunning [], <[r := 5]>rs,mem,ins⟩)) := by
  eauto_tstep

end NamedSteps
