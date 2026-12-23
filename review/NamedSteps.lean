module

import DimSum.Examples.Rec
import DimSum.Examples.Asm

open DimSum DimSum.Examples Iris.Std

namespace NamedSteps

variable [params : RecLabelParams] (a b : Int)
    (fns : GMap Ident FnDef) (h : HeapState) (s : label_state)

def myAdd := AddOp

example : (Rec (BinOp (Val (ValNum a)) myAdd (Val (ValNum b))) h s fns)
    -{rec_trans.{1}}-> (fun _ _ Q => Q (Rec (Val (ValNum (a + b))) h s fns)) := by
  unfold myAdd
  apply steps_impl_tstep_i; dsimp only
  intro _ _ _ hQ
  exact hQ

example : (Rec (BinOp (Val (ValNum a)) myAdd (Val (ValNum b))) h s fns)
    -{rec_trans.{1},none}->ₛ (· = Rec (Val (ValNum (a + b))) h s fns) := by
  unfold myAdd
  apply steps_spec_tstep_s; dsimp only
  refine ⟨rfl,?_⟩
  intro x y hx hy
  cases hx
  cases hy
  rfl

example (r : RecState.{1}) : (((MLFRun (some SPLeft),[]),Rec (BinOp (Val (ValNum a)) myAdd (Val (ValNum b))) h s fns),r)
    -{rec_link_trans ∅ ∅ rec_trans.{1} rec_trans}->
      (fun _ _ Q => Q (((MLFRun (some SPLeft),[]),Rec (Val (ValNum (a+b))) h s fns),r)) := by
  unfold myAdd
  apply steps_impl_tstep_i; dsimp only
  intro _ _ _ hQ
  exact hQ

open Iris.Std.PartialMap

def namedWrite (r : Ident) (f : GMap Ident Int → Int) := WriteReg r f
example (rs : GMap Ident Int) (mem : GMap Int (Option Int)) (ins : GMap Int asm_instr)
    (r : Ident) (f : GMap Ident Int → Int) : (⟨ARunning [namedWrite r f],rs,mem,ins⟩ : AsmState.{1})
    -{asm_trans, none}->ₛ (· = ⟨ARunning [], <[r := f rs]>rs,mem,ins⟩) := by
  unfold namedWrite
  apply steps_spec_tstep_s; dsimp only
  exact ⟨rfl,rfl⟩

end NamedSteps
