module

import DimSum.ITree.Upstream
import DimSum.ITree.ProgramLogic.Language

open DimSum DimSum.ITree
inductive Ask : Type → Type where
  | ask (flag : Bool) : Ask Bool

@[instance_reducible] def dropTag : Ask -< Ask := ⟨fun _ e => match e with | .ask _ => .ask false⟩

theorem sendTag (tag : Bool) :
    ITreeToTranslate (trigger (Ask.ask false)) dropTag (trigger (Ask.ask tag)) :=
  ITreeToTranslate_trigger Bool Ask Ask Ask (.ask tag) dropTag ReSum_id dropTag rfl

local instance tagTrue :
    ITreeToTranslate (trigger (Ask.ask false)) dropTag (trigger (Ask.ask true)) := sendTag true
local instance tagFalse :
    ITreeToTranslate (trigger (Ask.ask false)) dropTag (trigger (Ask.ask false)) := sendTag false

example :
    ITreeToTranslate (trigger (Ask.ask false)) dropTag (trigger (Ask.ask true)) ∧
    ITreeToTranslate (trigger (Ask.ask false)) dropTag (trigger (Ask.ask false)) := by
  fail_if_success
    have : ITreeToTranslate (trigger (Ask.ask true)) dropTag (trigger (Ask.ask false)) := inferInstance
  exact ⟨inferInstance,inferInstance⟩

open DimSum.ITree.ProgramLogic
section
variable {L : Language} {e f : L.expr} (P : Prop)

example (h : P → PureStep e f) : PureExec True 0 e e ∧ PureExec P 1 e f := by
  letI : PureExec True 0 e e := ⟨fun _ => .rfl _⟩
  letI : PureExec P 1 e f := ⟨fun hp => .tail _ (.rfl _) (h hp)⟩
  fail_if_success have : PureExec P 0 e f := inferInstance
  exact ⟨inferInstance,inferInstance⟩
end
