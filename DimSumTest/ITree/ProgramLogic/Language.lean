module

public import DimSum.ITree.ProgramLogic.Language

@[expose] public section

namespace DimSumTest.ITree.ProgramLogic

open DimSum.ITree.ProgramLogic

-- Run one ordinary reduction, then yield. The first reduction need not produce a value.
inductive Action where
  | run (yld : Bool)
  | done

def readVal : Action → Option Unit
  | .done => some ()
  | .run _ => none

inductive tick : Action → Unit → List Nat → Action → Unit → List Action → Bool → Prop where
  | work : tick (.run false) () [7] (.run true) () [] false
  | yieldNow : tick (.run true) () [] .done () [] true

abbrev lang : Language :=
  .mk (of_val := fun _ => .done) (to_val := readVal) (prim_step := tick) {
    mixin_to_of_val := by intro v; cases v; rfl
    mixin_of_to_val := by intro e v h; cases e <;> cases h; rfl
    mixin_val_stuck := by intro _ _ _ _ _ _ _ h; cases h <;> rfl
  }

def start : cfg lang := ((0,[Action.run false,.run true]),())
def mid (i : Nat) : cfg lang := ((i,[Action.run true,.run true]),())
def finish (i : Nat) : cfg lang := ((i,[Action.done,.run true]),())

theorem no_switch (i : Nat) : step start [7] (mid i) ↔ i = 0 := by
  constructor
  · rintro ⟨a,b,e,s,e',s',efs,t,y,h₁,h₂,h₃,h₄,h⟩
    cases h₁
    cases h₂
    cases h
    cases h₃
    exact Eq.symm h₄
  · rintro rfl
    exact .step_atomic 0 0 _ () _ () [] [Action.run false,.run true] false rfl rfl rfl rfl tick.work

theorem after_yield (i : Nat) : nsteps 2 start [7] (finish i) :=
  .nsteps_l 1 _ (mid 0) _ [7] [] ((no_switch 0).mpr rfl)
    (.nsteps_l 0 _ _ _ [] []
      (.step_atomic 0 i _ () _ () [] [Action.run true,.run true] true rfl rfl rfl trivial tick.yieldNow)
      (.nsteps_refl _))

theorem erased (i : Nat) : FromMathlib.Relation.ReflTransGen erased_step start (finish i) :=
  (erased_steps_nsteps ..).mpr ⟨_,_,after_yield i⟩

theorem keep_control : Atomic (Λ := lang) StronglyAtomic (Action.run false) where
  atomic := by intro _ _ _ _ _ _ h; cases h; exact .inl (by decide)

theorem pure_yield : PureStep (Λ := lang) (Action.run true) Action.done where
  pure_step_safe := by intro s; cases s; exact ⟨_,_,_,_,tick.yieldNow⟩
  pure_step_det := by intro _ _ _ _ _ _ h; cases h; exact ⟨rfl,rfl,rfl,rfl,rfl⟩

example (Λ : Language) : DimSum.Inj Eq Eq Λ.of_val := inferInstance

example (Λ : Language) (vs : List Λ.val) :
    Iris.Std.TCForall AsVal (vs.map Λ.of_val) := inferInstance

-- A zero-step stay and a guarded transition with the same initial expression.
section
local instance bypass : PureExec (Λ := lang) True 0 (Action.run true) (Action.run true) :=
  ⟨fun _ => .rfl _⟩
local instance advance : PureExec (Λ := lang) (readVal (Action.run true) = none) 1 (Action.run true) Action.done :=
  ⟨fun _ => .tail _ (.rfl _) pure_yield⟩

local notation "moving" => PureExec (Λ := lang) (readVal (Action.run true) = none) 1 (Action.run true) Action.done
local notation "still" => PureExec (Λ := lang) True 0 (Action.run true) (Action.run true)

example : still ∧ moving := ⟨inferInstance,inferInstance⟩

example : still := by
  have h := (inferInstance : PureExec (Λ := lang) True 0 (Action.run true) _)
  exact h

example : still := by
  have h := (inferInstance : PureExec (Λ := lang) True _ (Action.run true) (Action.run true))
  exact h

example : still := by
  have h := (inferInstance : PureExec (Λ := lang) _ 0 (Action.run true) (Action.run true))
  exact h

example : still := by
  have h := (inferInstance : PureExec (Λ := lang) True _ (Action.run true) _)
  exact h

example : still := by
  have h := (inferInstance : PureExec (Λ := lang) _ 0 (Action.run true) _)
  exact h

example : still := by
  have h := (inferInstance : PureExec (Λ := lang) _ _ (Action.run true) (Action.run true))
  exact h

example : moving := by
  have h := (inferInstance : PureExec (Λ := lang) _ _ (Action.run true) _)
  exact h
end

#print axioms no_switch
#print axioms after_yield
#print axioms erased
#print axioms keep_control
#print axioms pure_yield
#print axioms to_of_val
#print axioms of_to_val
#print axioms val_stuck
#print axioms erased_steps_nsteps
#print axioms of_to_val_flip
#print axioms not_reducible
#print axioms reducible_not_val
#print axioms reducible_no_obs_reducible
#print axioms val_irreducible
#print axioms of_val_inj
#print axioms not_not_stuck
#print axioms strongly_atomic_atomic
#print axioms reducible_fill
#print axioms reducible_fill_inv
#print axioms reducible_no_obs_fill
#print axioms reducible_no_obs_fill_inv
#print axioms irreducible_fill
#print axioms irreducible_fill_inv
#print axioms not_stuck_fill_inv
#print axioms stuck_fill
#print axioms pure_step_ctx
#print axioms pure_step_nsteps_ctx
#print axioms rtc_pure_step_ctx
#print axioms pure_exec_ctx
#print axioms as_val_is_Some
#print axioms prim_step_not_stuck
#print axioms rtc_pure_step_val

end DimSumTest.ITree.ProgramLogic
