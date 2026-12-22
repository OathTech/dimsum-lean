/-
DimSum, dimsum_examples/compiler/monad.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Base
public import DimSum.Stdpp.Monad
import DimSum.Axioms
public meta import Lean.Meta.Tactic.Rename

/-! Compiler monoids, state, emitted code, errors and scoped execution. -/

@[expose] public section

namespace DimSum.Examples

open Stdpp

universe u e r s

@[rocq_alias dimsum.examples.compiler.monad.compiler_monoid]
structure CompilerMonoid where
  cm_car : Type u
  cm_empty : cm_car
  cm_comp : cm_car → cm_car → cm_car
  cm_left_id : Std.LawfulLeftIdentity cm_comp cm_empty
  cm_right_id : Std.LawfulRightIdentity cm_comp cm_empty
  cm_assoc : Std.Associative cm_comp

attribute [rocq_alias dimsum.examples.compiler.monad.Build_compiler_monoid] CompilerMonoid.mk
attribute [rocq_alias dimsum.examples.compiler.monad.cm_car] CompilerMonoid.cm_car
attribute [rocq_alias dimsum.examples.compiler.monad.cm_empty] CompilerMonoid.cm_empty
attribute [rocq_alias dimsum.examples.compiler.monad.cm_comp] CompilerMonoid.cm_comp
attribute [rocq_alias dimsum.examples.compiler.monad.cm_left_id] CompilerMonoid.cm_left_id
attribute [rocq_alias dimsum.examples.compiler.monad.cm_right_id] CompilerMonoid.cm_right_id
attribute [rocq_alias dimsum.examples.compiler.monad.cm_assoc] CompilerMonoid.cm_assoc
export CompilerMonoid (cm_car cm_empty cm_comp cm_left_id cm_right_id cm_assoc)
instance : CoeSort CompilerMonoid.{u} (Type u) := ⟨cm_car⟩
attribute [instance] CompilerMonoid.cm_left_id CompilerMonoid.cm_right_id CompilerMonoid.cm_assoc

@[rocq_alias dimsum.examples.compiler.monad.list_compiler_monoid]
def list_compiler_monoid (A : Type u) : CompilerMonoid :=
  ⟨List A, [], List.append,
    @Std.LawfulLeftIdentity.mk _ _ _ _ ⟨⟩ List.nil_append,
    @Std.LawfulRightIdentity.mk _ _ _ _ ⟨⟩ List.append_nil, ⟨List.append_assoc⟩⟩

@[rocq_alias dimsum.examples.compiler.monad.fn_compiler_monoid]
def fn_compiler_monoid (A : Type u) : CompilerMonoid :=
  ⟨A → A, id, Function.comp,
    @Std.LawfulLeftIdentity.mk _ _ _ _ ⟨⟩ (fun _ => rfl),
    @Std.LawfulRightIdentity.mk _ _ _ _ ⟨⟩ (fun _ => rfl), ⟨fun _ _ _ => rfl⟩⟩

@[rocq_alias dimsum.examples.compiler.monad.compiler_success]
inductive CompilerSuccess (E : Sort e) (R : Type r) where
  | CSuccess (res : R)
  | CError (err : E)

attribute [rocq_alias dimsum.examples.compiler.monad.CSuccess] CompilerSuccess.CSuccess
attribute [rocq_alias dimsum.examples.compiler.monad.CError] CompilerSuccess.CError
export CompilerSuccess (CSuccess CError)

@[rocq_alias dimsum.examples.compiler.monad.compiler_success_fmap]
instance compiler_success_fmap (E : Sort e) : FMap (CompilerSuccess.{e,r} E) where
  fmap f
    | CSuccess y => CSuccess (f y)
    | CError err => CError err

instance (E : Type e) : Functor (CompilerSuccess.{e+1,r} E) where
  map := FMap.fmap

instance (E : Prop) : Functor (CompilerSuccess.{0,r} E) where
  map := FMap.fmap

@[rocq_alias dimsum.examples.compiler.monad.compiler_success_fmap_success]
theorem compiler_success_fmap_success (E : Sort e) (RA RB : Type r) (f : RA → RB)
    (x : CompilerSuccess E RA) (y : RB) :
    FMap.fmap f x = CSuccess y ↔ ∃ x', x = CSuccess x' ∧ y = f x' := by
  cases x <;> simp [FMap.fmap, eq_comm]

@[rocq_alias dimsum.examples.compiler.monad.compiler_success_fmap_error]
def compiler_success_fmap_error {E₁ : Sort e} {E₂ : Sort _} {R : Type r} (f : E₁ → E₂) (x : CompilerSuccess E₁ R) :
    CompilerSuccess E₂ R :=
  match x with
  | CSuccess y => CSuccess y
  | CError err => CError (f err)

@[rocq_alias dimsum.examples.compiler.monad.compiler_success_fmap_error_success]
theorem compiler_success_fmap_error_success (E₁ : Sort e) (E₂ : Sort _) (R : Type r)
    (f : E₁ → E₂)
    (x : CompilerSuccess E₁ R) (y : R) :
    compiler_success_fmap_error f x = CSuccess y ↔ x = CSuccess y := by
  cases x <;> simp [compiler_success_fmap_error]

@[rocq_alias dimsum.examples.compiler.monad.compiler_success_bind]
instance compiler_success_bind (E : Sort e) : MBind (CompilerSuccess.{e,r} E) where
  mbind f x := match x with
    | CSuccess y => f y
    | CError err => CError err

instance (E : Type e) : Bind (CompilerSuccess.{e+1,r} E) where
  bind x f := MBind.mbind f x

instance (E : Prop) : Bind (CompilerSuccess.{0,r} E) where
  bind x f := MBind.mbind f x

@[rocq_alias dimsum.examples.compiler.monad.compiler_success_bind_success]
theorem compiler_success_bind_success (E : Sort e) (RA RB : Type r)
    (f : RA → CompilerSuccess E RB)
    (x : CompilerSuccess E RA) (y : RB) :
    MBind.mbind f x = CSuccess y ↔ ∃ x', x = CSuccess x' ∧ f x' = CSuccess y := by
  cases x <;> simp [MBind.mbind]

@[rocq_alias dimsum.examples.compiler.monad.compiler_result]
structure CompilerResult (S : Type s) (A : CompilerMonoid.{u}) (E : Sort e) (R : Type r) where
  CResult ::
  c_state : S
  c_prog : A
  c_result : CompilerSuccess E R

attribute [rocq_alias dimsum.examples.compiler.monad.CResult] CompilerResult.CResult
attribute [rocq_alias dimsum.examples.compiler.monad.c_state] CompilerResult.c_state
attribute [rocq_alias dimsum.examples.compiler.monad.c_prog] CompilerResult.c_prog
attribute [rocq_alias dimsum.examples.compiler.monad.c_result] CompilerResult.c_result
export CompilerResult (CResult c_state c_prog c_result)

@[rocq_alias dimsum.examples.compiler.monad.compiler_monad]
def compiler_monad (S : Type s) (A : CompilerMonoid.{u}) (E : Sort e) (R : Type r) :=
  S → CompilerResult S A E R

@[rocq_alias dimsum.examples.compiler.monad.cbind]
instance cbind (S : Type s) (A : CompilerMonoid.{u}) (E : Sort e) :
    MBind (compiler_monad.{u,e,r,s} S A E) where
  mbind f c s :=
    let ra := c s
    match ra.c_result with
    | CSuccess r =>
      let rb := f r ra.c_state
      CResult rb.c_state (A.cm_comp ra.c_prog rb.c_prog) rb.c_result
    | CError err => CResult ra.c_state ra.c_prog (CError err)

instance (S : Type s) (A : CompilerMonoid.{u}) (E : Type e) :
    Bind (compiler_monad.{u,e+1,r,s} S A E) where
  bind x f := MBind.mbind f x

instance (S : Type s) (A : CompilerMonoid.{u}) (E : Prop) :
    Bind (compiler_monad.{u,0,r,s} S A E) where
  bind x f := MBind.mbind f x

@[rocq_alias dimsum.examples.compiler.monad.cret]
instance cret (S : Type s) (A : CompilerMonoid.{u}) (E : Sort e) :
    MRet (compiler_monad.{u,e,r,s} S A E) where
  mret x s := CResult s A.cm_empty (CSuccess x)

instance (S : Type s) (A : CompilerMonoid.{u}) (E : Type e) :
    Pure (compiler_monad.{u,e+1,r,s} S A E) where
  pure := MRet.mret

instance (S : Type s) (A : CompilerMonoid.{u}) (E : Prop) :
    Pure (compiler_monad.{u,0,r,s} S A E) where
  pure := MRet.mret

section compiler_monad
variable {S : Type s} {A : CompilerMonoid.{u}} {E : Sort e} {R : Type r}

@[rocq_alias dimsum.examples.compiler.monad.cmap]
def cmap {B : Type _} {C : Type r} {S : Type s} {A : CompilerMonoid.{u}} {E : Sort e}
    (l : List B) (n : Nat)
    (f : Nat → B → compiler_monad S A E C) : compiler_monad S A E (List C) :=
  match l with
  | [] => MRet.mret []
  | x :: xs =>
    MBind.mbind (fun c =>
      MBind.mbind (fun cs => MRet.mret (c :: cs)) (cmap xs (n + 1) f)) (f n x)

@[rocq_alias dimsum.examples.compiler.monad.cerror]
def cerror (err : E) : compiler_monad S A E R := fun s => CResult s A.cm_empty (CError err)

@[rocq_alias dimsum.examples.compiler.monad.cassert]
def cassert (err : E) (P : Prop) [Decidable P] : compiler_monad S A E Unit :=
  if decide P then MRet.mret () else cerror err

@[rocq_alias dimsum.examples.compiler.monad.cassert_opt]
def cassert_opt (err : E) (o : Option R) : compiler_monad S A E R :=
  match o with
  | some r => MRet.mret r
  | none => cerror err

@[rocq_alias dimsum.examples.compiler.monad.cget]
def cget : compiler_monad S A E S := fun s => CResult s A.cm_empty (CSuccess s)

@[rocq_alias dimsum.examples.compiler.monad.cput]
def cput (s' : S) : compiler_monad S A E S := fun s => CResult s' A.cm_empty (CSuccess s)

@[rocq_alias dimsum.examples.compiler.monad.cappend]
def cappend (a : A) : compiler_monad S A E Unit := fun s => CResult s a (CSuccess ())

@[rocq_alias dimsum.examples.compiler.monad.cscope]
def cscope (c : compiler_monad S A E R) : compiler_monad S A E (R × A) := fun s =>
  let r := c s
  match r.c_result with
  | CSuccess res => CResult r.c_state A.cm_empty (CSuccess (res, r.c_prog))
  | CError err => CResult r.c_state A.cm_empty (CError err)

@[rocq_alias dimsum.examples.compiler.monad.crun]
def crun (s : S) (c : compiler_monad S A E R) : CompilerResult S A E R := c s

local notation "M" => compiler_monad S A E
variable {RA RB RC : Type r}

@[rocq_alias dimsum.examples.compiler.monad.run_cbind_cret]
theorem run_cbind_cret (y : RA) (f : RA → M RB) (s : S) :
    crun s (MBind.mbind f (MRet.mret y)) = crun s (f y) := by
  simp [crun, MBind.mbind, MRet.mret, Std.LawfulLeftIdentity.left_id]

@[rocq_alias dimsum.examples.compiler.monad.run_cbind_cbind]
theorem run_cbind_cbind (x : M RA) (f : RA → M RB)
    (g : RB → M RC) (s : S) :
    crun s (MBind.mbind g (MBind.mbind f x)) =
      crun s (MBind.mbind (fun y => MBind.mbind g (f y)) x) := by
  simp only [crun, MBind.mbind]
  cases hx : (x s).c_result with
  | CError => rfl
  | CSuccess v =>
    cases hf : (f v (x s).c_state).c_result <;> simp [hf, Std.Associative.assoc]

@[rocq_alias dimsum.examples.compiler.monad.cmap_S]
theorem cmap_S {B : Type _} {C : Type r} (xs : List B) (f : Nat → B → M C)
    (n : Nat) : cmap xs n f = cmap xs (n + 1) (f ∘ Nat.pred) := by
  induction xs generalizing n f with
  | nil => rfl
  | cons x xs ih =>
    simp only [cmap, Function.comp_apply, Nat.pred_succ]
    congr 1
    apply AxFunctionalExtensionality
    intro y
    rw [ih (f := f)]

@[rocq_alias dimsum.examples.compiler.monad.cret_success]
theorem cret_success (R : Type r) (r' : R) (s s' : S) (a : A) (r : R) :
    crun (A := A) (E := E) s (MRet.mret r') = CResult s' a (CSuccess r) ↔
      s' = s ∧ a = A.cm_empty ∧ r = r' := by
  simp [crun, MRet.mret, eq_comm]

@[rocq_alias dimsum.examples.compiler.monad.cbind_success]
theorem cbind_success (x : M RA) (f : RA → M RB)
    (s₁ s₃ : S) (r₃ : RB) (a₃ : A) :
    crun s₁ (MBind.mbind f x) = CResult s₃ a₃ (CSuccess r₃) ↔
      ∃ s₂ a₂ r₂ a₃',
        crun s₁ x = CResult s₂ a₂ (CSuccess r₂) ∧
        crun s₂ (f r₂) = CResult s₃ a₃' (CSuccess r₃) ∧ a₃ = A.cm_comp a₂ a₃' := by
  simp only [crun, MBind.mbind]
  rcases hx : x s₁ with ⟨s₂, a₂, r₂ | err⟩
  · simp only [CompilerResult.CResult.injEq, CompilerSuccess.CSuccess.injEq]
    constructor
    · rcases h : f r₂ s₂ with ⟨s', a', r'⟩
      rintro ⟨rfl, rfl, rfl⟩
      exact ⟨s₂, a₂, r₂, a', ⟨rfl, rfl, rfl⟩, h, rfl⟩
    · rintro ⟨_, _, _, a', ⟨rfl, rfl, rfl⟩, hf, rfl⟩
      rw [hf]
      exact ⟨rfl, rfl, rfl⟩
  · simp

@[rocq_alias dimsum.examples.compiler.monad.cerror_success]
theorem cerror_success (R : Type r) (err : E) (s s' : S) (a : A) (r : R) :
    crun (A := A) s (cerror err) = CResult s' a (CSuccess r) ↔ False := by
  simp [crun, cerror]

@[rocq_alias dimsum.examples.compiler.monad.cassert_success]
theorem cassert_success (P : Prop) [Decidable P] (err : E) (s s' : S) (a : A) (r : Unit) :
    crun (A := A) s (cassert err P) = CResult s' a (CSuccess r) ↔
      s' = s ∧ a = A.cm_empty ∧ r = () ∧ P := by
  unfold cassert
  by_cases h : P
  · simp only [h, decide_true, ite_true, cret_success, and_true]
  · simp [h, cerror_success]

@[rocq_alias dimsum.examples.compiler.monad.cassert_opt_success]
theorem cassert_opt_success (R : Type r) (x : Option R) (err : E) (s s' : S) (a : A) (r : R) :
    crun (A := A) s (cassert_opt err x) = CResult s' a (CSuccess r) ↔
      s' = s ∧ a = A.cm_empty ∧ x = some r := by
  cases x with
  | none => simp [cassert_opt, cerror_success]
  | some y => rw [cassert_opt, cret_success, Option.some.injEq, eq_comm (a := y)]

@[rocq_alias dimsum.examples.compiler.monad.cget_success]
theorem cget_success (s s' : S) (a' : A) (r : S) :
    crun (A := A) (E := E) s cget = CResult s' a' (CSuccess r) ↔
      s' = s ∧ a' = A.cm_empty ∧ r = s := by
  simp [crun, cget, eq_comm]

@[rocq_alias dimsum.examples.compiler.monad.cput_success]
theorem cput_success (s s' s'' : S) (a' : A) (r : S) :
    crun (A := A) (E := E) s (cput s'') = CResult s' a' (CSuccess r) ↔
      s' = s'' ∧ a' = A.cm_empty ∧ r = s := by
  simp [crun, cput, eq_comm]

@[rocq_alias dimsum.examples.compiler.monad.cappend_success]
theorem cappend_success (s s' : S) (a a' : A) (r : Unit) :
    crun (A := A) (E := E) s (cappend a) = CResult s' a' (CSuccess r) ↔
      s' = s ∧ a = a' ∧ r = () := by
  simp [crun, cappend, eq_comm]

@[rocq_alias dimsum.examples.compiler.monad.cscope_success]
theorem cscope_success (R : Type r) (s s' : S) (c : M R) (a' : A) (r : R × A) :
    crun s (cscope c) = CResult s' a' (CSuccess r) ↔
      crun s c = CResult s' r.2 (CSuccess r.1) ∧ a' = A.cm_empty := by
  unfold crun cscope
  cases r
  rcases c s with ⟨_, _, _ | _⟩ <;> simp [eq_comm, and_left_comm, and_comm]

end compiler_monad

meta section
open Lean Meta Elab Tactic

/-- Recognize just the successful runs eliminated in the upstream tactic.
Leave calls to opaque passes intact for the induction hypotheses. -/
def runRule? (ty : Expr) : Option Name := do
  let some (_, lhs, rhs) := ty.eq? | none
  guard (lhs.isAppOf ``crun && rhs.isAppOf ``CompilerResult.CResult &&
    rhs.appArg!.isAppOf ``CompilerSuccess.CSuccess)
  let fn ← lhs.appArg!.headBeta.getAppFn.constName?
  [(``MRet.mret, ``cret_success), (``MBind.mbind, ``cbind_success),
   (``Pure.pure, ``cret_success), (``Bind.bind, ``cbind_success), (``cerror, ``cerror_success),
   (``cassert, ``cassert_success), (``cassert_opt, ``cassert_opt_success), (``cget, ``cget_success),
   (``cput, ``cput_success), (``cappend, ``cappend_success), (``cscope, ``cscope_success)].lookup fn

scoped elab "simplify_crun_eq" : tactic => focus do
  while !(← getGoals).isEmpty do
    let some (fvarId, rule) ← withMainContext do
        for decl in ← getLCtx do
          if decl.isImplementationDetail then continue
          if let some rule := runRule? (← instantiateMVars decl.type) then
            return some (decl.fvarId, rule)
        return none
      | break
    let h ← withMainContext do pure <| mkIdent (← mkFreshUserName `hrun)
    liftMetaTactic fun g => do return [← g.rename fvarId h.getId]
    let lemmaId := mkIdent rule
    evalTactic (← `(tactic| erw [$lemmaId:ident] at $h:ident))
    if rule == ``cerror_success then
      evalTactic (← `(tactic| exact False.elim $h))
      break
    else if rule == ``cbind_success then
      evalTactic (← `(tactic| rcases $h:ident with ⟨_, _, _, _, _, _, _⟩))
    else if rule == ``cassert_success then
      evalTactic (← `(tactic| rcases $h:ident with ⟨_, _, _, _⟩))
    else if rule == ``cscope_success then
      evalTactic (← `(tactic| rcases $h:ident with ⟨_, _⟩))
    else
      evalTactic (← `(tactic| rcases $h:ident with ⟨_, _, _⟩))
    evalTactic (← `(tactic| subst_vars))

end

namespace compiler_test

@[rocq_alias dimsum.examples.compiler.monad.compiler_test.M_test]
abbrev M_test := compiler_monad Int (list_compiler_monoid Int) Ident

@[rocq_alias dimsum.examples.compiler.monad.compiler_test.test_fn]
def test_fn : M_test Int := do
  let x ← pure 1
  let _ ← cput x
  let y ← cget
  cappend [1]
  cappend [2]
  let (_, z) ← cscope (do cappend [3]; cappend [4])
  pure (y + sum_list (List.map Int.toNat z))

@[rocq_alias dimsum.examples.compiler.monad.compiler_test.test_error]
def test_error : M_test Int := do
  let x ← cerror (Ident.ofString "a")
  cappend [1]
  pure x

@[rocq_alias dimsum.examples.compiler.monad.compiler_test.M_test2]
abbrev M_test2 := compiler_monad Int (fn_compiler_monoid (List Int)) Ident

@[rocq_alias dimsum.examples.compiler.monad.compiler_test.test_fn2]
def test_fn2 : M_test2 Int := do
  let x ← pure 1
  cappend (fun x => 0 :: x)
  cappend (fun x => 1 :: x)
  pure x

end compiler_test

end DimSum.Examples
