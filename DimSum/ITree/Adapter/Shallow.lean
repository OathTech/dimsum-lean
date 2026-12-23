/-
InteractionTrees 5.2.1, Eq.Shallow and Eq.Eqit.
Copyright (c) 2018 DeepSpec. See third_party/itree/LICENSE.
-/
module

public import DimSum.ITree.Adapter.Eqit

/-! Observation relations and inversion with heterogeneous event replies. -/

@[expose] public section

namespace DimSum.ITree

universe u v r w s t
variable {E : Type u → Type v} {R : Type r} {S : Type s} {T : Type t}

@[rocq_alias ITree.Eq.Shallow.eqeq]
def eqeq {A : Type u} (P : A → Type v) {a b : A} (p : a = b) : P a → P b → Prop :=
  match p with
  | rfl => Eq

@[rocq_alias ITree.Eq.Shallow.pweqeq]
def pweqeq (RR : R → S → Prop) {X Y : Type u} (p : X = Y) : (X → R) → (Y → S) → Prop :=
  match p with
  | rfl => fun k l => ∀ i, RR (k i) (l i)

theorem eqeq_sigma {A : Type u} {P : A → Type v} {a b : A} {p : a = b} {x : P a} {y : P b}
    (h : eqeq P p x y) : (⟨a,x⟩ : Sigma P) = ⟨b,y⟩ := by
  cases p
  exact congrArg (Sigma.mk a) h

@[rocq_alias ITree.Eq.Shallow.observing]
structure observing (rel : itree' E R → itree' E S → Prop) (x : itree E R) (y : itree E S) : Prop where
  observing_intros ::
  observing_observe : rel (observe x) (observe y)

@[rocq_alias ITree.Eq.Eqit.observing_sub_eqit]
theorem observing_sub_eqit {a b : Bool} {x y : itree E R} (h : observing Eq x y) :
    eqit Eq a b x y := by
  have he := congrArg go h.observing_observe
  rw [go_observe,go_observe] at he
  rw [he]
  exact eqit_refl _

def eqitView (RR : R → S → Prop) (a b : Bool) (x : itree E R) (y : itree E S) :
    itree' E R → itree' E S → Prop
  | RetF r, RetF s => RR r s
  | VisF e k, VisF f l => ∃ p, eqeq E p e f ∧ pweqeq (eqit RR a b) p k l
  | RetF _, VisF _ _ | VisF _ _, RetF _ => False
  | TauF t, TauF u => eqit RR a b t u
  | TauF t, _ => if a then eqit RR a b t y else False
  | _, TauF u => if b then eqit RR a b x u else False

@[rocq_alias ITree.Eq.Eqit.eqit_inv]
theorem eqit_inv {a b : Bool} {RR : R → S → Prop} {x : itree E R} {y : itree E S}
    (h : eqit RR a b x y) : eqitView RR a b x y (observe x) (observe y) := by
  have hh := eqit.unfold.mp h
  generalize hx : observe x = p, hy : observe y = q at hh ⊢
  cases hh with
  | EqRet hr => exact hr
  | EqTau hr => exact hr
  | EqVis hr => exact ⟨rfl,rfl,hr⟩
  | @EqTauL t q ha hr =>
    subst a
    cases q with
    | TauF => exact eqit.unfold.mpr (eqitF_inv_Tau_r hr)
    | _ => exact eqit.unfold.mpr (by rwa [hy])
  | @EqTauR p t hb hr =>
    subst b
    cases p with
    | TauF => exact eqit.unfold.mpr (eqitF_inv_Tau_l hr)
    | _ => exact eqit.unfold.mpr (by rwa [hx])

end DimSum.ITree
