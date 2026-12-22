/-
DimSum, dimsum/axioms.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import Iris.Std.RocqPorting
import DimSum.Base

/-! The source assumptions are theorems over Lean’s existing foundations. -/

@[expose] public section

namespace DimSum

namespace Ax

@[rocq_alias dimsum.core.axioms.Ax.eq_rect_eq]
theorem eq_rect_eq (U : Type _) (p : U) (Q : U → Sort _) (x : Q p) (h : p = p) :
    x = Eq.rec (motive := fun q _ => Q q) x h := rfl

end Ax

/-! The public fields of the EqdepTheory instance at line 13.
`EqDep` records the equality of the indices as well as of the values,
just as in Stdlib.Logic.EqdepFacts. The family can be proposition-valued. -/
namespace UIPM

@[rocq_alias Stdlib.Logic.EqdepFacts.eq_dep]
inductive EqDep (U : Type _) (P : U → Sort _) (p : U) (x : P p) : (q : U) → P q → Prop where
  | intro : EqDep U P p x p x

private theorem transport {U : Type _} {P : U → Sort _} {p q : U} {x : P p} {y : P q}
    (h : EqDep U P p x q y) :
    ∃ e : p = q, Eq.rec (motive := fun q _ => P q) x e = y := by
  cases h
  exact ⟨rfl,rfl⟩

@[rocq_alias dimsum.core.axioms.UIPM.eq_rect_eq]
theorem eq_rect_eq (U : Type _) (p : U) (Q : U → Sort _) (x : Q p) (h : p = p) :
    x = Eq.rec (motive := fun q _ => Q q) x h :=
  Ax.eq_rect_eq U p Q x h

@[rocq_alias dimsum.core.axioms.UIPM.eq_rec_eq]
theorem eq_rec_eq (U : Type _) (p : U) (Q : U → Type) (x : Q p) (h : p = p) :
    x = Eq.rec (motive := fun q _ => Q q) x h :=
  Ax.eq_rect_eq U p Q x h

@[rocq_alias dimsum.core.axioms.UIPM.eq_dep_eq]
theorem eq_dep_eq (U : Type _) (P : U → Sort _) (p : U) (x y : P p)
    (h : EqDep U P p x p y) : x = y := by
  obtain ⟨e,he⟩ := transport h
  exact (eq_rect_eq U p P x e).trans he

@[rocq_alias dimsum.core.axioms.UIPM.UIP]
theorem UIP (U : Type _) (x y : U) (p₁ p₂ : x = y) : p₁ = p₂ := by
  cases p₁
  apply eq_dep_eq U (x = ·) x rfl p₂
  exact Eq.rec (motive := fun z p => EqDep U (x = ·) x rfl z p) .intro p₂

@[rocq_alias dimsum.core.axioms.UIPM.UIP_refl]
theorem UIP_refl (U : Type _) (x : U) (p : x = x) : p = rfl := UIP U x x p rfl

@[rocq_alias dimsum.core.axioms.UIPM.Streicher_K]
theorem Streicher_K (U : Type _) (x : U) (P : x = x → Prop) (h : P rfl)
    (p : x = x) : P p := (UIP_refl U x p).symm ▸ h

@[rocq_alias dimsum.core.axioms.UIPM.inj_pair2]
theorem inj_pair2 (U : Type _) (Q : U → Type _) (p : U) (x y : Q p)
    (h : Sigma.mk (β := Q) p x = ⟨p,y⟩) : x = y :=
  eq_dep_eq U Q p x y <| Eq.rec (motive := fun z _ => EqDep U Q p x z.1 z.2) .intro h

end UIPM

export UIPM (eq_rect_eq eq_rec_eq eq_dep_eq UIP UIP_refl Streicher_K inj_pair2)

theorem UIPM.mk_eq {U : Type _} {Q : U → Type _} {p : U} {x y : Q p} :
    Sigma.mk (β := Q) p x = ⟨p,y⟩ ↔ x = y :=
  ⟨inj_pair2 U Q p x y, fun h => congrArg (Sigma.mk p) h⟩

/-- Simplify dependent pair equalities whose first projections already agree. -/
scoped macro "simplify_K" : tactic =>
  `(tactic| (
    simp (config := {failIfUnchanged := false}) only [UIPM.mk_eq,heq_eq_eq] at *
    subst_vars))

@[rocq_alias dimsum.core.axioms.AxChoice]
theorem AxChoice (A B : Type _) (R : A → B → Prop) :
    (∀ x, ∃ y, R x y) → ∃ f : A → B, ∀ x, R x (f x) :=
  Classical.axiomOfChoice

@[rocq_alias dimsum.core.axioms.AxClassic]
theorem AxClassic (P : Prop) : P ∨ ¬P := Classical.em P

@[rocq_alias dimsum.core.axioms.AxProofIrrelevance]
theorem AxProofIrrelevance (A : Prop) (p₁ p₂ : A) : p₁ = p₂ := rfl

@[rocq_alias dimsum.core.axioms.AxFunctionalExtensionality]
theorem AxFunctionalExtensionality {A B : Sort _} (f g : A → B) :
    (∀ x, f x = g x) → f = g := funext

@[rocq_alias dimsum.core.axioms.AxChoice1]
theorem AxChoice1 {A B : Type _} {P : A → Prop} {R : A → B → Prop} :
    (∀ x, P x → ∃ y, R x y) →
    ∃ f : Subtype P → B, ∀ x (h : P x), R x (f ⟨x,h⟩) := by
  intro hp
  obtain ⟨f,hf⟩ := AxChoice (Subtype P) B (fun x y => R x.val y) (fun x => hp x.val x.property)
  exact ⟨f,fun x h => hf ⟨x,h⟩⟩

@[rocq_alias dimsum.core.axioms.AxChoice2]
theorem AxChoice2 {A₁ A₂ B : Type _} {P₁ : A₁ → Prop} {P₂ : A₂ → Prop}
    {R : A₁ → A₂ → B → Prop} :
    (∀ x₁ x₂, P₁ x₁ → P₂ x₂ → ∃ y, R x₁ x₂ y) →
    ∃ f : Subtype P₁ → Subtype P₂ → B, ∀ x₁ x₂ (h₁ : P₁ x₁) (h₂ : P₂ x₂),
      R x₁ x₂ (f ⟨x₁,h₁⟩ ⟨x₂,h₂⟩) := by
  intro hp
  obtain ⟨f,hf⟩ := AxChoice1 (A := A₁ × A₂) (B := B) (P := fun x => P₁ x.1 ∧ P₂ x.2)
    (R := fun x y => R x.1 x.2 y) (fun x h => hp x.1 x.2 h.1 h.2)
  exact ⟨fun x y => f ⟨(x.val,y.val),x.property,y.property⟩,
    fun x₁ x₂ h₁ h₂ => hf (x₁,x₂) ⟨h₁,h₂⟩⟩

end DimSum
