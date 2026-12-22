/-
DimSum support for the Lean Coinductive library at e9b076b.
Copyright: developers and contributors. See LICENSE.
-/
module

public import Coinductive

/-! Corecursion on polynomial functors with a seed in an independent
universe. In particular, the seed for the small tree may be a large tree. -/

@[expose] public section

namespace DimSum.Coalgebra
open Coinductive
universe u v w
variable {P : PFunctor.{u}} {A : Type v} {B : Type w}

structure Layer (P : PFunctor.{u}) (A : Type v) where
  tag : P.In
  next : P.Out tag → A

instance (P : PFunctor.{u}) : PF (Layer.{u,u} P) where
  P := P
  unpack l := .obj l.tag l.next
  pack
    | .obj i k => ⟨i,k⟩
    | .obj_dummy e => nomatch e
  unpack_pack _ := rfl
  pack_unpack := by rintro _ (⟨_,_⟩|⟨⟨⟩⟩); rfl

def Layer.map (f : A → B) (l : Layer P A) : Layer P B :=
  ⟨l.tag, fun x => f (l.next x)⟩

abbrev Tree (P : PFunctor.{u}) := CoInd (Layer.{u,u} P)

def node (l : Layer P (Tree P)) : Tree P := CoInd.fold _ l
def out (t : Tree P) : Layer P (Tree P) := CoInd.unfold _ t

theorem node_out (t : Tree P) : node (out t) = t := fold_unfold _ _
theorem out_node (l : Layer P (Tree P)) : out (node l) = l := unfold_fold _ _

def prefixAt (f : A → Layer P A) : (n : Nat) → A → CoIndN (Layer.{u,u} P) n
  | 0, _ => ⟨⟩
  | n+1, x => (f x).map (prefixAt f n)

def corec (f : A → Layer P A) (x : A) : Tree P where
  approx n := prefixAt f n x
  is_coherent := by
    intro n m
    induction n generalizing m x with
    | zero => simp only [coherent]
    | succ n ih =>
      cases m with
      | zero => simp only [coherent]
      | succ m =>
        simp only [prefixAt,coherent]
        exact .single (f x).tag _ _ (fun i => prefixAt f n ((f x).next i))
          (fun i => prefixAt f m ((f x).next i)) rfl rfl (fun _ => ih _ _)

theorem corec_eq (f : A → Layer P A) (x : A) :
    corec f x = node ((f x).map (corec f)) := by
  apply CoInd.ext
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    rw [node,CoInd.fold_approx]
    rfl

theorem corec_out (f : A → Layer P A) (x : A) :
    out (corec f x) = (f x).map (corec f) := by
  rw [corec_eq f x,out_node]

theorem corec_same {D : Type u} (f : D → Layer P D) (x : D) :
    corec f x = cofix (Layer P) f x := by
  apply CoInd.ext
  intro n
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [corec_eq,cofix_eq,node,CoInd.fold_approx,CoInd.fold_approx]
    change Layer.mk (f x).tag (fun i => (corec f ((f x).next i)).approx n) =
      Layer.mk (f x).tag (fun i => (cofix (Layer P) f ((f x).next i)).approx n)
    exact congrArg _ (funext fun i => ih _)

theorem coinduction (R : Tree P → Tree P → Prop)
    (h : ∀ x y, R x y → ∃ (i : P.In) (k l : P.Out i → Tree P),
      x = node ⟨i,k⟩ ∧ y = node ⟨i,l⟩ ∧ ∀ a, R (k a) (l a))
    {x y} (hr : R x y) : x = y := by
  apply CoInd.ext
  intro n
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    obtain ⟨i,k,l,rfl,rfl,hs⟩ := h _ _ hr
    rw [node,node,CoInd.fold_approx,CoInd.fold_approx]
    change Layer.mk i (fun a => (k a).approx n) = Layer.mk i (fun a => (l a).approx n)
    exact congrArg _ (funext fun a => ih (hs a))

end DimSum.Coalgebra
