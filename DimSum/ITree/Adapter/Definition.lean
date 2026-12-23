/-
InteractionTrees 5.2.1, Core.ITreeDefinition.
Copyright (c) 2018 DeepSpec. See third_party/itree/LICENSE.
-/
module

public import DimSum.ITree.Adapter.Coalgebra
public import Iris.Std.RocqPorting
public meta import Iris.Std.RocqPorting

/-! Indexed interaction trees and their observation and corecursion laws. -/

@[expose] public section

namespace DimSum.ITree

open Coinductive Coalgebra

universe u v r w s t
variable {E : Type u → Type v} {R : Type r} {S : Type s} {T : Type t}

@[rocq_alias ITree.Core.ITreeDefinition.itreeF]
inductive ITreeF (E : Type u → Type v) (R : Type r) (A : Type w) where
  | RetF (a : R)
  | TauF (t : A)
  | VisF {X : Type u} (e : E X) (k : X → A)

export ITreeF (RetF TauF VisF)

inductive Tag (E : Type u → Type v) (R : Type r) where
  | ret (a : R)
  | tau
  | vis {X : Type u} (e : E X)

def poly (E : Type u → Type v) (R : Type r) : PFunctor.{max (u+1) v r} :=
  ⟨Tag E R, fun
    | .ret _ => PEmpty
    | .tau => PUnit
    | .vis (X := X) _ => ULift.{max (u+1) v r} X⟩

variable {A : Type w}

def pack : ITreeF E R A → Layer (poly E R) A
  | RetF x => ⟨.ret x,nofun⟩
  | TauF t => ⟨.tau,fun _ => t⟩
  | VisF e k => ⟨.vis e,fun x => k x.down⟩

def unpack : Layer (poly E R) A → ITreeF E R A
  | ⟨.ret x,_⟩ => RetF x
  | ⟨.tau,k⟩ => TauF (k .unit)
  | ⟨.vis e,k⟩ => VisF e (fun x => k (.up x))

theorem unpack_pack (t : ITreeF E R A) : unpack (pack t) = t := by
  cases t <;> rfl

theorem pack_unpack (l : Layer (poly E R) A) : pack (unpack l) = l := by
  rcases l with ⟨i,k⟩
  cases i with
  | ret => simp only [pack,unpack]; congr; funext x; nomatch x
  | tau => rfl
  | vis => rfl

@[rocq_alias ITree.Core.ITreeDefinition.itree]
abbrev itree (E : Type u → Type v) (R : Type r) := Tree (poly E R)

abbrev itree' (E : Type u → Type v) (R : Type r) := ITreeF E R (itree E R)

@[rocq_alias ITree.Core.ITreeDefinition.go]
def go (l : itree' E R) : itree E R := node (pack l)

@[rocq_alias ITree.Core.ITreeDefinition.observe]
def observe (t : itree E R) : itree' E R := unpack (out t)

theorem observe_go (l : itree' E R) : observe (go l) = l := by
  rw [go,observe,out_node,unpack_pack]

theorem go_observe (t : itree E R) : go (observe t) = t := by
  rw [go,observe,pack_unpack,node_out]

abbrev Ret (x : R) : itree E R := go (RetF x)
abbrev Tau (t : itree E R) : itree E R := go (TauF t)
abbrev Vis {X : Type u} (e : E X) (k : X → itree E R) : itree E R := go (VisF e k)

theorem observe_ret (x : R) : observe (E := E) (Ret x) = RetF x := observe_go _
theorem observe_tau (t : itree E R) : observe (Tau t) = TauF t := observe_go _
theorem observe_vis {X : Type u} (e : E X) (k : X → itree E R) :
    observe (Vis e k) = VisF e k := observe_go _

def ITreeF.map {B : Type s} (f : A → B) : ITreeF E R A → ITreeF E R B
  | RetF x => RetF x
  | TauF t => TauF (f t)
  | VisF e k => VisF e (fun x => f (k x))

theorem pack_map {B : Type s} (f : A → B) (l : ITreeF E R A) :
    (pack l).map f = pack (l.map f) := by
  cases l with
  | RetF => simp only [pack,Layer.map,ITreeF.map]; congr; funext x; nomatch x
  | TauF => rfl
  | VisF => rfl

def coiter (f : A → ITreeF E R A) (x : A) : itree E R :=
  Coalgebra.corec (fun a => pack (f a)) x

theorem coiter_eq (f : A → ITreeF E R A) (x : A) :
    coiter f x = go ((f x).map (coiter f)) := by
  unfold coiter
  rw [Coalgebra.corec_eq _ x,pack_map]
  rfl

theorem treeCases {motive : itree E R → Prop} (t : itree E R)
    (ret : ∀ x, motive (Ret x))
    (tau : ∀ x, motive (Tau x))
    (vis : ∀ {X : Type u} (e : E X) k, motive (Vis e k)) : motive t := by
  rw [← go_observe t]
  cases observe t with
  | RetF x => exact ret x
  | TauF x => exact tau x
  | VisF e k => exact vis e k

theorem itree_coind (C : itree E R → itree E R → Prop)
    (h : ∀ x y, C x y →
      (∃ a, x = Ret a ∧ y = Ret a) ∨
      (∃ t u, x = Tau t ∧ y = Tau u ∧ C t u) ∨
      (∃ (X : Type u) (e : E X) (k l : X → itree E R),
        x = Vis e k ∧ y = Vis e l ∧ ∀ a, C (k a) (l a)))
    {x y} (hr : C x y) : x = y := by
  refine Coalgebra.coinduction C ?_ hr
  intro t u ht
  rcases h _ _ ht with (⟨a,rfl,rfl⟩ | ⟨t,u,rfl,rfl,hs⟩ | ⟨X,e,k,l,rfl,rfl,hs⟩)
  · exact ⟨.ret a,nofun,nofun,rfl,rfl,nofun⟩
  · exact ⟨.tau,fun _ => t,fun _ => u,rfl,rfl,fun _ => hs⟩
  · exact ⟨.vis e,fun i => k i.down,fun i => l i.down,rfl,rfl,fun _ => hs _⟩

inductive Step (C : itree E R → itree E R → Prop) : itree E R → itree E R → Prop where
  | ret (x : R) : Step C (Ret x) (Ret x)
  | tau {x y} (h : C x y) : Step C (Tau x) (Tau y)
  | vis {X : Type u} {e : E X} {k l : X → itree E R} (h : ∀ a, C (k a) (l a)) :
      Step C (Vis e k) (Vis e l)

theorem coind_eq (C : itree E R → itree E R → Prop)
    (h : ∀ x y, C x y → Step (fun x y => C x y ∨ x = y) x y ∨ x = y)
    {x y} (hr : C x y) : x = y := by
  apply itree_coind (fun x y => C x y ∨ x = y) _ (Or.inl hr)
  intro x y hxy
  have hx := hxy.elim (h x y) Or.inr
  rcases hx with hx | rfl
  · cases hx with
    | ret => exact .inl ⟨_,rfl,rfl⟩
    | tau hh => exact .inr (.inl ⟨_,_,rfl,rfl,hh⟩)
    | vis hh => exact .inr (.inr ⟨_,_,_,_,rfl,rfl,hh⟩)
  · cases x using treeCases with
    | ret => exact .inl ⟨_,rfl,rfl⟩
    | tau => exact .inr (.inl ⟨_,_,rfl,rfl,.inr rfl⟩)
    | vis => exact .inr (.inr ⟨_,_,_,_,rfl,rfl,fun _ => .inr rfl⟩)

def substStep (k : R → itree E S) : itree E R ⊕ itree E S → ITreeF E S (itree E R ⊕ itree E S)
  | .inl t => match observe t with
    | RetF x => (observe (k x)).map .inr
    | TauF a => TauF (.inl a)
    | VisF e f => VisF e (fun x => .inl (f x))
  | .inr t => (observe t).map .inr

theorem substStep_right (k : R → itree E S) (t : itree E S) :
    coiter (substStep k) (.inr t) = t := by
  refine coind_eq (fun a b => a = coiter (substStep k) (.inr b)) ?_ rfl
  rintro _ t rfl
  rw [coiter_eq]
  cases t using treeCases with
  | ret x => simp only [substStep,observe_ret,ITreeF.map]; exact .inl (.ret x)
  | tau t => simp only [substStep,observe_tau,ITreeF.map]; exact .inl (.tau (.inl rfl))
  | vis e l =>
    simp only [substStep,observe_vis,ITreeF.map]
    exact .inl (.vis (fun _ => .inl rfl))

@[rocq_alias ITree.Core.ITreeDefinition.ITree.subst]
def subst (k : R → itree E S) (t : itree E R) : itree E S := coiter (substStep k) (.inl t)

@[rocq_alias ITree.Core.ITreeDefinition.ITree.bind]
def bind (t : itree E R) (k : R → itree E S) : itree E S := subst k t

@[rocq_alias ITree.Core.ITreeDefinition.ITree.cat]
def cat (k : R → itree E S) (h : S → itree E T) (x : R) : itree E T := bind (k x) h

theorem bind_ret_l (x : R) (k : R → itree E S) : bind (Ret x) k = k x := by
  rw [bind,subst,coiter_eq]
  conv => rhs; rw [← substStep_right k (k x),coiter_eq]
  simp only [substStep,observe_ret]

theorem bind_tau (t : itree E R) (k : R → itree E S) : bind (Tau t) k = Tau (bind t k) := by
  rw [bind,subst,coiter_eq]
  simp only [substStep,observe_tau,ITreeF.map]
  rfl

theorem bind_vis {X : Type u} (e : E X) (f : X → itree E R) (k : R → itree E S) :
    bind (Vis e f) k = Vis e (fun x => bind (f x) k) := by
  rw [bind,subst,coiter_eq]
  simp only [substStep,observe_vis,ITreeF.map]
  rfl

theorem bind_ret_r (t : itree E R) : bind t Ret = t := by
  refine coind_eq (fun a b => a = bind b Ret) ?_ rfl
  rintro _ t rfl
  cases t using treeCases with
  | ret => exact .inr (bind_ret_l _ _)
  | tau => rw [bind_tau]; exact .inl (.tau (.inl rfl))
  | vis => rw [bind_vis]; exact .inl (.vis (fun _ => .inl rfl))

theorem bind_bind (t : itree E R) (k : R → itree E S) (h : S → itree E T) :
    bind (bind t k) h = bind t (fun x => bind (k x) h) := by
  refine coind_eq (fun a b => ∃ t, a = bind (bind t k) h ∧ b = bind t (fun x => bind (k x) h))
    ?_ ⟨t,rfl,rfl⟩
  rintro _ _ ⟨t,rfl,rfl⟩
  cases t using treeCases with
  | ret => rw [bind_ret_l,bind_ret_l]; exact .inr rfl
  | tau => rw [bind_tau,bind_tau,bind_tau]; exact .inl (.tau (.inl ⟨_,rfl,rfl⟩))
  | vis =>
    rw [bind_vis,bind_vis,bind_vis]
    exact .inl (.vis (fun _ => .inl ⟨_,rfl,rfl⟩))

variable {I : Type w}

def iterStep (step : I → itree E (I ⊕ R)) (t : itree E (I ⊕ R)) :
    ITreeF E R (itree E (I ⊕ R)) :=
  match observe t with
  | RetF (.inl i) => TauF (step i)
  | RetF (.inr r) => RetF r
  | TauF t => TauF t
  | VisF e k => VisF e k

@[rocq_alias ITree.Core.ITreeDefinition.ITree.iter]
def iter (step : I → itree E (I ⊕ R)) (x : I) : itree E R :=
  coiter (iterStep step) (step x)

def onLeft (f : I → itree E R) : I ⊕ R → itree E R
  | .inl i => Tau (f i)
  | .inr r => Ret r

theorem iterStep_bind (step : I → itree E (I ⊕ R)) (t : itree E (I ⊕ R)) :
    coiter (iterStep step) t = bind t (onLeft (iter step)) := by
  refine coind_eq (fun a b => ∃ t, a = coiter (iterStep step) t ∧
    b = bind t (onLeft (iter step))) ?_ ⟨t,rfl,rfl⟩
  rintro _ _ ⟨t,rfl,rfl⟩
  rw [coiter_eq]
  cases t using treeCases with
  | ret x =>
    rw [bind_ret_l]
    right
    cases x <;> simp only [iterStep,observe_ret,ITreeF.map,onLeft]
    rfl
  | tau =>
    simp only [iterStep,observe_tau,ITreeF.map,bind_tau]
    exact .inl (.tau (.inl ⟨_,rfl,rfl⟩))
  | vis =>
    simp only [iterStep,observe_vis,ITreeF.map,bind_vis]
    exact .inl (.vis (fun _ => .inl ⟨_,rfl,rfl⟩))

theorem unfold_iter (step : I → itree E (I ⊕ R)) (i : I) :
    iter step i = bind (step i) (onLeft (iter step)) :=
  iterStep_bind _ _

@[rocq_alias ITree.Core.ITreeDefinition.ITree.map]
def map (f : R → S) (t : itree E R) : itree E S := bind t (fun x => Ret (f x))

@[rocq_alias ITree.Core.ITreeDefinition.ITree.trigger]
def trigger {X : Type u} (e : E X) : itree E X := Vis e Ret

@[rocq_alias ITree.Core.ITreeDefinition.ITree.ignore]
def ignore (t : itree E R) : itree E Unit := map (fun _ => ()) t

@[rocq_alias ITree.Core.ITreeDefinition.ITree.spin]
def spin : itree E R := coiter (fun a => TauF a) ()

theorem unfold_spin : spin (E := E) (R := R) = Tau spin := by
  conv => lhs; rw [spin,coiter_eq]
  rfl

@[rocq_alias ITree.Core.ITreeDefinition.ITree.forever]
def forever (t : itree E R) : itree E S := iter (fun _ : Unit => map (fun _ => .inl ()) t) ()

theorem unfold_forever (t : itree E R) : forever (S := S) t = bind t (fun _ => Tau (forever t)) := by
  conv => lhs; rw [forever,unfold_iter,map,bind_bind]
  simp only [bind_ret_l,onLeft]
  rfl

@[rocq_alias ITree.Core.ITreeDefinition.Monad_itree]
instance Monad_itree : Monad (itree E) where
  pure := Ret
  bind := bind
  map := map

end DimSum.ITree
