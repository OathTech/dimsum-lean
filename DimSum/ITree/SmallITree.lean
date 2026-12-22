/-
DimSum, dimsum/itree/small_itree.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ITree.Upstream
public import DimSum.ITree.Events
public import DimSum.Base
import DimSum.Universes

/-! Small interaction trees, the conversion coalgebras and their induced relations. -/

@[expose] public section

namespace DimSum

namespace SmallITree
open scoped ITree

universe u v b w r t
variable {E : Type u → Type v}
section Tree
variable {R : Type r} [ShrinkEvents.{u,v,b,w} E]

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.itreeF]
inductive itreeF (E : Type u → Type v) (R : Type r) [ShrinkEvents.{u,v,b,w} E] (A : Type t) where
  | RetF (x : R)
  | TauF (t : A)
  | VisF {X : Type b} (e : small_events E X) (k : X → A)

attribute [rocq_alias dimsum.core.itree.small_itree.SmallITree.RetF] itreeF.RetF
attribute [rocq_alias dimsum.core.itree.small_itree.SmallITree.TauF] itreeF.TauF
attribute [rocq_alias dimsum.core.itree.small_itree.SmallITree.VisF] itreeF.VisF
export itreeF (RetF TauF VisF)

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.itree]
structure itree (E : Type u → Type v) (R : Type r) [ShrinkEvents.{u,v,b,w} E] where
  tree : ITree.itree (small_events E) R

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.go]
def go : itreeF E R (itree E R) → itree E R
  | RetF x => ⟨ITree.Ret x⟩
  | TauF t => ⟨ITree.Tau t.tree⟩
  | VisF e k => ⟨ITree.Vis e (fun x => (k x).tree)⟩

@[rocq_alias dimsum.core.itree.small_itree.SmallITree._observe]
def _observe (t : itree E R) : itreeF E R (itree E R) :=
  match ITree.observe t.tree with
  | .RetF x => RetF x
  | .TauF u => TauF ⟨u⟩
  | .VisF e k => VisF e (fun x => ⟨k x⟩)

theorem observe_go (x : itreeF E R (itree E R)) : _observe (go x) = x := by
  cases x <;> simp only [go,_observe,ITree.observe_ret,ITree.observe_tau,ITree.observe_vis]

theorem go_observe (x : itree E R) : go (_observe x) = x := by
  rcases x with ⟨x⟩
  cases x using ITree.treeCases <;>
    simp only [_observe,ITree.observe_ret,ITree.observe_tau,ITree.observe_vis,go]

def fromStep (t : ITree.itree E R) :
    ITree.ITreeF (small_events E) R (ITree.itree E R) :=
  match ITree.observe t with
  | .RetF x => .RetF x
  | .TauF u => .TauF u
  | .VisF e k => .VisF (small_events_to_event _ e) (fun x => k (small_events_to_back _ e x))

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.from_itree]
def from_itree (t : ITree.itree E R) : itree E R := ⟨ITree.coiter fromStep t⟩

def toStep (t : itree E R) : ITree.ITreeF E R (itree E R) :=
  match _observe t with
  | RetF x => .RetF x
  | TauF u => .TauF u
  | VisF e k => .VisF (small_events_from_event (E := E) _ e)
      (fun x => k (small_events_from_back (E := E) _ e x))

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.to_itree]
def to_itree : itree E R → ITree.itree E R := ITree.coiter toStep

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.from_itree_]
abbrev from_itree_ (t : ITree.itree E R) : itree E R :=
  match ITree.observe t with
  | .RetF x => go (RetF x)
  | .TauF u => go (TauF (from_itree u))
  | .VisF e k => go (VisF (small_events_to_event _ e)
      (fun x => from_itree (k (small_events_to_back _ e x))))

end Tree

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.unfold_from_itree_]
theorem unfold_from_itree_ {R : Type r} (t : ITree.itree E R) [ShrinkEvents.{u,v,b,w} E] :
    _observe (from_itree t) = _observe (from_itree_ t) := by
  unfold from_itree_ from_itree
  rw [ITree.coiter_eq]
  unfold fromStep
  cases ITree.observe t <;> rfl

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.inhabited_itree]
instance inhabited_itree [ShrinkEvents.{u,v,b,w} E] {R : Type r} : Inhabited (itree E R) :=
  ⟨from_itree ITree.spin⟩

variable {R : Type r} [ShrinkEvents.{u,v,b,w} E]

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.to_itree_]
abbrev to_itree_ (t : itree E R) : ITree.itree E R :=
  match _observe t with
  | RetF x => ITree.Ret x
  | TauF u => ITree.Tau (to_itree u)
  | VisF e k => ITree.Vis (small_events_from_event (E := E) _ e)
      (fun x => to_itree (k (small_events_from_back (E := E) _ e x)))

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.unfold_to_itree_]
theorem unfold_to_itree_ (t : itree E R) : ITree.observing Eq (to_itree t) (to_itree_ t) := by
  constructor
  unfold to_itree_ to_itree
  rw [ITree.coiter_eq]
  unfold toStep
  cases _observe t <;> rfl

attribute [irreducible] to_itree

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.from_to_itree]
theorem from_to_itree {i : ITree.itree E R} : to_itree (from_itree i) ≅ i := by
  refine ITree.eqit_coind (fun x y => x = to_itree (from_itree y)) ?_ rfl
  rintro _ y rfl
  rw [(unfold_to_itree_ _).observing_observe,to_itree_,unfold_from_itree_,from_itree_]
  cases y using ITree.treeCases with
  | ret x =>
    simp only [ITree.observe_ret,observe_go]
    exact .EqRet rfl
  | tau t =>
    simp only [ITree.observe_tau,observe_go]
    exact .EqTau (.inl rfl)
  | vis e k =>
    simp only [ITree.observe_vis,observe_go]
    rw [← small_events_eq (fun _ e k => ITree.VisF e k) e k]
    exact .EqVis (fun _ => .inl rfl)

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.SmallITree_equiv]
instance SmallITree_equiv : HasEquiv (itree E R) :=
  ⟨fun x y => to_itree x ≅ to_itree y⟩

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.equiv_from_itree]
theorem equiv_from_itree {x y : ITree.itree E R} : from_itree x ≈ from_itree y ↔ x ≅ y := by
  change to_itree (from_itree x) ≅ to_itree (from_itree y) ↔ _
  rw [ITree.eq_itree_eq (from_to_itree (i := x)),ITree.eq_itree_eq (from_to_itree (i := y))]

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.eqit_to_itree]
theorem eqit_to_itree {x y : itree E R} : to_itree x ≅ to_itree y ↔ x ≈ y := Iff.rfl

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.SmallITree_equiv_proper]
theorem SmallITree_equiv_proper {x y : ITree.itree E R} (h : x ≅ y) :
    from_itree x ≈ from_itree y := equiv_from_itree.mpr h

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.SmallITree_to_itree_proper]
theorem SmallITree_to_itree_proper {x y : itree E R} (h : x ≈ y) :
    to_itree x ≅ to_itree y := eqit_to_itree.mpr h

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.SmallITree_equiv_rewrite]
theorem SmallITree_equiv_rewrite {x y : itree E R} {P : itree E R → Prop} (h : x ≈ y)
    (hp : ∀ a b, a ≈ b → (P a ↔ P b)) : P x ↔ P y := hp x y h

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.SmallITree_equiv_equiv]
theorem SmallITree_equiv_equiv : Equivalence (α := itree E R) (· ≈ ·) :=
  ⟨fun _ => ITree.eqit_refl _, fun h => ITree.eqit.symm h, fun h g => ITree.eqit.trans h g⟩

instance : Std.Refl (α := itree E R) (· ≈ ·) := ⟨SmallITree_equiv_equiv.refl⟩
instance : Std.Symm (α := itree E R) (· ≈ ·) := ⟨fun _ _ => SmallITree_equiv_equiv.symm⟩
instance : Trans (α := itree E R) (β := itree E R) (γ := itree E R)
    (· ≈ ·) (· ≈ ·) (· ≈ ·) := ⟨SmallITree_equiv_equiv.trans⟩

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.SmallITree_supseteq]
instance SmallITree_supseteq : SqSupsetEq (itree E R) :=
  ⟨fun x y => to_itree x ≳ to_itree y⟩

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.supseteq_from_itree]
theorem supseteq_from_itree {x y : ITree.itree E R} : from_itree x ⊒ from_itree y ↔ x ≳ y := by
  change to_itree (from_itree x) ≳ to_itree (from_itree y) ↔ _
  rw [ITree.eq_itree_eq (from_to_itree (i := x)),ITree.eq_itree_eq (from_to_itree (i := y))]

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.euttge_to_itree]
theorem euttge_to_itree {x y : itree E R} : to_itree x ≳ to_itree y ↔ x ⊒ y := Iff.rfl

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.SmallITree_supseteq_proper_equiv]
theorem SmallITree_supseteq_proper_equiv {x x' : itree E R} (hx : x ≈ x')
    {y y' : itree E R} (hy : y ≈ y') : x ⊒@{itree E R} y ↔ x' ⊒ y' := by
  rw [← euttge_to_itree,← euttge_to_itree (x := x') (y := y'),
    ITree.eq_itree_eq (SmallITree_to_itree_proper hx),ITree.eq_itree_eq (SmallITree_to_itree_proper hy)]

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.SmallITree_supseteq_proper]
theorem SmallITree_supseteq_proper {x y : ITree.itree E R} (h : x ≳ y) :
    from_itree x ⊒ from_itree y := supseteq_from_itree.mpr h

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.SmallITree_supseteq_proper_flip]
theorem SmallITree_supseteq_proper_flip {x y : ITree.itree E R} (h : y ≳ x) :
    from_itree y ⊒ from_itree x := supseteq_from_itree.mpr h

@[rocq_alias dimsum.core.itree.small_itree.SmallITree.SmallITree_supseteq_preorder]
theorem SmallITree_supseteq_preorder : @Std.IsPreorder (itree E R) ⟨(⊒@{itree E R})⟩ :=
  @Std.IsPreorder.mk _ ⟨(· ⊒ ·)⟩ (fun _ => ITree.eqit_refl _) (fun _ _ _ => ITree.eqit.trans)

instance : Std.Refl (α := itree E R) (· ⊒ ·) := ⟨fun _ => ITree.eqit_refl _⟩
instance : Trans (α := itree E R) (β := itree E R) (γ := itree E R)
    (· ⊒ ·) (· ⊒ ·) (· ⊒ ·) := ⟨ITree.eqit.trans⟩

end SmallITree

scoped prefix:90 "↓ᵢ" => SmallITree.from_itree
scoped prefix:90 "↑ᵢ" => SmallITree.to_itree
scoped notation "(" "↓ᵢ" ")" => SmallITree.from_itree
scoped notation "(" "↑ᵢ" ")" => SmallITree.to_itree

end DimSum
