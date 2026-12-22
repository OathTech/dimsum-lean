/-
DimSum, dimsum/itree/upstream.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ITree.Adapter.Interp
public import DimSum.HintMode

/-! DimSum extensions to InteractionTrees. Recursive interpretation, equations and translation search. -/

@[expose] public section

namespace DimSum

open ITree

-- InteractionTrees Basics.v 46. The same abbreviation appears in spec.v 9.
abbrev void := Empty

universe u v r w s t d
variable {D : Type u → Type d} {E : Type u → Type v}

namespace ITreeStdppNotations
scoped notation:55 k:56 " ≫= " t:55 => ITree.bind t k
scoped notation:15 t:16 " ;; " u:0 => ITree.bind t (fun _ => u)
end ITreeStdppNotations

@[rocq_alias dimsum.core.itree.upstream.ITree.flat_map]
def ITree.flat_map {A : Type s} {E : Type u → Type v} {R : Type r} (f : A → itree E R) : List A → itree E (List R)
  | [] => Ret []
  | y :: ys => ITree.bind (f y) fun r => ITree.bind (ITree.flat_map f ys) fun rs => Ret (r :: rs)

section Equations
variable {R : Type r} {S : Type s} {F : Type u → Type w} {G : Type u → Type t}

@[rocq_alias dimsum.core.itree.upstream.Tau_maybe]
def Tau_maybe (b : Bool) (t : itree E R) : itree E R := if b then Tau t else t

scoped notation:72 "Tau? " b:max t:72 => Tau_maybe b t

@[rocq_alias dimsum.core.itree.upstream.eqit_rewrite]
theorem eqit_rewrite (a b : Bool) (RR : R → R → Prop) {x y : itree E R}
    {P : itree E R → Prop} (h : eqit RR a b x y)
    (hc : ∀ t u, eqit RR a b t u → (P t ↔ P u)) : P x ↔ P y := hc x y h

@[rocq_alias dimsum.core.itree.upstream.interp_trigger_eq]
theorem interp_trigger_eq {X : Type u} (f : E ~>₁ itree F) (e : E X) :
    interp f (trigger e) ≅ ITree.bind (f _ e) (fun x => Tau (Ret x)) := by
  apply eq_itree_iff.mpr
  unfold trigger
  rw [interp_vis]
  simp only [interp_ret]

@[rocq_alias dimsum.core.itree.upstream.interp_trigger_h_ge]
theorem interp_trigger_h_ge (t : itree E R) : interp trigger_h t ≳ t := interp_id_h t

@[rocq_alias dimsum.core.itree.upstream.translate_trigger_eq]
theorem translate_trigger_eq [E -< F] (X : Type u) (e : E X) (h : F ~>₁ G) :
    translate h (send e) ≅ trigger (h X (subevent X e)) := by
  apply eq_itree_iff.mpr
  unfold send trigger
  rw [translate_vis]
  simp only [translate_ret]

@[rocq_alias dimsum.core.itree.upstream.euttge_cong_eq]
theorem euttge_cong_eq {RR : R → S → Prop} {x x' : itree E R} (hx : x ≅ x')
    {y y' : itree E S} (hy : y ≅ y') : euttge RR x y ↔ euttge RR x' y' := by
  rw [eqit_rewrite false false Eq (P := fun t => euttge RR t y) hx
    (fun _ _ h => by rw [eq_itree_eq h]),eq_itree_eq hy]

end Equations

@[rocq_alias dimsum.core.itree.upstream.interp_mrec']
def interp_mrec' (ctx : D ~>₁ itree (D +' E)) {R : Type r} : itree (D +' E) R → itree E R :=
  iter (fun t => match observe t with
    | RetF r => Ret (.inr r)
    | TauF t => Ret (.inl t)
    | VisF (.inl1 d) k => Ret (.inl (ITree.bind (ctx _ d) (fun x => Tau (k x))))
    | VisF (.inr1 e) k => ITree.Vis e (fun x => Ret (.inl (k x))))

@[rocq_alias dimsum.core.itree.upstream.mrec']
def mrec' (ctx : D ~>₁ itree (D +' E)) {X : Type u} (d : D X) : itree E X :=
  interp_mrec' ctx (ctx X d)

@[rocq_alias dimsum.core.itree.upstream.rec']
def rec' {A : Type r} {B : Type u} (body : A → itree (callE A B +' E) B) (a : A) : itree E B :=
  mrec' (calling' body) (Call a)

section Facts

variable (ctx : D ~>₁ itree (D +' E)) {R : Type r} {S : Type s}

@[rocq_alias dimsum.core.itree.upstream._interp_mrec']
def _interp_mrec' : itree' (D +' E) R → itree E R
  | RetF r => Ret r
  | TauF t => Tau (interp_mrec' ctx t)
  | VisF (.inl1 d) k => Tau (interp_mrec' ctx (ITree.bind (ctx _ d) (fun x => Tau (k x))))
  | VisF (.inr1 e) k => ITree.Vis e (fun x => Tau (interp_mrec' ctx (k x)))

@[rocq_alias dimsum.core.itree.upstream.unfold_interp_mrec']
theorem unfold_interp_mrec' (R : Type r) (t : itree (D +' E) R) :
    interp_mrec' ctx t ≅ _interp_mrec' ctx (observe t) := by
  apply eq_itree_iff.mpr
  rw [interp_mrec',unfold_iter]
  cases observe t with
  | RetF | TauF => rw [bind_ret_l]; rfl
  | VisF e k =>
    cases e with
    | inl1 => rw [bind_ret_l]; rfl
    | inr1 => rw [bind_vis]; simp only [bind_ret_l]; rfl

@[rocq_alias dimsum.core.itree.upstream.mrecursive']
def mrecursive' (f : D ~>₁ itree (D +' E)) : D +' E ~>₁ itree E
  | _, .inl1 m => Tau (mrec' f m)
  | _, .inr1 m => trigger m

@[rocq_alias dimsum.core.itree.upstream.eq_itree_mrec']
theorem eq_itree_mrec' {t₁ t₂ : itree (D +' E) R} (h : t₁ ≅ t₂) :
    interp_mrec' ctx t₁ ≅ interp_mrec' ctx t₂ := by
  apply eq_itree_iff.mpr
  refine coind_bind (fun x y => ∃ t₁ t₂, t₁ ≅ t₂ ∧ x = interp_mrec' ctx t₁ ∧
    y = interp_mrec' ctx t₂) ?_ ⟨_,_,h,rfl,rfl⟩
  rintro _ _ ⟨t₁,t₂,ht,rfl,rfl⟩
  rw [eq_itree_eq (unfold_interp_mrec' ctx _ t₁),eq_itree_eq (unfold_interp_mrec' ctx _ t₂)]
  have hh := eqit.unfold.mp ht
  generalize observe t₁ = p, observe t₂ = q at hh ⊢
  cases hh with
  | EqRet h => cases h; exact .ret _
  | EqTau h => exact .tau (.base ⟨_,_,h,rfl,rfl⟩)
  | @EqVis X e k l h =>
    cases e with
    | inl1 d =>
      apply Step.tau
      apply EqClosure.base
      exact ⟨_,_,eqit_bind (eqit_refl (ctx X d)) (fun i => eqit_tau (h i)),rfl,rfl⟩
    | inr1 => exact .vis fun x => .tau (.base ⟨_,_,h x,rfl,rfl⟩)
  | EqTauL h | EqTauR h => contradiction

@[rocq_alias dimsum.core.itree.upstream.interp_mrec_bind']
theorem interp_mrec_bind' (t : itree (D +' E) R) (k : R → itree (D +' E) S) :
    interp_mrec' ctx (ITree.bind t k) ≅
      ITree.bind (interp_mrec' ctx t) (fun x => interp_mrec' ctx (k x)) := by
  apply eq_itree_iff.mpr
  refine coind_bind (fun x y => ∃ t, x = interp_mrec' ctx (ITree.bind t k) ∧
    y = ITree.bind (interp_mrec' ctx t) (fun x => interp_mrec' ctx (k x))) ?_ ⟨t,rfl,rfl⟩
  rintro _ _ ⟨t,rfl,rfl⟩
  rw [eq_itree_eq (unfold_interp_mrec' ctx _ t),unfold_bind t k]
  cases observe t with
  | RetF r =>
    rw [_bind,_interp_mrec',bind_ret_l]
    cases interp_mrec' ctx (k r) using treeCases with
    | ret => exact .ret _
    | tau => exact .tau (.refl _)
    | vis => exact .vis (fun _ => .refl _)
  | TauF =>
    rw [_bind,_interp_mrec',bind_tau,eq_itree_eq (unfold_interp_mrec' ctx _ _),observe_tau]
    exact .tau (.base ⟨_,rfl,rfl⟩)
  | VisF e f =>
    rw [_bind,eq_itree_eq (unfold_interp_mrec' ctx _ _),observe_vis]
    cases e with
    | inl1 d =>
      rw [_interp_mrec',_interp_mrec',bind_tau]
      conv => arg 2; simp only [← bind_tau,← bind_bind]
      exact .tau (.base ⟨_,rfl,rfl⟩)
    | inr1 =>
      rw [_interp_mrec',_interp_mrec',bind_vis]
      simp only [bind_tau]
      exact .vis (fun _ => .tau (.base ⟨_,rfl,rfl⟩))

@[rocq_alias dimsum.core.itree.upstream.interp_mrec'_as_interp_eq]
theorem interp_mrec'_as_interp_eq (t : itree (D +' E) R) :
    interp_mrec' ctx t ≅ interp (mrecursive' ctx) t := by
  apply eq_itree_iff.mpr
  refine coind_bind (fun x y => ∃ t, x = interp_mrec' ctx t ∧
    y = interp (mrecursive' ctx) t) ?_ ⟨t,rfl,rfl⟩
  rintro _ _ ⟨t,rfl,rfl⟩
  rw [eq_itree_eq (unfold_interp_mrec' ctx _ t),unfold_interp]
  cases observe t with
  | RetF => exact .ret _
  | TauF => exact .tau (.base ⟨_,rfl,rfl⟩)
  | VisF e k =>
    cases e with
    | inl1 =>
      rw [_interp_mrec',_interp,mrecursive',bind_tau,
        eq_itree_eq (interp_mrec_bind' ctx _ _),mrec']
      apply Step.tau
      apply EqClosure.bind
      intro i
      rw [eq_itree_eq (unfold_interp_mrec' ctx _ _),observe_tau,_interp_mrec']
      exact .tau (.base ⟨_,rfl,rfl⟩)
    | inr1 =>
      rw [_interp_mrec',_interp,mrecursive',bind_trigger]
      exact .vis (fun _ => .tau (.base ⟨_,rfl,rfl⟩))

@[rocq_alias dimsum.core.itree.upstream.mrec'_as_interp_eq]
theorem mrec'_as_interp_eq {X : Type u} (d : D X) :
    mrec' ctx d ≅ interp (mrecursive' ctx) (ctx X d) :=
  interp_mrec'_as_interp_eq ctx _

end Facts

attribute [local irreducible] interp_mrec'

variable {A : Type r} {B : Type u}

@[rocq_alias dimsum.core.itree.upstream.recursive']
def recursive' (f : A → itree (callE A B +' E) B) : callE A B +' E ~>₁ itree E :=
  case_ (calling' (fun a => Tau (rec' f a))) trigger_h

@[rocq_alias dimsum.core.itree.upstream.rec'_as_interp_eq]
theorem rec'_as_interp_eq (f : A → itree (callE A B +' E) B) (x : A) :
    rec' f x ≅ interp (recursive' f) (f x) := by
  unfold rec'
  rw [eq_itree_eq (mrec'_as_interp_eq _ _)]
  apply eq_itree_interp
  · intro X e
    cases e with
    | inl1 d => cases d; exact eqit_refl _
    | inr1 => exact eqit_refl _
  · exact eqit_refl _

@[rocq_alias dimsum.core.itree.upstream.interp_recursive'_call_eq]
theorem interp_recursive'_call_eq (f : A → itree (callE A B +' E) B) (x : A) :
    interp (recursive' f) (call x) ≅ Tau (ITree.bind (rec' f x) (fun x => Tau (Ret x))) := by
  unfold call
  rw [eq_itree_eq (interp_trigger_eq _ _)]
  exact eq_itree_iff.mpr (bind_tau _ _)

@[rocq_alias dimsum.core.itree.upstream.ITreeToTranslate]
class ITreeToTranslate {F : Type u → Type w} {E : Type u → Type v} {R : Type r}
    (i : itree F R) (h : E -< F) (o : semiOutParam (itree E R)) : Prop where
  itree_to_translate : i ≅ translate h.resum o

attribute [rocq_alias dimsum.core.itree.upstream.Build_ITreeToTranslate] ITreeToTranslate.mk
attribute [rocq_alias dimsum.core.itree.upstream.itree_to_translate] ITreeToTranslate.itree_to_translate
export ITreeToTranslate (itree_to_translate)

section Search
variable {F : Type u → Type w} {R : Type r} {i : itree F R} {h : E -< F} {o : itree E R}

instance [hi : ITreeToTranslate i h o] : RuleResult (ITreeToTranslate i h) o := ⟨hi⟩

@[default_instance] theorem ITreeToTranslate.select
    [hi : RuleResult (ITreeToTranslate i h) o] : ITreeToTranslate i h o := hi.selected

end Search

@[rocq_alias dimsum.core.itree.upstream.ITreeToTranslate_trigger]
theorem ITreeToTranslate_trigger (X : Type u) (D : Type u → Type d)
    (E : Type u → Type v) (F : Type u → Type w) (e : D X)
    (hin : E -< F) (hin₂ : D -< E) (hin₃ : D -< F)
    (he : hin₃.resum X e = hin.resum X (hin₂.resum X e)) :
    ITreeToTranslate (trigger (hin₃.resum X e)) hin (trigger (hin₂.resum X e)) := by
  refine ⟨?_⟩
  letI := hin₂
  change trigger (hin₃.resum X e) ≅ translate hin.resum (send e)
  rw [eq_itree_eq (translate_trigger_eq X e hin.resum),he]
  exact eqit_refl _

@[rocq_alias dimsum.core.itree.upstream.ITreeToTranslate_bind]
instance ITreeToTranslate_bind (R : Type r) (S : Type s) (E : Type u → Type v)
    (F : Type u → Type w) (hin : E -< F) (t₁ : itree F R) (t₂ : itree E R)
    (k₁ : R → itree F S) (k₂ : R → itree E S)
    [ht : ITreeToTranslate t₁ hin t₂] [hk : ∀ x, ITreeToTranslate (k₁ x) hin (k₂ x)] :
    ITreeToTranslate (ITree.bind t₁ k₁) hin (ITree.bind t₂ k₂) := by
  constructor
  rw [translate_bind]
  exact eqit_bind ht.itree_to_translate (fun x => (hk x).itree_to_translate)

@[rocq_alias dimsum.core.itree.upstream.ITreeToTranslate_Ret]
instance ITreeToTranslate_Ret (R : Type r) (E : Type u → Type v) (F : Type u → Type w)
    (hin : E -< F) (x : R) : ITreeToTranslate (Ret x) hin (Ret x) := by
  constructor
  rw [translate_ret]
  exact eqit_refl _

end DimSum
