/-
InteractionTrees 5.2.1, Eq.Eqit.
Copyright (c) 2018 DeepSpec. See third_party/itree/LICENSE.
-/
module

public import DimSum.ITree.Adapter.Definition

/-! Strong and weak bisimulation, with inductively bounded silent stuttering. -/

@[expose] public section

namespace DimSum.ITree

universe u v r w s t
variable {E : Type u → Type v} {R : Type r} {S : Type s} {T : Type t}

abbrev TreeRel (E : Type u → Type v) (R : Type r) (S : Type s) := itree E R → itree E S → Prop

@[rocq_alias ITree.Eq.Eqit.eqitF]
inductive eqitF (RR : R → S → Prop) (b1 b2 : Bool) (vclo : TreeRel E R S → TreeRel E R S)
    (sim : TreeRel E R S) : itree' E R → itree' E S → Prop where
  | EqRet {x y} (h : RR x y) : eqitF RR b1 b2 vclo sim (RetF x) (RetF y)
  | EqTau {x y} (h : sim x y) : eqitF RR b1 b2 vclo sim (TauF x) (TauF y)
  | EqVis {X : Type u} {e : E X} {k : X → itree E R} {l : X → itree E S}
      (h : ∀ i, vclo sim (k i) (l i)) : eqitF RR b1 b2 vclo sim (VisF e k) (VisF e l)
  | EqTauL {x q} (hb : b1) (h : eqitF RR b1 b2 vclo sim (observe x) q) :
      eqitF RR b1 b2 vclo sim (TauF x) q
  | EqTauR {p y} (hb : b2) (h : eqitF RR b1 b2 vclo sim p (observe y)) :
      eqitF RR b1 b2 vclo sim p (TauF y)

@[rocq_alias ITree.Eq.Eqit.eqit_]
def eqit_ (RR : R → S → Prop) (b1 b2 : Bool) (vclo : TreeRel E R S → TreeRel E R S)
    (sim : TreeRel E R S) : TreeRel E R S :=
  fun x y => eqitF RR b1 b2 vclo sim (observe x) (observe y)

variable {RR : R → S → Prop} {a b : Bool}
  {x : itree E R} {y : itree E S}
  {sim : itree E R → itree E S → Prop}
  {p : itree' E R} {q : itree' E S}

@[rocq_alias ITree.Eq.Eqit.eqitF_mono]
theorem eqitF_mono {cl cl' : TreeRel E R S → TreeRel E R S} {sim' : TreeRel E R S}
    (h : eqitF RR a b cl sim p q)
    (hc : ∀ x y, cl sim x y → cl' sim' x y) (hm : ∀ x y, sim x y → sim' x y) :
    eqitF RR a b cl' sim' p q := by
  induction h with
  | EqRet h => exact .EqRet h
  | EqTau h => exact .EqTau (hm _ _ h)
  | EqVis h => exact .EqVis (fun x => hc _ _ (h x))
  | EqTauL hb _ ih => exact .EqTauL hb ih
  | EqTauR hb _ ih => exact .EqTauR hb ih

@[rocq_alias ITree.Eq.Eqit.eqit__mono]
theorem eqit_body_mono {sim' : TreeRel E R S} (h : eqit_ RR a b id sim x y)
    (hm : ∀ x y, sim x y → sim' x y) : eqit_ RR a b id sim' x y :=
  eqitF_mono h hm hm

open Lean.Order in
@[partial_fixpoint_monotone]
theorem eqit_mono_rec {α : Sort w} [PartialOrder α] (RR : R → S → Prop) (a b : Bool)
    (x : itree E R) (y : itree E S)
    (f : α → itree E R → itree E S → ReverseImplicationOrder)
    (hf : monotone f) :
    @monotone _ _ _ ReverseImplicationOrder.instOrder (fun i => eqit_ RR a b id (f i) x y) :=
  fun i j hij h => eqit_body_mono h (hf i j hij)

def eqit (RR : R → S → Prop) (a b : Bool) (x : itree E R) (y : itree E S) : Prop :=
  eqit_ RR a b id (eqit RR a b) x y
coinductive_fixpoint

attribute [rocq_alias ITree.Eq.Eqit.eqit] eqit

@[rocq_alias ITree.Eq.Eqit.eq_itree]
abbrev eq_itree (RR : R → S → Prop) : TreeRel E R S := eqit RR false false

@[rocq_alias ITree.Eq.Eqit.eutt]
abbrev eutt (RR : R → S → Prop) : TreeRel E R S := eqit RR true true

@[rocq_alias ITree.Eq.Eqit.euttge]
abbrev euttge (RR : R → S → Prop) : TreeRel E R S := eqit RR true false

scoped infix:50 " ≅ " => eq_itree Eq
scoped infix:50 " ≈ᵢ " => eutt Eq
scoped infix:50 " ≳ " => euttge Eq

theorem eqit.unfold : eqit RR a b x y ↔ eqitF RR a b id (eqit RR a b) (observe x) (observe y) :=
  iff_of_eq (eqit.eq_1 ..)

theorem eqit_coind (C : TreeRel E R S)
    (h : ∀ x y, C x y →
      eqitF RR a b id (fun t u => C t u ∨ eqit RR a b t u) (observe x) (observe y))
    (hr : C x y) : eqit RR a b x y := by
  refine eqit.coinduct RR a b (fun t u => C t u ∨ eqit RR a b t u) ?_ _ _ (.inl hr)
  rintro t u (hs|he)
  · exact h t u hs
  · exact eqit_body_mono (eqit.unfold.mp he) (fun _ _ => Or.inr)

theorem eqit_ret {r s} (h : RR r s) : eqit (E := E) RR a b (Ret r) (Ret s) := by
  rw [eqit.unfold,observe_ret,observe_ret]
  exact .EqRet h

theorem eqit_tau (h : eqit RR a b x y) : eqit RR a b (Tau x) (Tau y) := by
  rw [eqit.unfold,observe_tau,observe_tau]
  exact .EqTau h

theorem eqit_vis {X : Type u} {e : E X} {k : X → itree E R} {l : X → itree E S}
    (h : ∀ i, eqit RR a b (k i) (l i)) : eqit RR a b (Vis e k) (Vis e l) := by
  rw [eqit.unfold,observe_vis,observe_vis]
  exact .EqVis h

theorem eqit_tau_l (h : eqit RR true b x y) : eqit RR true b (Tau x) y := by
  rw [eqit.unfold,observe_tau]
  exact .EqTauL rfl (eqit.unfold.mp h)

theorem eqit_tau_r (h : eqit RR a true x y) : eqit RR a true x (Tau y) := by
  rw [eqit.unfold,observe_tau]
  exact .EqTauR rfl (eqit.unfold.mp h)

theorem eqit_refl (t : itree E R) : eqit Eq a b t t := by
  refine eqit.coinduct Eq a b Eq ?_ t t rfl
  rintro t _ rfl
  cases observe t with
  | RetF => exact .EqRet rfl
  | TauF => exact .EqTau rfl
  | VisF => exact .EqVis fun _ => rfl

theorem eqit_mon {RR' : R → S → Prop} {a' b' : Bool} (h : eqit RR a b x y)
    (hr : ∀ r s, RR r s → RR' r s) (ha : a → a') (hb : b → b') : eqit RR' a' b' x y := by
  refine eqit.coinduct RR' a' b' (eqit RR a b) ?_ _ _ h
  intro t u ht
  have hh := eqit.unfold.mp ht
  generalize observe t = p, observe u = q at hh ⊢
  induction hh with
  | EqRet h => exact .EqRet (hr _ _ h)
  | EqTau h => exact .EqTau h
  | EqVis h => exact .EqVis h
  | EqTauL h _ ih => exact .EqTauL (ha h) ih
  | EqTauR h _ ih => exact .EqTauR (hb h) ih

theorem eqit_flip {RR' : S → R → Prop} (h : eqit RR a b x y)
    (hr : ∀ r s, RR r s → RR' s r) : eqit RR' b a y x := by
  refine eqit.coinduct RR' b a (fun t u => eqit RR a b u t) ?_ _ _ h
  intro t u ht
  have hh := eqit.unfold.mp ht
  generalize observe t = p, observe u = q at hh ⊢
  induction hh with
  | EqRet h => exact .EqRet (hr _ _ h)
  | EqTau h => exact .EqTau h
  | EqVis h => exact .EqVis h
  | EqTauL h _ ih => exact .EqTauR h ih
  | EqTauR h _ ih => exact .EqTauL h ih

theorem eqit.symm {z : itree E R} (h : eqit Eq a b x z) : eqit Eq b a z x :=
  eqit_flip h fun _ _ => Eq.symm

theorem eq_itree_eq {z : itree E R} (h : x ≅ z) : x = z := by
  refine itree_coind (eq_itree Eq) ?_ h
  intro t u ht
  have hh := eqit.unfold.mp ht
  rw [← go_observe t,← go_observe u]
  generalize observe t = p, observe u = q at hh ⊢
  cases hh with
  | EqRet h => cases h; exact .inl ⟨_,rfl,rfl⟩
  | EqTau h => exact .inr (.inl ⟨_,_,rfl,rfl,h⟩)
  | EqVis h => exact .inr (.inr ⟨_,_,_,_,rfl,rfl,h⟩)
  | EqTauL h | EqTauR h => contradiction

theorem eq_itree_iff {z : itree E R} : x ≅ z ↔ x = z :=
  ⟨eq_itree_eq,fun h => h ▸ eqit_refl _⟩

theorem eqitF_inv_Tau_r (h : eqitF RR true b id (eqit RR true b) p (TauF y)) :
    eqitF RR true b id (eqit RR true b) p (observe y) := by
  generalize he : TauF y = q at h
  induction h with
  | EqTau h =>
    cases he
    exact .EqTauL rfl (eqit.unfold.mp h)
  | EqTauL h _ ih => exact .EqTauL h (ih he)
  | EqTauR _ h => cases he; exact h
  | EqRet | EqVis => contradiction

theorem eqitF_inv_Tau_l (h : eqitF RR a true id (eqit RR a true) (TauF x) q) :
    eqitF RR a true id (eqit RR a true) (observe x) q := by
  generalize he : TauF x = p at h
  induction h with
  | EqTau h =>
    cases he
    exact .EqTauR rfl (eqit.unfold.mp h)
  | EqTauR h _ ih => exact .EqTauR h (ih he)
  | EqTauL _ h => cases he; exact h
  | EqRet | EqVis => contradiction

theorem eqitF_inv_Tau (h : eqitF RR a b id (eqit RR a b) (TauF x) (TauF y)) :
    eqit RR a b x y := by
  cases h with
  | EqTau h => exact h
  | EqTauL hb h => subst a; exact eqit.unfold.mpr (eqitF_inv_Tau_r h)
  | EqTauR hb h => subst b; exact eqit.unfold.mpr (eqitF_inv_Tau_l h)

theorem eqit_inv_Tau (h : eqit RR a b (Tau x) (Tau y)) : eqit RR a b x y := by
  rw [eqit.unfold,observe_tau,observe_tau] at h
  exact eqitF_inv_Tau h

@[rocq_alias ITree.Eq.Eqit.tau_euttge]
theorem tau_euttge (t : itree E R) : Tau t ≳ t := eqit_tau_l (eqit_refl _)

@[rocq_alias ITree.Eq.Eqit.tau_eutt]
theorem tau_eutt (t : itree E R) : Tau t ≈ᵢ t := eqit_tau_l (eqit_refl _)

def rcompose {A B C : Type _} (P : A → B → Prop) (Q : B → C → Prop) (x : A) (z : C) :=
  ∃ y, P x y ∧ Q y z

section trans
variable {SS : S → T → Prop} {z : itree' E T}

abbrev transF (E : Type u → Type v) (RR : R → S → Prop) (SS : S → T → Prop) (a b : Bool) :=
  eqitF (rcompose RR SS) a b id (E := E) (rcompose (eqit RR a b) (eqit SS a b))
theorem transF_nonTau (h : eqitF RR a b id (eqit RR a b) p q)
    (g : eqitF SS a b id (eqit SS a b) q z)
    (hz : ∀ t, z ≠ TauF t) : transF E RR SS a b p z := by
  induction g generalizing p with
  | @EqRet r s hr =>
    generalize he : RetF r = o at h
    induction h with
    | EqRet h => cases he; exact .EqRet ⟨_,h,hr⟩
    | EqTauL ha _ ih => exact .EqTauL ha (ih he)
    | EqVis | EqTau | EqTauR => contradiction
  | EqTau => exact False.elim (hz _ rfl)
  | @EqVis X e k l hk =>
    generalize he : VisF e k = o at h
    induction h with
    | EqVis h => cases he; exact .EqVis (fun i => ⟨_,h i,hk i⟩)
    | EqTauL ha _ ih => exact .EqTauL ha (ih he)
    | EqRet | EqTau | EqTauR => contradiction
  | EqTauL ha _ ih => subst a; exact ih (eqitF_inv_Tau_r h) hz
  | EqTauR => exact False.elim (hz _ rfl)

theorem transF_aux (h : eqitF RR a b id (eqit RR a b) p q)
    (g : eqitF SS a b id (eqit SS a b) q z) : transF E RR SS a b p z := by
  induction h generalizing z with
  | @EqRet r s hr =>
    generalize he : RetF s = o at g
    induction g with
    | EqRet h => cases he; exact .EqRet ⟨_,hr,h⟩
    | EqTauR hb _ ih => exact .EqTauR hb (ih he)
    | EqVis | EqTau | EqTauL => contradiction
  | EqTau h =>
    by_cases ht : ∃ t, z = TauF t
    · obtain ⟨t,rfl⟩ := ht
      exact .EqTau ⟨_,h,eqitF_inv_Tau g⟩
    have hn : ∀ t, z ≠ TauF t := fun t he => ht ⟨t,he⟩
    cases g with
    | EqTau => exact False.elim (hn _ rfl)
    | EqTauR => exact False.elim (hn _ rfl)
    | EqTauL ha g => exact .EqTauL ha (transF_nonTau (eqit.unfold.mp h) g hn)
  | @EqVis X e k l hk =>
    generalize he : VisF e l = o at g
    induction g with
    | EqVis h => cases he; exact .EqVis (fun i => ⟨_,hk i,h i⟩)
    | EqTauR hb _ ih => exact .EqTauR hb (ih he)
    | EqRet | EqTau | EqTauL => contradiction
  | EqTauL ha _ ih => exact .EqTauL ha (ih g)
  | @EqTauR o y hb _ ih =>
    generalize he : TauF y = u at g
    induction g with
    | EqTau h => cases he; exact .EqTauR hb (ih (eqit.unfold.mp h))
    | EqTauL _ h => cases he; exact ih h
    | EqTauR hb _ ihg => exact .EqTauR hb (ihg he)
    | EqRet | EqVis => contradiction

@[rocq_alias ITree.Eq.Eqit.eqit_trans]
theorem eqit_trans {z : itree E T} (h : eqit RR a b x y) (g : eqit SS a b y z) :
    eqit (rcompose RR SS) a b x z := by
  refine eqit.coinduct _ _ _ (rcompose (eqit RR a b) (eqit SS a b)) ?_ _ _ ⟨_,h,g⟩
  rintro t u ⟨m,ht,hu⟩
  exact transF_aux (eqit.unfold.mp ht) (eqit.unfold.mp hu)

theorem eqit.trans {t z : itree E R} (h : eqit Eq a b x t) (g : eqit Eq a b t z) :
    eqit Eq a b x z :=
  eqit_mon (eqit_trans h g) (by rintro _ _ ⟨_,rfl,rfl⟩; rfl) id id

end trans

instance (a b : Bool) : Std.Refl (eqit (E := E) (R := R) Eq a b) := ⟨eqit_refl⟩
instance (a : Bool) : Std.Symm (eqit (E := E) (R := R) Eq a a) := ⟨fun _ _ => eqit.symm⟩
instance (a b : Bool) : Trans (eqit (E := E) (R := R) Eq a b)
    (eqit Eq a b) (eqit Eq a b) := ⟨eqit.trans⟩

theorem eutt_of_euttge {t : itree E R} (h : x ≳ t) : x ≈ᵢ t :=
  eqit_mon h (fun _ _ => id) id fun _ => rfl

def _bind (k : R → itree E S) (f : itree E R → itree E S) : itree' E R → itree E S
  | RetF x => k x
  | TauF t => Tau (f t)
  | VisF e l => Vis e (fun x => f (l x))

@[rocq_alias ITree.Eq.Eqit.unfold_bind]
theorem unfold_bind (t : itree E R) (k : R → itree E S) :
    bind t k = _bind k (fun u => bind u k) (observe t) := by
  cases t using treeCases with
  | ret => rw [observe_ret,bind_ret_l]; rfl
  | tau => rw [observe_tau,bind_tau]; rfl
  | vis => rw [observe_vis,bind_vis]; rfl

theorem bind_trigger {X : Type u} (e : E X) (k : X → itree E S) :
    bind (trigger e) k = Vis e k := by
  unfold trigger
  rw [bind_vis]
  simp only [bind_ret_l]

@[rocq_alias ITree.Eq.Eqit.eqit_bind']
theorem eqit_bind' {U : Type w} {V : Type t} {UU : U → V → Prop}
    {k : R → itree E U} {l : S → itree E V} (h : eqit RR a b x y)
    (hk : ∀ r s, RR r s → eqit UU a b (k r) (l s)) :
    eqit UU a b (bind x k) (bind y l) := by
  refine eqit_coind (fun u v => ∃ x y, eqit RR a b x y ∧
    u = bind x k ∧ v = bind y l) ?_ ⟨_,_,h,rfl,rfl⟩
  rintro _ _ ⟨x,y,h,rfl,rfl⟩
  have hh := eqit.unfold.mp h
  rw [← go_observe x,← go_observe y]
  generalize observe x = p, observe y = q at hh ⊢
  induction hh with
  | EqRet h =>
    rw [bind_ret_l,bind_ret_l]
    exact eqit_body_mono (eqit.unfold.mp (hk _ _ h)) (fun _ _ => Or.inr)
  | EqTau h =>
    rw [bind_tau,bind_tau,observe_tau,observe_tau]
    exact .EqTau (.inl ⟨_,_,h,rfl,rfl⟩)
  | EqVis h =>
    rw [bind_vis,bind_vis,observe_vis,observe_vis]
    exact .EqVis (fun i => .inl ⟨_,_,h i,rfl,rfl⟩)
  | EqTauL ha _ ih =>
    rw [bind_tau,observe_tau]
    rw [go_observe] at ih
    exact .EqTauL ha ih
  | EqTauR hb _ ih =>
    rw [bind_tau,observe_tau]
    rw [go_observe] at ih
    exact .EqTauR hb ih

@[rocq_alias ITree.Eq.Eqit.eqit_bind]
theorem eqit_bind {t : itree E R} {k l : R → itree E S}
    (h : eqit Eq a b x t) (hk : ∀ r, eqit Eq a b (k r) (l r)) :
    eqit Eq a b (bind x k) (bind t l) :=
  eqit_bind' h (fun r _ he => he ▸ hk r)

/-- Closure for strong coinduction up to a common prefix and guarded subtrees. -/
inductive EqClosure (C : TreeRel E R R) : TreeRel E R R where
  | base {x y : itree E R} (h : C x y) : EqClosure C x y
  | refl (x : itree E R) : EqClosure C x x
  | tau {x y : itree E R} (h : EqClosure C x y) : EqClosure C (Tau x) (Tau y)
  | vis {X : Type u} {e : E X} {k l : X → itree E R} (h : ∀ i, EqClosure C (k i) (l i)) :
      EqClosure C (Vis e k) (Vis e l)
  | bind {X : Type u} (t : itree E X) {k l : X → itree E R}
      (h : ∀ i, EqClosure C (k i) (l i)) : EqClosure C (bind t k) (bind t l)

theorem EqClosure.step {C : TreeRel E R R}
    (step : ∀ x y, C x y → Step (EqClosure C) x y)
    {x y} (h : EqClosure C x y) : Step (EqClosure C) x y := by
  induction h with
  | base h => exact step _ _ h
  | refl x =>
    cases x using treeCases with
    | ret => exact .ret _
    | tau => exact .tau (.refl _)
    | vis => exact .vis fun _ => .refl _
  | tau h => exact .tau h
  | vis h => exact .vis h
  | bind t h ih =>
    cases t using treeCases with
    | ret => rw [bind_ret_l,bind_ret_l]; exact ih _
    | tau => rw [bind_tau,bind_tau]; exact .tau (.bind _ h)
    | vis => rw [bind_vis,bind_vis]; exact .vis (fun _ => .bind _ h)

theorem coind_bind (C : TreeRel E R R)
    (step : ∀ x y, C x y → Step (EqClosure C) x y)
    {x y} (h : C x y) : x = y := by
  refine itree_coind (EqClosure C) ?_ (.base h)
  intro t u ht
  cases EqClosure.step step ht with
  | ret => exact .inl ⟨_,rfl,rfl⟩
  | tau h => exact .inr (.inl ⟨_,_,rfl,rfl,h⟩)
  | vis h => exact .inr (.inr ⟨_,_,_,_,rfl,rfl,h⟩)

end DimSum.ITree
