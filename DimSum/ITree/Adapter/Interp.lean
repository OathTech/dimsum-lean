/-
InteractionTrees 5.2.1, Indexed.Sum, Core.Subevent, Interp.Interp and Interp.Recursion.
Copyright (c) 2018 DeepSpec. See third_party/itree/LICENSE.
-/
module

public import DimSum.ITree.Adapter.Eqit

/-! Indexed handlers, event translation, interpretation and recursive calls. -/

@[expose] public section

namespace DimSum.ITree

universe u v r w s t
variable {E : Type u → Type v} {R : Type r} {S : Type s} {T : Type t}
variable {F : Type u → Type w} {G : Type u → Type t}

abbrev Handler (E : Type u → Type v) (F : Type u → Type w) := ∀ X, E X → F X

scoped infixr:30 " ~>₁ " => Handler

@[rocq_alias ITree.Indexed.Sum.sum1]
inductive sum1 (E : Type u → Type v) (F : Type u → Type w) (X : Type u) where
  | inl1 (e : E X)
  | inr1 (e : F X)

export sum1 (inl1 inr1)
scoped infixr:55 " +' " => sum1

def case_ (f : E ~>₁ G) (g : F ~>₁ G) : E +' F ~>₁ G
  | X, .inl1 e => f X e
  | X, .inr1 e => g X e

@[rocq_alias ITree.Basics.CategoryOps.ReSum]
class ReSum (E : Type u → Type v) (F : Type u → Type w) where
  resum : E ~>₁ F

scoped infix:50 " -< " => ReSum

@[rocq_alias ITree.Core.Subevent.subevent]
abbrev subevent [h : E -< F] : E ~>₁ F := h.resum

instance (priority := 1100) ReSum_id : E -< E := ⟨fun _ e => e⟩

instance (priority := 1030) ReSum_sum [E -< G] [F -< G] : (E +' F) -< G :=
  ⟨case_ subevent subevent⟩

instance (priority := 1020) ReSum_inl [E -< F] : E -< (F +' G) :=
  ⟨fun X e => inl1 (subevent X e)⟩

instance (priority := 1010) ReSum_inr [E -< G] : E -< (F +' G) :=
  ⟨fun X e => inr1 (subevent X e)⟩

abbrev send [E -< F] {X : Type u} (e : E X) : itree F X := trigger (subevent X e)

@[rocq_alias ITree.Interp.Interp.translateF]
def translateF (h : E ~>₁ F) (rec : itree E R → itree F R) : itree' E R → itree F R
  | RetF x => Ret x
  | TauF t => Tau (rec t)
  | VisF e k => Vis (h _ e) (fun x => rec (k x))

def translateStep (h : E ~>₁ F) (t : itree E R) : ITreeF F R (itree E R) :=
  match observe t with
  | RetF x => RetF x
  | TauF t => TauF t
  | VisF e k => VisF (h _ e) k

@[rocq_alias ITree.Interp.Interp.translate]
def translate (h : E ~>₁ F) : itree E R → itree F R := coiter (translateStep h)

theorem unfold_translate (h : E ~>₁ F) (t : itree E R) :
    translate h t = translateF h (translate h) (observe t) := by
  rw [translate,coiter_eq]
  unfold translateStep
  cases observe t <;> rfl

theorem translate_ret (h : E ~>₁ F) (x : R) : translate h (Ret x) = Ret x := by
  rw [unfold_translate,observe_ret]
  rfl

theorem translate_tau (h : E ~>₁ F) (t : itree E R) :
    translate h (Tau t) = Tau (translate h t) := by
  rw [unfold_translate,observe_tau]
  rfl

theorem translate_vis {X : Type u} (h : E ~>₁ F) (e : E X) (k : X → itree E R) :
    translate h (Vis e k) = Vis (h _ e) (fun i => translate h (k i)) := by
  rw [unfold_translate,observe_vis]
  rfl

theorem translate_bind (h : E ~>₁ F) (t : itree E R) (k : R → itree E S) :
    translate h (bind t k) = bind (translate h t) (fun x => translate h (k x)) := by
  refine coind_eq (fun a b => ∃ t, a = translate h (bind t k) ∧
    b = bind (translate h t) (fun x => translate h (k x))) ?_ ⟨t,rfl,rfl⟩
  rintro _ _ ⟨t,rfl,rfl⟩
  cases t using treeCases with
  | ret => rw [bind_ret_l,translate_ret,bind_ret_l]; exact .inr rfl
  | tau =>
    rw [bind_tau,translate_tau,translate_tau,bind_tau]
    exact .inl (.tau (.inl ⟨_,rfl,rfl⟩))
  | vis =>
    rw [bind_vis,translate_vis,translate_vis,bind_vis]
    exact .inl (.vis (fun _ => .inl ⟨_,rfl,rfl⟩))

def interpStep (h : E ~>₁ itree F) (t : itree E R) : itree F (itree E R ⊕ R) :=
  match observe t with
  | RetF r => Ret (.inr r)
  | TauF t => Ret (.inl t)
  | VisF e k => map (fun x => .inl (k x)) (h _ e)

@[rocq_alias ITree.Interp.Interp.interp]
def interp (h : E ~>₁ itree F) : itree E R → itree F R := iter (interpStep h)

def _interp (h : E ~>₁ itree F) : itree' E R → itree F R
  | RetF r => Ret r
  | TauF t => Tau (interp h t)
  | VisF e k => bind (h _ e) (fun x => Tau (interp h (k x)))

theorem unfold_interp (h : E ~>₁ itree F) (t : itree E R) :
    interp h t = _interp h (observe t) := by
  rw [interp,unfold_iter]
  unfold interpStep
  cases observe t with
  | RetF => rw [bind_ret_l]; rfl
  | TauF => rw [bind_ret_l]; rfl
  | VisF => unfold map; rw [bind_bind]; simp only [bind_ret_l]; rfl

theorem interp_ret (h : E ~>₁ itree F) (x : R) : interp h (Ret x) = Ret x := by
  rw [unfold_interp,observe_ret]
  rfl

theorem interp_tau (h : E ~>₁ itree F) (t : itree E R) :
    interp h (Tau t) = Tau (interp h t) := by
  rw [unfold_interp,observe_tau]
  rfl

theorem interp_vis {X : Type u} (h : E ~>₁ itree F) (e : E X) (k : X → itree E R) :
    interp h (Vis e k) = bind (h _ e) (fun i => Tau (interp h (k i))) := by
  rw [unfold_interp,observe_vis]
  rfl

theorem Step.bind_tau_prefix {C : TreeRel E R R} {X : Type u} (t : itree E X)
    {k l : X → itree E R} (h : ∀ i, C (k i) (l i)) :
    Step (EqClosure C) (bind t (fun x => Tau (k x))) (bind t (fun x => Tau (l x))) := by
  cases t using treeCases with
  | ret => rw [bind_ret_l,bind_ret_l]; exact .tau (.base (h _))
  | tau =>
    rw [bind_tau,bind_tau]
    exact .tau (.bind _ (fun _ => .tau (.base (h _))))
  | vis =>
    rw [bind_vis,bind_vis]
    exact .vis (fun _ => .bind _ (fun _ => .tau (.base (h _))))

theorem interp_bind (h : E ~>₁ itree F) (t : itree E R) (k : R → itree E S) :
    interp h (bind t k) = bind (interp h t) (fun x => interp h (k x)) := by
  refine coind_bind (fun a b => ∃ t, a = interp h (bind t k) ∧
    b = bind (interp h t) (fun x => interp h (k x))) ?_ ⟨t,rfl,rfl⟩
  rintro _ _ ⟨t,rfl,rfl⟩
  cases t using treeCases with
  | ret =>
    rw [bind_ret_l,interp_ret,bind_ret_l]
    cases interp h (k _) using treeCases with
    | ret => exact .ret _
    | tau => exact .tau (.refl _)
    | vis => exact .vis (fun _ => .refl _)
  | tau =>
    rw [bind_tau,interp_tau,interp_tau,bind_tau]
    exact .tau (.base ⟨_,rfl,rfl⟩)
  | vis =>
    rw [bind_vis,interp_vis,interp_vis,bind_bind]
    simp only [bind_tau]
    exact .bind_tau_prefix _ (fun _ => ⟨_,rfl,rfl⟩)

@[rocq_alias ITree.Interp.InterpFacts.interp_translate]
theorem interp_translate (f : E ~>₁ F) (g : F ~>₁ itree G) (t : itree E R) :
    interp g (translate f t) ≅ interp (fun _ e => g _ (f _ e)) t := by
  apply eq_itree_iff.mpr
  refine coind_bind (fun a b => ∃ t, a = interp g (translate f t) ∧
    b = interp (fun _ e => g _ (f _ e)) t) ?_ ⟨t,rfl,rfl⟩
  rintro _ _ ⟨t,rfl,rfl⟩
  cases t using treeCases with
  | ret => rw [translate_ret,interp_ret,interp_ret]; exact .ret _
  | tau =>
    rw [translate_tau,interp_tau,interp_tau]
    exact .tau (.base ⟨_,rfl,rfl⟩)
  | vis =>
    rw [translate_vis,interp_vis,interp_vis]
    exact .bind_tau_prefix _ (fun _ => ⟨_,rfl,rfl⟩)

def trigger_h : E ~>₁ itree E := fun _ e => trigger e

theorem interp_id_h (t : itree E R) : interp trigger_h t ≳ t := by
  let C : TreeRel E R R := fun a b => a = interp trigger_h b ∨ a = Tau (interp trigger_h b)
  have hs : ∀ t, eqitF Eq true false id C (observe (interp trigger_h t)) (observe t) := by
    intro t
    cases t using treeCases with
    | ret => rw [interp_ret,observe_ret]; exact .EqRet rfl
    | tau => rw [interp_tau,observe_tau,observe_tau]; exact .EqTau (.inl rfl)
    | vis =>
      rw [interp_vis,trigger_h,bind_trigger,observe_vis,observe_vis]
      exact .EqVis (fun i => .inr rfl)
  refine eqit.coinduct _ _ _ C ?_ _ _ (.inl rfl)
  rintro a b (rfl|rfl)
  · exact hs _
  · rw [observe_tau]; exact .EqTauL rfl (hs _)

theorem eq_itree_interp {h g : E ~>₁ itree F} {t t' : itree E R}
    (he : ∀ X e, h X e ≅ g X e) (ht : t ≅ t') : interp h t ≅ interp g t' := by
  have hg : h = g := funext fun X => funext fun e => eq_itree_eq (he X e)
  rw [hg,eq_itree_eq ht]
  exact eqit_refl _

@[rocq_alias ITree.Interp.Recursion.callE]
inductive callE (A : Type r) (B : Type u) : Type u → Type (max r u) where
  | Call (a : A) : callE A B B

export callE (Call)

variable {A : Type r} {B : Type u}

@[rocq_alias ITree.Interp.Recursion.unCall]
def unCall {X : Type u} : callE A B X → A
  | Call a => a

@[rocq_alias ITree.Interp.Recursion.calling]
def calling (f : A → F B) : callE A B ~>₁ F
  | _, Call a => f a

@[rocq_alias ITree.Interp.Recursion.calling']
def calling' (f : A → itree E B) : callE A B ~>₁ itree E := calling f

@[rocq_alias ITree.Interp.Recursion.call]
def call (a : A) : itree (callE A B +' E) B := trigger (inl1 (Call a))

end DimSum.ITree
