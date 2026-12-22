/-
DimSum, dimsum/srefines.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Module

/-! Refinement by sets of sets of finite event lists. -/

@[expose] public section

namespace DimSum

universe s e

@[rocq_alias dimsum.core.srefines.event]
inductive Event (EV : Type e) where
  | Nb
  | Ub
  | Vis (e : EV)

attribute [rocq_alias dimsum.core.srefines.Nb] Event.Nb
attribute [rocq_alias dimsum.core.srefines.Ub] Event.Ub
attribute [rocq_alias dimsum.core.srefines.Vis] Event.Vis
export Event (Nb Ub Vis)

variable {EV : Type e}

@[rocq_alias dimsum.core.srefines.shas_trace]
inductive shas_trace (m : ModTrans EV) :
    m.m_state → (List (Event EV) → Prop) → (m.m_state → Prop) → Prop where
  | STraceEnd {σ} {K : List (Event EV) → Prop} {P : m.m_state → Prop} :
      P σ → K [] ∧ K [Nb] → shas_trace m σ K P
  | STraceStep {σ} {K : List (Event EV) → Prop} {Q P κ} :
      m.m_step σ κ Q →
      (∀ y, Q y → shas_trace m y (fun xs => K ((Vis <$> κ).toList ++ xs)) P) →
      K [] ∧ K (Vis <$> κ).toList → shas_trace m σ K P

attribute [rocq_alias dimsum.core.srefines.STraceEnd] shas_trace.STraceEnd
attribute [rocq_alias dimsum.core.srefines.STraceStep] shas_trace.STraceStep
export shas_trace (STraceEnd STraceStep)

scoped notation:40 σ:41 " ~{" m ", " K "}~>ₛ " P:41 => shas_trace m σ K P

@[rocq_alias dimsum.core.srefines.shas_trace_proper]
theorem shas_trace_proper (m : ModTrans EV) (σ σ' : m.m_state) (hσ : σ = σ')
    (K L : List (Event EV) → Prop) (hk : ∀ xs, K xs → L xs)
    (P Q : m.m_state → Prop) (hp : ∀ s, P s → Q s) :
    σ ~{m, K}~>ₛ P → σ' ~{m, L}~>ₛ Q := by
  subst σ'
  intro ht
  induction ht generalizing L Q with
  | STraceEnd h he => exact STraceEnd (hp _ h) ⟨hk _ he.1,hk _ he.2⟩
  | STraceStep hs _ he ih =>
    exact STraceStep hs (fun y hy => ih y hy _ (fun _ => hk _) Q hp)
      ⟨hk _ he.1,hk _ he.2⟩

@[rocq_alias dimsum.core.srefines.shas_trace_mono]
theorem shas_trace_mono {m : ModTrans EV} (K' : List (Event EV) → Prop) (P' : m.m_state → Prop)
    (K : List (Event EV) → Prop) (P : m.m_state → Prop) (σ : m.m_state) :
    σ ~{m, K'}~>ₛ P' → (∀ xs, K' xs → K xs) → (∀ s, P' s → P s) → σ ~{m, K}~>ₛ P :=
  fun ht hk hp => shas_trace_proper m σ σ rfl K' K hk P' P hp ht

@[rocq_alias dimsum.core.srefines.shas_trace_exists]
theorem shas_trace_exists {A : Type _} {m : ModTrans EV} (K : A → List (Event EV) → Prop)
    (P : m.m_state → Prop) (σ : m.m_state) :
    (∃ x, σ ~{m, K x}~>ₛ P) → σ ~{m, fun xs => ∃ x, K x xs}~>ₛ P :=
  fun ⟨x,h⟩ => shas_trace_mono _ _ _ _ _ h (fun _ hx => ⟨x,hx⟩) fun _ => id

@[rocq_alias dimsum.core.srefines.shas_trace_or]
theorem shas_trace_or {m : ModTrans EV} (K L : List (Event EV) → Prop)
    (P : m.m_state → Prop) (σ : m.m_state) :
    (σ ~{m, K}~>ₛ P ∨ σ ~{m, L}~>ₛ P) → σ ~{m, fun xs => K xs ∨ L xs}~>ₛ P := by
  rintro (h | h)
  · exact shas_trace_mono _ _ _ _ _ h (fun _ => Or.inl) fun _ => id
  · exact shas_trace_mono _ _ _ _ _ h (fun _ => Or.inr) fun _ => id

@[rocq_alias dimsum.core.srefines.shas_trace_forall_inv]
theorem shas_trace_forall_inv {A : Type _} {m : ModTrans EV} (K : A → List (Event EV) → Prop)
    (P : m.m_state → Prop) (σ : m.m_state) :
    σ ~{m, fun xs => ∀ x, K x xs}~>ₛ P → ∀ x, σ ~{m, K x}~>ₛ P :=
  fun h x => shas_trace_mono _ _ _ _ _ h (fun _ hx => hx x) fun _ => id

@[rocq_alias dimsum.core.srefines.srefines]
structure srefines (mimpl mspec : Module EV) : Prop where
  sref_subset (K : List (Event EV) → Prop) :
    mimpl.m_init ~{mimpl.m_trans, K}~>ₛ (fun _ => True) →
    mspec.m_init ~{mspec.m_trans, K}~>ₛ (fun _ => True)

attribute [rocq_alias dimsum.core.srefines.Build_srefines] srefines.mk
attribute [rocq_alias dimsum.core.srefines.sref_subset] srefines.sref_subset
export srefines (sref_subset)

@[rocq_alias dimsum.core.srefines.srefines_equiv]
def srefines_equiv (m₁ m₂ : Module EV) : Prop := srefines m₁ m₂ ∧ srefines m₂ m₁

@[rocq_alias dimsum.core.srefines.srefines_equiv_equiv]
theorem srefines_equiv_equiv (m₁ m₂ : Module EV) :
    (∀ K, m₁.m_init ~{m₁.m_trans, K}~>ₛ (fun _ => True) ↔
      m₂.m_init ~{m₂.m_trans, K}~>ₛ (fun _ => True)) →
    srefines_equiv m₁ m₂ :=
  fun h => ⟨⟨fun K => (h K).mp⟩,⟨fun K => (h K).mpr⟩⟩

@[rocq_alias dimsum.core.srefines.ssafe]
def ssafe (m : Module EV) (P : (List (Event EV) → Prop) → Prop) :=
  ∀ K, m.m_init ~{m.m_trans, K}~>ₛ (fun _ => True) → P K

@[rocq_alias dimsum.core.srefines.srefines_preserves_safe]
theorem srefines_preserves_safe (EV : Type e) (mspec mimpl : Module EV)
    (P : (List (Event EV) → Prop) → Prop) :
    ssafe mspec P → srefines mimpl mspec → ssafe mimpl P :=
  fun hsafe h K hk => hsafe K (h.sref_subset K hk)

@[rocq_alias dimsum.core.srefines.srefines_preorder]
instance srefines_preorder (EV : Type e) : @Std.IsPreorder (Module.{s,e} EV) ⟨srefines⟩ :=
  @Std.IsPreorder.mk (Module.{s,e} EV) ⟨srefines⟩ (fun _ => ⟨fun _ => id⟩)
    (fun _ _ _ h g => ⟨fun K ht => g.sref_subset K (h.sref_subset K ht)⟩)

instance : Std.Refl (α := Module EV) srefines := ⟨(srefines_preorder EV).le_refl⟩
instance : Trans (α := Module EV) srefines srefines srefines :=
  ⟨(srefines_preorder EV).le_trans _ _ _⟩

theorem srefines.refl (m : Module EV) : srefines m m := Std.Refl.refl _
theorem srefines.trans {m₁ m₂ m₃ : Module.{s,e} EV} (h : srefines m₁ m₂) (g : srefines m₂ m₃) :
    srefines m₁ m₃ := Trans.trans h g

end DimSum
