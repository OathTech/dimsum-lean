/-
DimSum, dimsum/lrefines.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Module

/-! Linear traces with silent steps and arbitrary predicates of successors. -/

@[expose] public section

namespace DimSum

universe s e
variable {EV : Type e}

@[rocq_alias dimsum.core.lrefines.lhas_trace]
inductive lhas_trace (m : ModTrans EV) : m.m_state → List EV → (m.m_state → Prop) → Prop where
  | LTraceEnd {σ} {P : m.m_state → Prop} : P σ → lhas_trace m σ [] P
  | LTraceStep {σ Q P κ xs ys} :
      m.m_step σ κ Q →
      (∀ y, Q y → lhas_trace m y xs P) →
      ys = κ.toList ++ xs →
      lhas_trace m σ ys P

attribute [rocq_alias dimsum.core.lrefines.LTraceEnd] lhas_trace.LTraceEnd
attribute [rocq_alias dimsum.core.lrefines.LTraceStep] lhas_trace.LTraceStep
export lhas_trace (LTraceEnd LTraceStep)

scoped notation:70 σ:71 " ~{" m ", " xs "}~>ₗ " P:71 => lhas_trace m σ xs P
scoped notation:70 σ:71 " ~{" m ", " xs "}~>ₗ " "-" => lhas_trace m σ xs (fun _ => True)

/-- A nonempty trace must start with a step, which can be silent. The
same suffix must be possible from every permitted successor. -/
theorem lhas_trace_cons_iff {m : ModTrans EV} {σ : m.m_state} {P : m.m_state → Prop}
    {e : EV} {xs : List EV} :
    σ ~{m,e :: xs}~>ₗ P ↔
      ∃ κ Q ys, m.m_step σ κ Q ∧ e :: xs = κ.toList ++ ys ∧ ∀ y, Q y → y ~{m,ys}~>ₗ P := by
  constructor
  · intro ht
    cases ht with
    | LTraceStep hs hn he => exact ⟨_,_,_,hs,he,hn⟩
  · rintro ⟨_,_,_,hs,he,hn⟩
    exact LTraceStep hs hn he

@[rocq_alias dimsum.core.lrefines.lrefines]
structure lrefines (mimpl mspec : Module EV) : Prop where
  lref_subset (xs : List EV) :
    mimpl.m_init ~{mimpl.m_trans, xs}~>ₗ - → mspec.m_init ~{mspec.m_trans, xs}~>ₗ -

attribute [rocq_alias dimsum.core.lrefines.Build_lrefines] lrefines.mk
attribute [rocq_alias dimsum.core.lrefines.lref_subset] lrefines.lref_subset
export lrefines (lref_subset)

@[rocq_alias dimsum.core.lrefines.lrefines_preorder]
instance lrefines_preorder (EV : Type e) : @Std.IsPreorder (Module.{s,e} EV) ⟨lrefines⟩ :=
  @Std.IsPreorder.mk (Module.{s,e} EV) ⟨lrefines⟩ (fun _ => ⟨fun _ => id⟩)
    (fun _ _ _ h g => ⟨fun _ ht => g.lref_subset _ (h.lref_subset _ ht)⟩)

instance : Std.Refl (α := Module EV) lrefines := ⟨(lrefines_preorder EV).le_refl⟩
instance : Trans (α := Module EV) lrefines lrefines lrefines :=
  ⟨(lrefines_preorder EV).le_trans _ _ _⟩

theorem lrefines.refl (m : Module EV) : lrefines m m := Std.Refl.refl _
theorem lrefines.trans {m₁ m₂ m₃ : Module.{s,e} EV} (h : lrefines m₁ m₂) (g : lrefines m₂ m₃) :
    lrefines m₁ m₃ := Trans.trans h g

end DimSum
