/-
DimSum, dimsum/trefines.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Module
public import DimSum.Ordinal
import DimSum.Axioms

/-! Tree traces, refinement and step relations. -/

@[expose] public section

namespace DimSum

universe s e

/-! ## Tree traces and subtrace (10–196) -/

@[rocq_alias dimsum.core.trefines.trace]
inductive Trace (EV : TypeEvent.{e}) : Type (max (s+1) e) where
  | tnil
  | tcons (κ : EV) (κs : Trace EV)
  | tex (T : Type s) (f : T → Trace EV)
  | tall (T : Type s) (f : T → Trace EV)

attribute [rocq_alias dimsum.core.trefines.tnil] Trace.tnil
attribute [rocq_alias dimsum.core.trefines.tcons] Trace.tcons
attribute [rocq_alias dimsum.core.trefines.tex] Trace.tex
attribute [rocq_alias dimsum.core.trefines.tall] Trace.tall
export Trace (tnil tcons tex tall)

variable {EV : Type e}

@[rocq_alias dimsum.core.trefines.tapp]
def tapp : Trace.{s,e} EV → Trace.{s,e} EV → Trace.{s,e} EV
  | tnil, ys => ys
  | tcons κ xs, ys => tcons κ (tapp xs ys)
  | tex T f, ys => tex T (fun i => tapp (f i) ys)
  | tall T f, ys => tall T (fun i => tapp (f i) ys)

@[rocq_alias dimsum.core.trefines.option_trace]
def option_trace (κ : Option EV) : Trace.{s,e} EV :=
  match κ with
  | some k => tcons k tnil
  | none => tnil

@[rocq_alias dimsum.core.trefines.subtrace]
inductive subtrace : Trace.{s,e} EV → Trace.{s,e} EV → Prop where
  | nil : subtrace tnil tnil
  | cons {κ xs ys} : subtrace xs ys → subtrace (tcons κ xs) (tcons κ ys)
  | ex_l {T f ys} : (∀ x, subtrace (f x) ys) → subtrace (tex T f) ys
  | all_r {T f xs} : (∀ x, subtrace xs (f x)) → subtrace xs (tall T f)
  | ex_r {T f} (x : T) {xs} : subtrace xs (f x) → subtrace xs (tex T f)
  | all_l {T f} (x : T) {ys} : subtrace (f x) ys → subtrace (tall T f) ys

attribute [rocq_alias dimsum.core.trefines.subtrace_nil] subtrace.nil
attribute [rocq_alias dimsum.core.trefines.subtrace_cons] subtrace.cons
attribute [rocq_alias dimsum.core.trefines.subtrace_ex_l] subtrace.ex_l
attribute [rocq_alias dimsum.core.trefines.subtrace_all_r] subtrace.all_r
attribute [rocq_alias dimsum.core.trefines.subtrace_ex_r] subtrace.ex_r
attribute [rocq_alias dimsum.core.trefines.subtrace_all_l] subtrace.all_l

@[rocq_alias dimsum.core.trefines.trace_subseteq]
instance trace_subseteq (EV : Type e) : HasSubset (Trace.{s,e} EV) := ⟨subtrace⟩

@[rocq_alias dimsum.core.trefines.trace_equiv]
instance trace_equiv (EV : Type e) : HasEquiv (Trace.{s,e} EV) := ⟨fun x y => x ⊆ y ∧ y ⊆ x⟩

theorem subtrace.refl (xs : Trace EV) : xs ⊆ xs := by
  induction xs with
  | tnil => exact .nil
  | tcons _ _ ih => exact .cons ih
  | tex _ _ ih => exact .ex_l fun i => .ex_r i (ih i)
  | tall _ _ ih => exact .all_r fun i => .all_l i (ih i)

theorem subtrace.trans {xs ys zs : Trace EV} (h : xs ⊆ ys) (g : ys ⊆ zs) : xs ⊆ zs := by
  induction h generalizing zs with
  | nil => exact g
  | cons _ ih =>
    induction zs with
    | tnil => cases g
    | tcons _ _ _ => cases g with | cons h => exact .cons (ih h)
    | tex _ _ iz => cases g with | ex_r i h => exact .ex_r i (iz i h)
    | tall _ _ iz => cases g with | all_r h => exact .all_r fun i => iz i (h i)
  | ex_l _ ih => exact .ex_l fun i => ih i g
  | all_r _ ih =>
    induction zs with
    | tnil => cases g with | all_l i h => exact ih i h
    | tcons _ _ _ => cases g with | all_l i h => exact ih i h
    | tex _ _ iz =>
      cases g with
      | ex_r i h => exact .ex_r i (iz i h)
      | all_l i h => exact ih i h
    | tall _ _ iz =>
      cases g with
      | all_r h => exact .all_r fun i => iz i (h i)
      | all_l i h => exact ih i h
  | ex_r i _ ih =>
    induction zs with
    | tnil => cases g with | ex_l h => exact ih (h i)
    | tcons _ _ _ => cases g with | ex_l h => exact ih (h i)
    | tex _ _ iz =>
      cases g with
      | ex_l h => exact ih (h i)
      | ex_r j h => exact .ex_r j (iz j h)
    | tall _ _ iz =>
      cases g with
      | ex_l h => exact ih (h i)
      | all_r h => exact .all_r fun j => iz j (h j)
  | all_l i _ ih => exact .all_l i (ih g)

instance : LE (Trace EV) := ⟨subtrace⟩

@[rocq_alias dimsum.core.trefines.subtrace_preorder]
instance subtrace_preorder (EV : Type e) : Std.IsPreorder (Trace.{s,e} EV) where
  le_refl := subtrace.refl
  le_trans _ _ _ := subtrace.trans

instance : Std.Refl (α := Trace EV) (· ⊆ ·) := ⟨subtrace.refl⟩
instance : Trans (α := Trace EV) (· ⊆ ·) (· ⊆ ·) (· ⊆ ·) := ⟨subtrace.trans⟩

@[rocq_alias dimsum.core.trefines.equiv_trace_equiv]
theorem equiv_trace_equiv (EV : Type e) : Equivalence (α := Trace.{s,e} EV) (· ≈ ·) where
  refl t := ⟨subtrace.refl t,subtrace.refl t⟩
  symm h := ⟨h.2,h.1⟩
  trans h g := ⟨subtrace.trans h.1 g.1,subtrace.trans g.2 h.2⟩

@[rocq_alias dimsum.core.trefines.tall_mono]
theorem tall_mono (T : Type s) (f₁ f₂ : T → Trace.{s,e} EV) :
    (∀ x, f₁ x ⊆ f₂ x) → tall T f₁ ⊆ tall T f₂ :=
  fun h => .all_r fun i => .all_l i (h i)

@[rocq_alias dimsum.core.trefines.tex_mono]
theorem tex_mono (T : Type s) (f₁ f₂ : T → Trace.{s,e} EV) :
    (∀ x, f₁ x ⊆ f₂ x) → tex T f₁ ⊆ tex T f₂ :=
  fun h => .ex_l fun i => .ex_r i (h i)

@[rocq_alias dimsum.core.trefines.subtrace_nil_ex_inv]
theorem subtrace_nil_ex_inv (EV : Type e) (T : Type s) (f : T → Trace.{s,e} EV) :
    tnil ⊆ tex T f → ∃ x, tnil ⊆ f x := by
  intro h
  cases h with | ex_r i g => exact ⟨i,g⟩

@[rocq_alias dimsum.core.trefines.subtrace_cons_ex_inv]
theorem subtrace_cons_ex_inv (κ : EV) (xs : Trace.{s,e} EV) (T : Type s)
    (f : T → Trace.{s,e} EV) : tcons κ xs ⊆ tex T f → ∃ x, tcons κ xs ⊆ f x := by
  intro h
  cases h with | ex_r i g => exact ⟨i,g⟩

@[rocq_alias dimsum.core.trefines.subtrace_all_nil_inv]
theorem subtrace_all_nil_inv (EV : Type e) (T : Type s) (f : T → Trace.{s,e} EV) :
    tall T f ⊆ tnil → ∃ x, f x ⊆ tnil := by
  intro h
  cases h with | all_l i g => exact ⟨i,g⟩

@[rocq_alias dimsum.core.trefines.subtrace_all_cons_inv]
theorem subtrace_all_cons_inv (κ : EV) (xs : Trace.{s,e} EV) (T : Type s)
    (f : T → Trace.{s,e} EV) : tall T f ⊆ tcons κ xs → ∃ x, f x ⊆ tcons κ xs := by
  intro h
  cases h with | all_l i g => exact ⟨i,g⟩

@[rocq_alias dimsum.core.trefines.tapp_assoc]
theorem tapp_assoc (x y z : Trace EV) : tapp x (tapp y z) = tapp (tapp x y) z := by
  induction x with
  | tnil => rfl
  | tcons k _ ih => exact congrArg (tcons k) ih
  | tex T _ ih => exact congrArg (tex T) (AxFunctionalExtensionality _ _ ih)
  | tall T _ ih => exact congrArg (tall T) (AxFunctionalExtensionality _ _ ih)

instance : Std.Associative (α := Trace EV) tapp := ⟨fun x y z => (tapp_assoc x y z).symm⟩

@[rocq_alias dimsum.core.trefines.tapp_mono]
theorem tapp_mono (xs xs' ys ys' : Trace EV) :
    xs ⊆ xs' → ys ⊆ ys' → tapp xs ys ⊆ tapp xs' ys' := by
  intro h
  induction h generalizing ys ys' with
  | nil => exact id
  | cons _ ih => exact fun g => .cons (ih _ _ g)
  | ex_l _ ih => exact fun g => .ex_l fun i => ih i _ _ g
  | all_r _ ih => exact fun g => .all_r fun i => ih i _ _ g
  | ex_r i _ ih => exact fun g => .ex_r i (ih _ _ g)
  | all_l i _ ih => exact fun g => .all_l i (ih _ _ g)

@[rocq_alias dimsum.core.trefines.tapp_proper]
theorem tapp_proper (x y : Trace EV) (h : x ⊆ y) (x' y' : Trace EV) (g : x' ⊆ y') :
    tapp x x' ⊆ tapp y y' := tapp_mono x y x' y' h g

@[rocq_alias dimsum.core.trefines.tapp_proper_flip]
theorem tapp_proper_flip (x y : Trace EV) (h : y ⊆ x) (x' y' : Trace EV) (g : y' ⊆ x') :
    tapp y y' ⊆ tapp x x' := tapp_mono y x y' x' h g

@[rocq_alias dimsum.core.trefines.tapp_tnil_r]
theorem tapp_tnil_r (xs : Trace EV) : tapp xs tnil = xs := by
  induction xs with
  | tnil => rfl
  | tcons k _ ih => exact congrArg (tcons k) ih
  | tex T _ ih => exact congrArg (tex T) (AxFunctionalExtensionality _ _ ih)
  | tall T _ ih => exact congrArg (tall T) (AxFunctionalExtensionality _ _ ih)

@[rocq_alias dimsum.core.trefines.tub]
def tub : Trace.{s,e} EV := tex PEmpty PEmpty.elim

@[rocq_alias dimsum.core.trefines.tnb]
def tnb : Trace.{s,e} EV := tall PEmpty PEmpty.elim

@[rocq_alias dimsum.core.trefines.tub_sub]
theorem tub_sub (xs : Trace EV) : tub ⊆ xs := .ex_l fun i => nomatch i

@[rocq_alias dimsum.core.trefines.tnb_sub]
theorem tnb_sub (xs : Trace EV) : xs ⊆ tnb := .all_r fun i => nomatch i

@[rocq_alias dimsum.core.trefines.tex_unit]
theorem tex_unit (EV : Type e) (f : PUnit.{s+1} → Trace.{s,e} EV) :
    tex PUnit f ≈ f PUnit.unit :=
  And.intro (.ex_l fun | .unit => subtrace.refl _) (.ex_r .unit (subtrace.refl _))

@[rocq_alias dimsum.core.trefines.option_prefix_option_trace]
theorem option_prefix_option_trace {A} (κ₁ κ₂ : Option A) :
    option_prefix κ₁ κ₂ →
    (option_trace κ₂ : Trace.{s,_} A) =
      tapp (option_trace κ₁) (option_trace (option_drop κ₁ κ₂)) := by
  cases κ₁ with
  | none => exact fun _ => rfl
  | some k => intro h; change κ₂ = some k at h; subst κ₂; rfl

/-! ## Elimination of leading universal choices (198–258) -/

@[rocq_alias dimsum.core.trefines.under_tall]
inductive under_tall : Trace.{s,e} EV → (Trace.{s,e} EV → Prop) → Prop where
  | UTEnd {xs} {P : Trace EV → Prop} : P xs → under_tall xs P
  | UTAll {T f xs P} :
      (∀ x, under_tall (f x) P) → tall T f ⊆ xs → under_tall xs P

attribute [rocq_alias dimsum.core.trefines.UTEnd] under_tall.UTEnd
attribute [rocq_alias dimsum.core.trefines.UTAll] under_tall.UTAll
export under_tall (UTEnd UTAll)

@[rocq_alias dimsum.core.trefines.under_tall_mono]
theorem under_tall_mono (xs ys : Trace EV) (P Q : Trace EV → Prop) :
    under_tall xs P → xs ⊆ ys → (∀ x y, x ⊆ y → P x → Q y) → under_tall ys Q := by
  intro h
  induction h generalizing ys with
  | UTEnd hp => exact fun g hq => UTEnd (hq _ _ g hp)
  | UTAll _ he ih =>
    exact fun g hq => UTAll (fun i => ih i _ (subtrace.refl _) hq) (subtrace.trans he g)

@[rocq_alias dimsum.core.trefines.under_tall_mono']
theorem under_tall_mono' (xs : Trace EV) (P Q : Trace EV → Prop) :
    under_tall xs P → (∀ y, P y → Q y) → under_tall xs Q := by
  intro h
  induction h with
  | UTEnd hp => exact fun hq => UTEnd (hq _ hp)
  | UTAll _ he ih => exact fun hq => UTAll (fun i => ih i hq) he

@[rocq_alias dimsum.core.trefines.under_tall_proper]
theorem under_tall_proper (xs ys : Trace EV) (h : xs ⊆ ys) (P Q : Trace EV → Prop)
    (hq : ∀ x y, x ⊆ y → P x → Q y) :
    under_tall xs P → under_tall ys Q :=
  fun hp => under_tall_mono xs ys P Q hp h hq

@[rocq_alias dimsum.core.trefines.under_tall_idemp']
theorem under_tall_idemp' (xs : Trace EV) (P Q : Trace EV → Prop) :
    under_tall xs P → (∀ y, P y → under_tall y Q) → under_tall xs Q := by
  intro h
  induction h with
  | UTEnd hp => exact fun hq => hq _ hp
  | UTAll _ he ih => exact fun hq => UTAll (fun i => ih i hq) he

@[rocq_alias dimsum.core.trefines.under_tall_idemp]
theorem under_tall_idemp (xs : Trace EV) (P : Trace EV → Prop) :
    under_tall xs (fun t => under_tall t P) → under_tall xs P :=
  fun h => under_tall_idemp' _ _ _ h fun _ => id

@[rocq_alias dimsum.core.trefines.subtrace_under_tall]
theorem subtrace_under_tall (xs ys : Trace EV) (P : Trace EV → Prop) :
    under_tall ys P → (∀ y, P y → xs ⊆ y) → xs ⊆ ys := by
  intro h
  induction h with
  | UTEnd hp => exact fun hq => hq _ hp
  | UTAll _ he ih => exact fun hq => subtrace.trans (.all_r fun i => ih i hq) he

/-! ## Trace judgments (260–342) -/

@[rocq_alias dimsum.core.trefines.thas_trace]
inductive thas_trace (m : ModTrans.{s,e} EV) :
    m.m_state → Trace.{s,e} EV → (m.m_state → Prop) → Prop where
  | TTraceEnd {σ} {Pσ : m.m_state → Prop} {xs} :
      Pσ σ → tnil ⊆ xs → thas_trace m σ xs Pσ
  | TTraceStep {σ₁ Pσ₂ Pσ₃ κ xs xs'} :
      m.m_step σ₁ κ Pσ₂ →
      (∀ σ₂, Pσ₂ σ₂ → thas_trace m σ₂ xs' Pσ₃) →
      tapp (option_trace κ) xs' ⊆ xs → thas_trace m σ₁ xs Pσ₃
  | TTraceAll {T f σ xs Pσ} :
      (∀ x, thas_trace m σ (f x) Pσ) → tall T f ⊆ xs → thas_trace m σ xs Pσ

attribute [rocq_alias dimsum.core.trefines.TTraceEnd] thas_trace.TTraceEnd
attribute [rocq_alias dimsum.core.trefines.TTraceStep] thas_trace.TTraceStep
attribute [rocq_alias dimsum.core.trefines.TTraceAll] thas_trace.TTraceAll
export thas_trace (TTraceEnd TTraceStep TTraceAll)

scoped notation:70 σ:71 " ~{" m ", " xs "}~>ₜ " P:71 => thas_trace m σ xs P
scoped notation:70 σ:71 " ~{" m ", " xs "}~>ₜ " "-" => thas_trace m σ xs (fun _ => True)

@[rocq_alias dimsum.core.trefines.thas_trace_simple]
inductive thas_trace_simple (m : ModTrans.{s,e} EV) :
    m.m_state → Trace.{s,e} EV → (m.m_state → Prop) → Prop where
  | TSTraceEnd {σ} {Pσ : m.m_state → Prop} {xs} :
      Pσ σ → tnil ⊆ xs → thas_trace_simple m σ xs Pσ
  | TSTraceStep {σ₁ Pσ₂ Pσ₃ κ xs xs'} :
      m.m_step σ₁ κ Pσ₂ →
      (∀ σ₂, Pσ₂ σ₂ → thas_trace_simple m σ₂ xs' Pσ₃) →
      tapp (option_trace κ) xs' ⊆ xs → thas_trace_simple m σ₁ xs Pσ₃

attribute [rocq_alias dimsum.core.trefines.TSTraceEnd] thas_trace_simple.TSTraceEnd
attribute [rocq_alias dimsum.core.trefines.TSTraceStep] thas_trace_simple.TSTraceStep
export thas_trace_simple (TSTraceEnd TSTraceStep)

scoped notation:70 σ:71 " ~{" m ", " xs "}~>ₜₛ " P:71 => thas_trace_simple m σ xs P
scoped notation:70 σ:71 " ~{" m ", " xs "}~>ₜₛ " "-" => thas_trace_simple m σ xs (fun _ => True)

@[rocq_alias dimsum.core.trefines.tnhas_trace]
inductive tnhas_trace (m : ModTrans.{s,e} EV) :
    m.m_state → Trace.{s,e} EV → Ordinal.{s} → (m.m_state → Prop) → Prop where
  | TNTraceEnd {σ} {Pσ : m.m_state → Prop} {xs n} :
      Pσ σ → tnil ⊆ xs → tnhas_trace m σ xs n Pσ
  | TNTraceStep {Pσ₂ : m.m_state → Prop} {fn : Subtype Pσ₂ → Ordinal.{s}} {σ₁ Pσ₃ κ xs xs' n} :
      m.m_step σ₁ κ Pσ₂ →
      (∀ σ₂ (h : Pσ₂ σ₂), tnhas_trace m σ₂ xs' (fn ⟨σ₂,h⟩) Pσ₃) →
      oS (oChoice _ fn) ⊆ n → tapp (option_trace κ) xs' ⊆ xs →
      tnhas_trace m σ₁ xs n Pσ₃
  | TNTraceAll {T fn f σ xs Pσ n} :
      (∀ x, tnhas_trace m σ (f x) (fn x) Pσ) → tall T f ⊆ xs → oChoice T fn ⊆ n →
      tnhas_trace m σ xs n Pσ

attribute [rocq_alias dimsum.core.trefines.TNTraceEnd] tnhas_trace.TNTraceEnd
attribute [rocq_alias dimsum.core.trefines.TNTraceStep] tnhas_trace.TNTraceStep
attribute [rocq_alias dimsum.core.trefines.TNTraceAll] tnhas_trace.TNTraceAll
export tnhas_trace (TNTraceEnd TNTraceStep TNTraceAll)

scoped notation:70 σ:71 " ~{" m ", " xs ", " n "}~>ₜ " P:71 => tnhas_trace m σ xs n P
scoped notation:70 σ:71 " ~{" m ", " xs ", " n "}~>ₜ " "-" => tnhas_trace m σ xs n (fun _ => True)

@[rocq_alias dimsum.core.trefines.TTraceStepNone]
theorem TTraceStepNone (m : ModTrans EV) (σ₁ : m.m_state) (Pσ₂ Pσ₃ : m.m_state → Prop)
    (xs : Trace EV) :
    m.m_step σ₁ none Pσ₂ → (∀ σ₂, Pσ₂ σ₂ → σ₂ ~{m, xs}~>ₜ Pσ₃) → σ₁ ~{m, xs}~>ₜ Pσ₃ :=
  fun hs h => TTraceStep hs h (subtrace.refl xs)

@[rocq_alias dimsum.core.trefines.TTraceStepSome]
theorem TTraceStepSome (m : ModTrans EV) (σ₁ : m.m_state) (Pσ₂ Pσ₃ : m.m_state → Prop)
    (κ : EV) (xs : Trace EV) :
    m.m_step σ₁ (some κ) Pσ₂ → (∀ σ₂, Pσ₂ σ₂ → σ₂ ~{m, xs}~>ₜ Pσ₃) →
      σ₁ ~{m, tcons κ xs}~>ₜ Pσ₃ :=
  fun hs h => TTraceStep hs h (subtrace.refl _)

scoped macro "tstep_None" : tactic => `(tactic| apply TTraceStepNone)
scoped macro "tstep_Some" : tactic => `(tactic| apply TTraceStepSome)
scoped macro "tstep" : tactic =>
  `(tactic| first | apply TTraceStep | apply TNTraceStep)
scoped macro "tend" : tactic =>
  `(tactic| (intros; (first | apply TTraceEnd | apply TNTraceEnd) <;>
      try first | assumption | exact subtrace.refl _ | rfl | trivial))

/-! ## Weakening, inversion and composition (344–418) -/

@[rocq_alias dimsum.core.trefines.thas_trace_proper]
theorem thas_trace_proper (m : ModTrans EV) (σ σ' : m.m_state) (hσ : σ = σ')
    (xs ys : Trace EV) (hsub : xs ⊆ ys) (P Q : m.m_state → Prop) (hp : ∀ s, P s → Q s) :
    σ ~{m, xs}~>ₜ P → σ' ~{m, ys}~>ₜ Q := by
  subst σ'
  intro ht
  induction ht generalizing ys Q with
  | TTraceEnd h he => exact TTraceEnd (hp _ h) (subtrace.trans he hsub)
  | TTraceStep hs _ he ih =>
    exact TTraceStep hs (fun s h => ih s h _ (subtrace.refl _) Q hp) (subtrace.trans he hsub)
  | TTraceAll _ he ih =>
    exact TTraceAll (fun i => ih i _ (subtrace.refl _) Q hp) (subtrace.trans he hsub)

@[rocq_alias dimsum.core.trefines.thas_trace_proper_flip]
theorem thas_trace_proper_flip (m : ModTrans EV) (σ σ' : m.m_state) (hσ : σ = σ')
    (xs ys : Trace EV) (hsub : ys ⊆ xs) (P Q : m.m_state → Prop) (hp : P = Q) :
    σ' ~{m, ys}~>ₜ Q → σ ~{m, xs}~>ₜ P :=
  thas_trace_proper m σ' σ hσ.symm ys xs hsub Q P fun _ h => hp ▸ h

@[rocq_alias dimsum.core.trefines.thas_trace_mono]
theorem thas_trace_mono {m : ModTrans EV} (xs ys : Trace EV) (P Q : m.m_state → Prop)
    (σ : m.m_state) :
    σ ~{m, xs}~>ₜ P → xs ⊆ ys → (∀ s, P s → Q s) → σ ~{m, ys}~>ₜ Q :=
  fun ht h hp => thas_trace_proper m σ σ rfl xs ys h P Q hp ht

@[rocq_alias dimsum.core.trefines.thas_trace_mono']
theorem thas_trace_mono' {m : ModTrans EV} (xs ys : Trace EV) (P : m.m_state → Prop)
    (σ : m.m_state) :
    σ ~{m, xs}~>ₜ P → xs ⊆ ys → σ ~{m, ys}~>ₜ P :=
  fun ht h => thas_trace_mono xs ys P P σ ht h fun _ => id

@[rocq_alias dimsum.core.trefines.thas_trace_under_tall]
theorem thas_trace_under_tall (m : ModTrans EV) (xs ys : Trace EV)
    (P : Trace EV → Prop) (Q : m.m_state → Prop) (σ : m.m_state) :
    under_tall xs P → xs ⊆ ys → (∀ x, P x → σ ~{m, x}~>ₜ Q) → σ ~{m, ys}~>ₜ Q := by
  intro h
  induction h generalizing ys with
  | UTEnd hp => exact fun hsub hq => thas_trace_mono' _ _ _ _ (hq _ hp) hsub
  | UTAll _ h ih =>
    exact fun hsub hq => TTraceAll (fun i => ih i _ (subtrace.refl _) hq) (subtrace.trans h hsub)

@[rocq_alias dimsum.core.trefines.thas_trace_all]
theorem thas_trace_all {T : Type s} (f : T → Trace.{s,e} EV) (m : ModTrans EV)
    (σ : m.m_state) (P : m.m_state → Prop) :
    (∀ x, σ ~{m, f x}~>ₜ P) → σ ~{m, tall T f}~>ₜ P :=
  fun h => TTraceAll h (subtrace.refl _)

@[rocq_alias dimsum.core.trefines.thas_trace_ex]
theorem thas_trace_ex {T : Type s} (x : T) (f : T → Trace.{s,e} EV) (m : ModTrans EV)
    (σ : m.m_state) (P : m.m_state → Prop) :
    σ ~{m, f x}~>ₜ P → σ ~{m, tex T f}~>ₜ P :=
  fun h => thas_trace_mono' _ _ _ _ h (.ex_r x (subtrace.refl _))

@[rocq_alias dimsum.core.trefines.thas_trace_inv]
theorem thas_trace_inv (m : ModTrans EV) (xs : Trace EV) (P : m.m_state → Prop)
    (σ : m.m_state) :
    σ ~{m, xs}~>ₜ P →
      under_tall xs (fun ys => (tnil ⊆ ys ∧ P σ) ∨
        ∃ κ zs Q, m.m_step σ κ Q ∧ (∀ s, Q s → s ~{m, zs}~>ₜ P) ∧
          tapp (option_trace κ) zs ⊆ ys) := by
  intro ht
  induction ht with
  | TTraceEnd h he => exact UTEnd (.inl ⟨he,h⟩)
  | TTraceStep hs h he _ => exact UTEnd (.inr ⟨_,_,_,hs,h,he⟩)
  | TTraceAll _ he ih => exact UTAll ih he

@[rocq_alias dimsum.core.trefines.thas_trace_trans]
theorem thas_trace_trans (xs ys : Trace EV) (m : ModTrans EV) (σ : m.m_state)
    (P Q : m.m_state → Prop) :
    σ ~{m, xs}~>ₜ P → (∀ s, P s → s ~{m, ys}~>ₜ Q) → σ ~{m, tapp xs ys}~>ₜ Q := by
  intro ht
  induction ht with
  | TTraceEnd h he =>
    intro hq
    exact thas_trace_mono' _ _ _ _ (hq _ h) (tapp_mono _ _ _ _ he (subtrace.refl ys))
  | TTraceStep hs _ he ih =>
    intro hq
    refine TTraceStep hs (fun s h => ih s h hq) ?_
    rw [tapp_assoc]
    exact tapp_mono _ _ _ _ he (subtrace.refl ys)
  | @TTraceAll T f _ _ _ _ he ih =>
    intro hq
    exact TTraceAll (T := T) (f := fun i => tapp (f i) ys) (fun i => ih i hq)
      (tapp_mono _ _ _ _ he (subtrace.refl ys))

/-! ## Inverting individual observations (420–539) -/

@[rocq_alias dimsum.core.trefines.thas_trace_nil_inv']
theorem thas_trace_nil_inv' (xs : Trace EV) (m : ModTrans EV) (σ : m.m_state)
    (P : m.m_state → Prop) :
    σ ~{m, xs}~>ₜ P → xs ⊆ tnil → σ ~{m, tnil}~>ₜₛ P := by
  intro ht
  induction ht with
  | TTraceEnd hp _ => exact fun _ => TSTraceEnd hp .nil
  | @TTraceStep _ _ _ κ _ _ hs _ he ih =>
    intro h
    have g := subtrace.trans he h
    cases κ with
    | some => cases g
    | none => exact TSTraceStep hs (fun s hp => ih s hp g) .nil
  | TTraceAll _ he ih =>
    intro h
    obtain ⟨i,g⟩ := subtrace_all_nil_inv _ _ _ (subtrace.trans he h)
    exact ih i g

@[rocq_alias dimsum.core.trefines.thas_trace_nil_inv]
theorem thas_trace_nil_inv (m : ModTrans EV) (σ : m.m_state) (P : m.m_state → Prop) :
    σ ~{m, tnil}~>ₜ P → σ ~{m, tnil}~>ₜₛ P :=
  fun h => thas_trace_nil_inv' _ m σ P h .nil

@[rocq_alias dimsum.core.trefines.thas_trace_cons_inv']
theorem thas_trace_cons_inv' (xs ys : Trace EV) (κ : EV) (m : ModTrans EV) (σ : m.m_state)
    (P : m.m_state → Prop) :
    σ ~{m, xs}~>ₜ P → xs ⊆ tcons κ ys →
    σ ~{m, tnil}~>ₜ (fun s => ∃ Q, m.m_step s (some κ) Q ∧ ∀ s', Q s' → s' ~{m, ys}~>ₜ P) := by
  intro ht
  induction ht generalizing κ ys with
  | TTraceEnd _ he => intro h; cases subtrace.trans he h
  | @TTraceStep _ _ _ κ' _ _ hs ht he ih =>
    intro h
    have g := subtrace.trans he h
    cases κ' with
    | some k =>
      cases g with
      | cons hsub =>
        refine TTraceEnd ⟨_,hs,?_⟩ .nil
        exact fun s hq => thas_trace_mono _ _ _ _ _ (ht s hq) hsub (fun _ => id)
    | none => exact TTraceStep hs (fun s hq => ih s hq _ _ g) .nil
  | TTraceAll _ he ih =>
    intro h
    obtain ⟨i,g⟩ := subtrace_all_cons_inv _ _ _ _ (subtrace.trans he h)
    exact ih i _ _ g

@[rocq_alias dimsum.core.trefines.thas_trace_cons_inv]
theorem thas_trace_cons_inv (ys : Trace EV) (κ : EV) (m : ModTrans EV) (σ : m.m_state)
    (P : m.m_state → Prop) :
    σ ~{m, tcons κ ys}~>ₜ P →
    σ ~{m, tnil}~>ₜ (fun s => ∃ Q, m.m_step s (some κ) Q ∧ ∀ s', Q s' → s' ~{m, ys}~>ₜ P) :=
  fun h => thas_trace_cons_inv' _ ys κ m σ P h (subtrace.refl _)

@[rocq_alias dimsum.core.trefines.thas_trace_ex_inv']
theorem thas_trace_ex_inv' (xs : Trace.{s,e} EV) (T : Type s) (f : T → Trace.{s,e} EV)
    (m : ModTrans EV) (σ : m.m_state) (P : m.m_state → Prop) :
    σ ~{m, xs}~>ₜ P → xs ⊆ tex T f →
    σ ~{m, tnil}~>ₜ (fun s => ∃ x, s ~{m, f x}~>ₜ P) := by
  intro ht
  induction ht generalizing T f with
  | TTraceEnd hp he =>
    intro h
    obtain ⟨i,g⟩ := subtrace_nil_ex_inv _ _ _ (subtrace.trans he h)
    exact TTraceEnd ⟨i,TTraceEnd hp g⟩ .nil
  | @TTraceStep _ _ _ κ _ _ hs ht he ih =>
    intro h
    have g := subtrace.trans he h
    cases κ with
    | some k =>
      obtain ⟨i,gi⟩ := subtrace_cons_ex_inv _ _ _ _ g
      exact TTraceEnd ⟨i,TTraceStep hs ht gi⟩ .nil
    | none => exact TTraceStep hs (fun s hq => ih s hq _ _ g) .nil
  | @TTraceAll U g _ _ _ ht he ih =>
    intro h
    cases subtrace.trans he h with
    | ex_r i hi =>
      exact TTraceEnd ⟨i,thas_trace_mono _ _ _ _ _ (thas_trace_all g _ _ _ ht)
        hi (fun _ => id)⟩ .nil
    | all_l i hi => exact ih i _ _ hi

@[rocq_alias dimsum.core.trefines.thas_trace_ex_inv]
theorem thas_trace_ex_inv (T : Type s) (f : T → Trace.{s,e} EV)
    (m : ModTrans EV) (σ : m.m_state) (P : m.m_state → Prop) :
    σ ~{m, tex T f}~>ₜ P → σ ~{m, tnil}~>ₜ (fun s => ∃ x, s ~{m, f x}~>ₜ P) :=
  fun h => thas_trace_ex_inv' _ _ f m σ P h (subtrace.refl _)

@[rocq_alias dimsum.core.trefines.thas_trace_all_inv']
theorem thas_trace_all_inv' {T : Type s} (xs : Trace.{s,e} EV) (f : T → Trace.{s,e} EV)
    (m : ModTrans EV) (σ : m.m_state) (P : m.m_state → Prop) :
    σ ~{m, xs}~>ₜ P → xs ⊆ tall T f → ∀ x, σ ~{m, f x}~>ₜ P :=
  fun ht h x => thas_trace_mono _ _ _ _ _ ht (subtrace.trans h (.all_l x (subtrace.refl _)))
    (fun _ => id)

@[rocq_alias dimsum.core.trefines.thas_trace_all_inv]
theorem thas_trace_all_inv (T : Type s) (f : T → Trace.{s,e} EV)
    (m : ModTrans EV) (σ : m.m_state) (P : m.m_state → Prop) :
    σ ~{m, tall T f}~>ₜ P → ∀ x, σ ~{m, f x}~>ₜ P :=
  fun h => thas_trace_all_inv' _ f m σ P h (subtrace.refl _)

@[rocq_alias dimsum.core.trefines.thas_trace_app_inv]
theorem thas_trace_app_inv (xs ys : Trace EV) (m : ModTrans EV) (σ : m.m_state)
    (P : m.m_state → Prop) :
    σ ~{m, tapp xs ys}~>ₜ P → σ ~{m, xs}~>ₜ (fun s => s ~{m, ys}~>ₜ P) := by
  induction xs generalizing σ with
  | tnil => exact fun h => TTraceEnd h .nil
  | tcons k xs ih =>
    intro h
    have ht := thas_trace_cons_inv (tapp xs ys) k m σ P h
    refine thas_trace_trans tnil (tcons k xs) _ _ _ _ ht ?_
    rintro s ⟨Q,hs,hq⟩
    exact TTraceStep hs (fun s' h' => ih s' (hq s' h')) (subtrace.refl _)
  | tex T f ih =>
    intro h
    have ht := thas_trace_ex_inv T (fun i => tapp (f i) ys) m σ P h
    refine thas_trace_trans tnil (tex T f) _ _ _ _ ht ?_
    rintro s ⟨i,hi⟩
    exact thas_trace_ex i f _ _ _ (ih i s hi)
  | tall T f ih =>
    intro h
    have ht := thas_trace_all_inv T (fun i => tapp (f i) ys) m σ P h
    exact thas_trace_all f _ _ _ fun i => ih i σ (ht i)

@[rocq_alias dimsum.core.trefines.thas_trace_post]
theorem thas_trace_post (xs : Trace EV) (m : ModTrans EV) (σ : m.m_state)
    (P : m.m_state → Prop) :
    σ ~{m, xs}~>ₜ P → (σ ~{m, xs}~>ₜ (fun _ => False)) ∨ ∃ s, P s := by
  intro ht
  induction ht with
  | TTraceEnd h _ => exact .inr ⟨_,h⟩
  | @TTraceStep _ Q _ _ _ ys hs _ he ih =>
    rcases AxClassic (∀ s, Q s → s ~{m, ys}~>ₜ (fun _ => False)) with h | hn
    · exact .inl (TTraceStep hs h he)
    rcases AxClassic (∃ s, Q s ∧ ¬s ~{m, ys}~>ₜ (fun _ => False)) with ⟨s,hq,hf⟩ | hne
    · exact .inr ((ih s hq).resolve_left hf)
    apply False.elim
    apply hn
    intro s hq
    exact (AxClassic _).resolve_right fun hf => hne ⟨s,hq,hf⟩
  | @TTraceAll T f s _ _ _ he ih =>
    rcases AxClassic (∃ i, ¬ s ~{m, f i}~>ₜ (fun _ => False)) with ⟨i,hf⟩ | hne
    · exact .inr ((ih i).resolve_left hf)
    exact .inl (TTraceAll (fun i => (AxClassic _).resolve_right fun hf => hne ⟨i,hf⟩) he)

/-! ## Ordinal witnesses and trace inclusion (541–634) -/

@[rocq_alias dimsum.core.trefines.tnhas_trace_proper]
theorem tnhas_trace_proper (m : ModTrans EV) (σ σ' : m.m_state) (hσ : σ = σ')
    (xs ys : Trace EV) (hsub : xs ⊆ ys) (n n' : Ordinal) (hn : n ⊆ n')
    (P Q : m.m_state → Prop) (hp : ∀ s, P s → Q s) :
    σ ~{m, xs, n}~>ₜ P → σ' ~{m, ys, n'}~>ₜ Q := by
  subst σ'
  intro ht
  induction ht generalizing ys n' Q with
  | TNTraceEnd h he => exact TNTraceEnd (hp _ h) (subtrace.trans he hsub)
  | TNTraceStep hs _ ho he ih =>
    exact TNTraceStep hs (fun s h => ih s h _ (subtrace.refl _) _ (o_le.refl _) Q hp)
      (o_le.trans ho hn) (subtrace.trans he hsub)
  | TNTraceAll _ he ho ih =>
    exact TNTraceAll (fun i => ih i _ (subtrace.refl _) _ (o_le.refl _) Q hp)
      (subtrace.trans he hsub) (o_le.trans ho hn)

@[rocq_alias dimsum.core.trefines.tnhas_trace_proper_flip]
theorem tnhas_trace_proper_flip (m : ModTrans EV) (σ σ' : m.m_state) (hσ : σ = σ')
    (xs ys : Trace EV) (hsub : ys ⊆ xs) (n n' : Ordinal) (hn : n' ⊆ n)
    (P Q : m.m_state → Prop) (hp : P = Q) :
    σ' ~{m, ys, n'}~>ₜ Q → σ ~{m, xs, n}~>ₜ P :=
  tnhas_trace_proper m σ' σ hσ.symm ys xs hsub n' n hn Q P fun _ h => hp ▸ h

@[rocq_alias dimsum.core.trefines.tnhas_trace_mono]
theorem tnhas_trace_mono {m : ModTrans EV} (xs ys : Trace EV) (P Q : m.m_state → Prop)
    (σ : m.m_state) (n n' : Ordinal) :
    σ ~{m, xs, n'}~>ₜ P → xs ⊆ ys → n' ⊆ n → (∀ s, P s → Q s) → σ ~{m, ys, n}~>ₜ Q :=
  fun ht h hn hp => tnhas_trace_proper m σ σ rfl xs ys h n' n hn P Q hp ht

@[rocq_alias dimsum.core.trefines.tnhas_trace_under_tall]
theorem tnhas_trace_under_tall (m : ModTrans EV) (xs ys : Trace EV)
    (P : Trace EV → Prop) (Q : m.m_state → Prop) (σ : m.m_state) (n : Ordinal) :
    under_tall xs P → xs ⊆ ys → (∀ x, P x → σ ~{m, x, n}~>ₜ Q) → σ ~{m, ys, n}~>ₜ Q := by
  intro h
  induction h generalizing ys with
  | UTEnd hp =>
    exact fun hsub hq => tnhas_trace_mono _ _ _ _ _ _ _ (hq _ hp) hsub (o_le.refl _) (fun _ => id)
  | UTAll _ h ih =>
    intro hsub hq
    exact TNTraceAll (fn := fun _ => n) (fun i => ih i _ (subtrace.refl _) hq)
      (subtrace.trans h hsub) (.choice_l fun _ => o_le.refl _)

@[rocq_alias dimsum.core.trefines.tnhas_trace_inv]
theorem tnhas_trace_inv (m : ModTrans EV) (xs : Trace EV) (P : m.m_state → Prop)
    (σ : m.m_state) (n : Ordinal) :
    σ ~{m, xs, n}~>ₜ P →
      under_tall xs (fun ys => (tnil ⊆ ys ∧ P σ) ∨
        ∃ κ zs, ∃ Q : m.m_state → Prop, ∃ fn : Subtype Q → Ordinal,
          m.m_step σ κ Q ∧ (∀ s (h : Q s), s ~{m, zs, fn ⟨s,h⟩}~>ₜ P) ∧
          tapp (option_trace κ) zs ⊆ ys ∧ oS (oChoice _ fn) ⊆ n) := by
  intro ht
  induction ht with
  | TNTraceEnd h he => exact UTEnd (.inl ⟨he,h⟩)
  | @TNTraceStep _ fn _ _ _ _ _ _ hs h ho he _ => exact UTEnd (.inr ⟨_,_,_,fn,hs,h,he,ho⟩)
  | TNTraceAll _ he ho ih =>
    refine UTAll (fun i => under_tall_mono _ _ _ _ (ih i) (subtrace.refl _) ?_) he
    rintro _ _ h (⟨h₁,h₂⟩ | ⟨κ,zs,Q,fn,hs,ht',hsub,hn⟩)
    · exact .inl ⟨subtrace.trans h₁ h,h₂⟩
    · exact .inr ⟨κ,zs,Q,fn,hs,ht',subtrace.trans hsub h,
        o_le.trans hn (o_le.trans (.choice_r i (o_le.refl _)) ho)⟩

@[rocq_alias dimsum.core.trefines.thas_trace_n_1]
theorem thas_trace_n_1 (m : ModTrans EV) (σ : m.m_state) (xs : Trace EV)
    (P : m.m_state → Prop) :
    σ ~{m, xs}~>ₜ P → ∃ n, σ ~{m, xs, n}~>ₜ P := by
  intro ht
  induction ht with
  | TTraceEnd h he => exact ⟨oO,TNTraceEnd h he⟩
  | TTraceStep hs _ he ih =>
    obtain ⟨f,hf⟩ := AxChoice1 ih
    exact ⟨oS (oChoice _ f),TNTraceStep (fn := f) hs hf (o_le.refl _) he⟩
  | TTraceAll _ he ih =>
    obtain ⟨f,hf⟩ := AxChoice _ _ _ ih
    exact ⟨oChoice _ f,TNTraceAll hf he (o_le.refl _)⟩

@[rocq_alias dimsum.core.trefines.thas_trace_n_2]
theorem thas_trace_n_2 (m : ModTrans EV) (σ : m.m_state) (xs : Trace EV)
    (P : m.m_state → Prop) (n : Ordinal) :
    σ ~{m, xs, n}~>ₜ P → σ ~{m, xs}~>ₜ P := by
  intro ht
  induction ht with
  | TNTraceEnd h he => exact TTraceEnd h he
  | TNTraceStep hs _ _ he ih => exact TTraceStep hs ih he
  | TNTraceAll _ he _ ih => exact TTraceAll ih he

@[rocq_alias dimsum.core.trefines.thas_trace_n]
theorem thas_trace_n (m : ModTrans EV) (σ : m.m_state) (xs : Trace EV) (P : m.m_state → Prop) :
    σ ~{m, xs}~>ₜ P ↔ ∃ n, σ ~{m, xs, n}~>ₜ P :=
  ⟨thas_trace_n_1 m σ xs P, fun ⟨n,h⟩ => thas_trace_n_2 m σ xs P n h⟩

@[rocq_alias dimsum.core.trefines.trefines]
structure trefines (mimpl mspec : Module EV) : Prop where
  tref_subset (xs : Trace EV) :
    mimpl.m_init ~{mimpl.m_trans, xs}~>ₜ - → mspec.m_init ~{mspec.m_trans, xs}~>ₜ -

attribute [rocq_alias dimsum.core.trefines.Build_trefines] trefines.mk
attribute [rocq_alias dimsum.core.trefines.tref_subset] trefines.tref_subset
export trefines (tref_subset)

@[rocq_alias dimsum.core.trefines.trefines_preorder]
instance trefines_preorder (EV : Type e) : @Std.IsPreorder (Module.{s,e} EV) ⟨trefines⟩ :=
  @Std.IsPreorder.mk (Module.{s,e} EV) ⟨trefines⟩ (fun _ => ⟨fun _ => id⟩)
    (fun _ _ _ h g => ⟨fun xs hi => g.tref_subset xs (h.tref_subset xs hi)⟩)

instance : Std.Refl (α := Module EV) trefines := ⟨(trefines_preorder EV).le_refl⟩
instance : Trans (α := Module EV) trefines trefines trefines :=
  ⟨(trefines_preorder EV).le_trans _ _ _⟩

theorem trefines.refl (m : Module EV) : trefines m m := Std.Refl.refl _
theorem trefines.trans {m₁ m₂ m₃ : Module EV} (h : trefines m₁ m₂) (g : trefines m₂ m₃) :
    trefines m₁ m₃ := Trans.trans h g

/-! ## Specification steps (636–758) -/

@[rocq_alias dimsum.core.trefines.steps_spec_rec]
def steps_spec_rec (m : ModTrans EV) (κ : Option EV) (Pσ R : m.m_state → Prop)
    (σ : m.m_state) : Prop :=
  (κ = none ∧ Pσ σ) ∨
  ∃ κ' Pσ', m.m_step σ κ' Pσ' ∧
    (match κ' with | some _ => κ = κ' | none => True) ∧
    ∀ σ', Pσ' σ' → (κ = κ' ∧ Pσ σ') ∨ κ' = none ∧ R σ'

@[rocq_alias dimsum.core.trefines.steps_spec_rec_mono]
instance steps_spec_rec_mono (m : ModTrans EV) (κ : Option EV) (Pσ : m.m_state → Prop) :
    MonoPred (steps_spec_rec m κ Pσ) where
  mono_pred _ _ h _ := fun
    | .inl hp => .inl hp
    | .inr ⟨k,Q,hs,he,hq⟩ => .inr ⟨k,Q,hs,he,fun x hx =>
      (hq x hx).imp_right fun ⟨hk,hr⟩ => ⟨hk,h x hr⟩⟩

@[rocq_alias dimsum.core.trefines.steps_spec]
def steps_spec (m : ModTrans EV) (σ : m.m_state) (κ : Option EV) (Pσ : m.m_state → Prop) :=
  prop_least_fixpoint (steps_spec_rec m κ Pσ) σ

scoped notation:70 σ:71 " -{" m ", " κ "}->ₛ " P:71 => steps_spec m σ κ P

@[rocq_alias dimsum.core.trefines.steps_spec_unfold]
theorem steps_spec_unfold (m : ModTrans EV) (σ : m.m_state) (Pσ : m.m_state → Prop)
    (κ : Option EV) :
    σ -{m, κ}->ₛ Pσ ↔ steps_spec_rec m κ Pσ (fun x => x -{m, κ}->ₛ Pσ) σ :=
  prop_least_fixpoint_unfold _ _

@[rocq_alias dimsum.core.trefines.steps_spec_mono]
theorem steps_spec_mono (m : ModTrans EV) (σ : m.m_state) (Pσ Pσ' : m.m_state → Prop)
    (κ : Option EV) :
    σ -{m, κ}->ₛ Pσ' → (∀ σ', Pσ' σ' → Pσ σ') → σ -{m, κ}->ₛ Pσ := by
  intro ht hp
  refine prop_least_fixpoint_strong_mono (steps_spec_rec m κ Pσ') (steps_spec_rec m κ Pσ) ?_ σ ht
  rintro R x (⟨he,h⟩ | ⟨k,Q,hs,he,hq⟩)
  · exact .inl ⟨he,hp _ h⟩
  · exact .inr ⟨k,Q,hs,he,fun y hy =>
      (hq y hy).imp_left fun ⟨hk,h⟩ => ⟨hk,hp _ h⟩⟩

@[rocq_alias dimsum.core.trefines.steps_spec_end]
theorem steps_spec_end (m : ModTrans EV) (σ : m.m_state) (Pσ : m.m_state → Prop) :
    Pσ σ → σ -{m, none}->ₛ Pσ :=
  fun h => (steps_spec_unfold m σ Pσ none).mpr (.inl ⟨rfl,h⟩)

@[rocq_alias dimsum.core.trefines.steps_spec_step_end]
theorem steps_spec_step_end (m : ModTrans EV) (σ : m.m_state) (Pσ Pσ' : m.m_state → Prop)
    (κ : Option EV) :
    m.m_step σ κ Pσ' → (∀ σ', Pσ' σ' → Pσ σ') → σ -{m, κ}->ₛ Pσ := by
  intro hs hp
  refine (steps_spec_unfold m σ Pσ κ).mpr (.inr ⟨κ,Pσ',hs,?_,fun x h => .inl ⟨rfl,hp x h⟩⟩)
  cases κ <;> trivial

@[rocq_alias dimsum.core.trefines.steps_spec_step]
theorem steps_spec_step (m : ModTrans EV) (σ : m.m_state) (Pσ Pσ' : m.m_state → Prop)
    (κ : Option EV) :
    m.m_step σ none Pσ' → (∀ σ', Pσ' σ' → σ' -{m, κ}->ₛ Pσ) → σ -{m, κ}->ₛ Pσ :=
  fun hs h => (steps_spec_unfold m σ Pσ κ).mpr <| .inr
    ⟨none,Pσ',hs,trivial,fun x hx => .inr ⟨rfl,h x hx⟩⟩

@[rocq_alias dimsum.core.trefines.steps_spec_has_trace']
theorem steps_spec_has_trace' (m : ModTrans EV) (κ : Option EV) (σ : m.m_state)
    (Pσ : m.m_state → Prop) :
    σ -{m, κ}->ₛ Pσ → σ ~{m, option_trace κ}~>ₜ Pσ := by
  apply prop_least_fixpoint_ind (steps_spec_rec m κ Pσ) (fun x => x ~{m, option_trace κ}~>ₜ Pσ)
  rintro x (⟨rfl,h⟩ | ⟨k,Q,hs,he,hq⟩)
  · exact TTraceEnd h .nil
  cases k with
  | some a =>
    change κ = some a at he
    subst κ
    refine TTraceStepSome m x Q Pσ a tnil hs ?_
    intro y hy
    rcases hq y hy with ⟨_,h⟩ | ⟨h,_⟩
    · exact TTraceEnd h .nil
    · cases h
  | none =>
    refine TTraceStepNone m x Q Pσ _ hs ?_
    intro y hy
    rcases hq y hy with ⟨rfl,h⟩ | ⟨_,h⟩
    · exact TTraceEnd h .nil
    · exact h

@[rocq_alias dimsum.core.trefines.steps_spec_has_trace_1]
theorem steps_spec_has_trace_1 (m : ModTrans EV) (σ : m.m_state) (κ : Option EV)
    (Pσ : m.m_state → Prop) :
    σ -{m, κ}->ₛ Pσ →
    σ ~{m, tnil}~>ₜ (fun x => match κ with
      | some _ => ∃ Q, m.m_step x κ Q ∧ ∀ y, Q y → Pσ y
      | none => Pσ x) := by
  apply prop_least_fixpoint_ind (steps_spec_rec m κ Pσ) (fun x => x ~{m, tnil}~>ₜ
    (fun y => match κ with
      | some _ => ∃ Q, m.m_step y κ Q ∧ ∀ z, Q z → Pσ z
      | none => Pσ y))
  rintro x (⟨rfl,h⟩ | ⟨k,Q,hs,he,hq⟩)
  · exact TTraceEnd h .nil
  cases k with
  | some a =>
    change κ = some a at he
    subst κ
    refine TTraceEnd ?_ .nil
    refine ⟨Q,hs,?_⟩
    intro y hy
    rcases hq y hy with ⟨_,h⟩ | ⟨h,_⟩
    · exact h
    · cases h
  | none =>
    refine TTraceStepNone m x Q _ _ hs ?_
    intro y hy
    rcases hq y hy with ⟨rfl,h⟩ | ⟨_,h⟩
    · exact TTraceEnd h .nil
    · exact h

@[rocq_alias dimsum.core.trefines.steps_spec_has_trace_elim']
theorem steps_spec_has_trace_elim' (m : ModTrans EV) (σ : m.m_state) (κ : Option EV)
    (Pσ Pσ' : m.m_state → Prop) (xs : Trace EV) :
    σ ~{m, xs}~>ₜₛ Pσ' → xs ⊆ tnil → (∀ x, Pσ' x → x -{m, κ}->ₛ Pσ) → σ -{m, κ}->ₛ Pσ := by
  intro ht
  induction ht with
  | TSTraceEnd hp _ => exact fun _ h => h _ hp
  | @TSTraceStep x Q _ k _ _ hs _ he ih =>
    intro hsub h
    have ht := subtrace.trans he hsub
    cases k with
    | some _ => cases ht
    | none => exact steps_spec_step m x Pσ Q κ hs fun y hy => ih y hy ht h

@[rocq_alias dimsum.core.trefines.steps_spec_has_trace_elim]
theorem steps_spec_has_trace_elim (m : ModTrans EV) (σ : m.m_state) (κ : Option EV)
    (Pσ : m.m_state → Prop) :
    σ ~{m, tnil}~>ₜ (fun x => x -{m, κ}->ₛ Pσ) → σ -{m, κ}->ₛ Pσ :=
  fun h => steps_spec_has_trace_elim' m σ κ Pσ _ tnil (thas_trace_nil_inv m σ _ h) .nil fun _ => id

@[rocq_alias dimsum.core.trefines.steps_spec_has_trace_2]
theorem steps_spec_has_trace_2 (m : ModTrans EV) (σ : m.m_state) (κ : Option EV)
    (Pσ : m.m_state → Prop) :
    σ ~{m, tnil}~>ₜ (fun x => match κ with
      | some _ => ∃ Q, m.m_step x κ Q ∧ ∀ y, Q y → Pσ y
      | none => Pσ x) →
    σ -{m, κ}->ₛ Pσ := by
  intro ht
  apply steps_spec_has_trace_elim
  refine thas_trace_mono _ _ _ _ σ ht .nil ?_
  intro x
  cases κ with
  | some k =>
    rintro ⟨Q,hs,hp⟩
    exact steps_spec_step_end m x Pσ Q _ hs hp
  | none => exact steps_spec_end m x Pσ

@[rocq_alias dimsum.core.trefines.steps_spec_has_trace]
theorem steps_spec_has_trace (m : ModTrans EV) (σ : m.m_state) (κ : Option EV)
    (Pσ : m.m_state → Prop) :
    σ -{m, κ}->ₛ Pσ ↔
    σ ~{m, tnil}~>ₜ (fun x => match κ with
      | some _ => ∃ Q, m.m_step x κ Q ∧ ∀ y, Q y → Pσ y
      | none => Pσ x) :=
  ⟨steps_spec_has_trace_1 m σ κ Pσ, steps_spec_has_trace_2 m σ κ Pσ⟩

@[rocq_alias dimsum.core.trefines.steps_spec_step_trans']
theorem steps_spec_step_trans' (m : ModTrans EV) (σ : m.m_state) (κ : Option EV)
    (Pσ Pσ' : m.m_state → Prop) :
    σ -{m, none}->ₛ Pσ' → (∀ x, Pσ' x → x -{m, κ}->ₛ Pσ) → σ -{m, κ}->ₛ Pσ := by
  intro ht h
  apply (steps_spec_has_trace m σ κ Pσ).mpr
  refine thas_trace_trans tnil tnil m σ Pσ' _ ((steps_spec_has_trace m σ none Pσ').mp ht) ?_
  exact fun x hx => (steps_spec_has_trace m x κ Pσ).mp (h x hx)

@[rocq_alias dimsum.core.trefines.steps_spec_step_trans]
theorem steps_spec_step_trans (m : ModTrans EV) (σ : m.m_state) (κ : Option EV)
    (Pσ : m.m_state → Prop) :
    σ -{m, none}->ₛ (fun x => x -{m, κ}->ₛ Pσ) → σ -{m, κ}->ₛ Pσ :=
  fun h => steps_spec_step_trans' m σ κ Pσ _ h fun _ => id

/-! ## Implementation steps (760–887) -/

@[rocq_alias dimsum.core.trefines.steps_impl_rec]
def steps_impl_rec (m : ModTrans EV)
    (R : m.m_state × (Bool → Option EV → (m.m_state → Prop) → Prop) → Prop) :
    m.m_state × (Bool → Option EV → (m.m_state → Prop) → Prop) → Prop :=
  fun (σ,Pσ) =>
    Pσ false none (σ = ·) ∨
    ∀ κ Q, m.m_step σ κ Q →
      Pσ true κ Q ∨ ∃ y, Q y ∧ κ = none ∧ R (y,fun _ => Pσ true)

@[rocq_alias dimsum.core.trefines.steps_impl_rec_mono]
instance steps_impl_rec_mono (m : ModTrans EV) : MonoPred (steps_impl_rec m) where
  mono_pred _ _ h := by
    rintro ⟨x,P⟩ (hp | hs)
    · exact .inl hp
    · exact .inr fun k Q hq =>
        (hs k Q hq).imp_right fun ⟨y,hy,hk,hr⟩ => ⟨y,hy,hk,h _ hr⟩

@[rocq_alias dimsum.core.trefines.steps_impl]
def steps_impl (m : ModTrans EV) (σ : m.m_state)
    (Pσ : Bool → Option EV → (m.m_state → Prop) → Prop) :=
  prop_least_fixpoint (steps_impl_rec m) (σ,Pσ)

scoped notation:70 σ:71 " -{" m "}-> " P:71 => steps_impl m σ P

@[rocq_alias dimsum.core.trefines.steps_impl_unfold]
theorem steps_impl_unfold (m : ModTrans EV) (σ : m.m_state)
    (Pσ : Bool → Option EV → (m.m_state → Prop) → Prop) :
    σ -{m}-> Pσ ↔ steps_impl_rec m (Function.uncurry (steps_impl m)) (σ,Pσ) := by
  refine (prop_least_fixpoint_unfold (steps_impl_rec m) (σ,Pσ)).trans ?_
  constructor <;> apply mono_pred (F := steps_impl_rec m) <;> rintro ⟨_,_⟩ h <;> exact h

@[rocq_alias dimsum.core.trefines.steps_impl_end]
theorem steps_impl_end (m : ModTrans EV) (σ : m.m_state)
    (Pσ : Bool → Option EV → (m.m_state → Prop) → Prop) :
    Pσ false none (σ = ·) → σ -{m}-> Pσ :=
  fun h => (steps_impl_unfold m σ Pσ).mpr (.inl h)

@[rocq_alias dimsum.core.trefines.steps_impl_step_end]
theorem steps_impl_step_end (m : ModTrans EV) (σ : m.m_state)
    (Pσ : Bool → Option EV → (m.m_state → Prop) → Prop) :
    (∀ κ Q, m.m_step σ κ Q → Pσ true κ Q) → σ -{m}-> Pσ :=
  fun h => (steps_impl_unfold m σ Pσ).mpr (.inr fun k Q hs => .inl (h k Q hs))

@[rocq_alias dimsum.core.trefines.steps_impl_step]
theorem steps_impl_step (m : ModTrans EV) (σ : m.m_state)
    (Pσ : Bool → Option EV → (m.m_state → Prop) → Prop) :
    (∀ κ Q, m.m_step σ κ Q →
      Pσ true κ Q ∨ ∃ y, Q y ∧ κ = none ∧ y -{m}-> (fun _ => Pσ true)) → σ -{m}-> Pσ :=
  fun h => (steps_impl_unfold m σ Pσ).mpr (.inr h)

@[rocq_alias dimsum.core.trefines.steps_impl_step_next]
theorem steps_impl_step_next (m : ModTrans EV) (σ : m.m_state)
    (Pσ : Bool → Option EV → (m.m_state → Prop) → Prop) :
    (∀ κ Q, m.m_step σ κ Q →
      ∃ y, Q y ∧ κ = none ∧ y -{m}-> (fun _ => Pσ true)) → σ -{m}-> Pσ :=
  fun h => (steps_impl_unfold m σ Pσ).mpr (.inr fun k Q hs => .inr (h k Q hs))

@[rocq_alias dimsum.core.trefines.steps_impl_step_trans']
theorem steps_impl_step_trans' (m : ModTrans EV) (σ : m.m_state)
    (Pσ Pσ' : Bool → Option EV → (m.m_state → Prop) → Prop) :
    σ -{m}-> Pσ' →
    (∀ b e P, Pσ' b e P → ∃ y, e = none ∧ P y ∧ y -{m}-> (fun b' => Pσ (b || b'))) →
    σ -{m}-> Pσ := by
  intro ht
  refine prop_least_fixpoint_pair_ind (steps_impl_rec m)
    (fun x P => ∀ R : Bool → Option EV → (m.m_state → Prop) → Prop,
      (∀ b e Q, P b e Q → ∃ y, e = none ∧ Q y ∧ y -{m}-> (fun b' => R (b || b'))) →
      x -{m}-> R) ?_ σ Pσ' ht Pσ
  · intro x P h Pσ hp
    rcases h with hend | ih
    · obtain ⟨y,_,rfl,hy⟩ := hp _ _ _ hend
      exact hy
    · apply steps_impl_step_next
      intro k Q hs
      rcases ih k Q hs with h | ⟨y,hq,hk,hi⟩
      · obtain ⟨y,hk,hq,hy⟩ := hp _ _ _ h
        exact ⟨y,hq,hk,hy⟩
      · refine ⟨y,hq,hk,?_⟩
        exact hi (fun _ => Pσ true) fun _ e R hr => hp true e R hr

@[rocq_alias dimsum.core.trefines.steps_impl_step_trans]
theorem steps_impl_step_trans (m : ModTrans EV) (σ : m.m_state)
    (Pσ : Bool → Option EV → (m.m_state → Prop) → Prop) :
    σ -{m}-> (fun b e P => ∃ y, e = none ∧ P y ∧ y -{m}-> (fun b' => Pσ (b || b'))) →
    σ -{m}-> Pσ :=
  fun h => steps_impl_step_trans' m σ Pσ _ h fun _ _ _ => id

@[rocq_alias dimsum.core.trefines.steps_impl_mono]
theorem steps_impl_mono (m : ModTrans EV) (σ : m.m_state)
    (Pσ Pσ' : Bool → Option EV → (m.m_state → Prop) → Prop) :
    σ -{m}-> Pσ' → (∀ b κ P, Pσ' b κ P → Pσ b κ P) → σ -{m}-> Pσ := by
  intro ht
  refine prop_least_fixpoint_pair_ind (steps_impl_rec m)
    (fun x P => ∀ R : Bool → Option EV → (m.m_state → Prop) → Prop,
      (∀ b e Q, P b e Q → R b e Q) →
      x -{m}-> R) ?_ σ Pσ' ht Pσ
  · intro x P h Pσ hp
    rcases h with hend | ih
    · exact steps_impl_end m x Pσ (hp _ _ _ hend)
    · apply steps_impl_step
      intro k Q hs
      rcases ih k Q hs with h | ⟨y,hq,hk,hi⟩
      · exact .inl (hp _ _ _ h)
      · exact .inr ⟨y,hq,hk,hi (fun _ => Pσ true) fun _ => hp true⟩

@[rocq_alias dimsum.core.trefines.steps_impl_elim_n]
theorem steps_impl_elim_n (m : ModTrans EV) (xs : Trace EV)
    (Pσ : Bool → Option EV → (m.m_state → Prop) → Prop) (σ : m.m_state) (n : Ordinal) :
    σ -{m}-> Pσ → σ ~{m, xs, n}~>ₜ - →
    under_tall xs (fun ys => tnil ⊆ ys ∨
      ∃ b κ zs Q n', Pσ b κ Q ∧ tapp (option_trace κ) zs ⊆ ys ∧ oS? b n' ⊆ n ∧
        ∀ y, Q y → y ~{m, zs, n'}~>ₜ -) := by
  intro hd
  refine prop_least_fixpoint_pair_ind (steps_impl_rec m)
    (fun x P => ∀ xs n, x ~{m, xs, n}~>ₜ - →
      under_tall xs (fun ys => tnil ⊆ ys ∨
        ∃ b κ zs Q n', P b κ Q ∧ tapp (option_trace κ) zs ⊆ ys ∧ oS? b n' ⊆ n ∧
          ∀ y, Q y → y ~{m, zs, n'}~>ₜ -)) ?_ σ Pσ hd xs n
  rintro x P (hend | ih) xs n ht
  · refine UTEnd (.inr ⟨false, none, xs, (x = ·), n, hend, subtrace.refl _, o_le.refl _, ?_⟩)
    rintro _ rfl
    exact ht
  apply under_tall_idemp
  refine under_tall_mono' _ _ _ (tnhas_trace_inv m xs _ x n ht) ?_
  rintro ys (⟨he,_⟩ | ⟨k,zs,Q,f,hs,hq,he,ho⟩)
  · exact UTEnd (.inl he)
  rcases ih k Q hs with hp | ⟨y,hy,rfl,hi⟩
  · refine UTEnd (.inr ⟨true,k,zs,Q,oChoice _ f,hp,he,ho,?_⟩)
    exact fun y hy => tnhas_trace_mono _ _ _ _ _ _ _ (hq y hy) (subtrace.refl _)
      (.choice_r ⟨y,hy⟩ (o_le.refl _)) fun _ => id
  · have ht' := tnhas_trace_mono _ _ _ _ _ _ _ (hq y hy) he (o_le.refl _) (fun _ => id)
    refine under_tall_mono' _ _ _ (hi ys _ ht') ?_
    rintro ws (h | ⟨b,k,us,R,n',hp,hsub,hn,hr⟩)
    · exact .inl h
    · refine .inr ⟨true,k,us,R,n',hp,hsub,?_,hr⟩
      exact o_le.trans (.S_S (.choice_r ⟨y,hy⟩ (o_le.trans (o_le_S_maybe n' b) hn))) ho

@[rocq_alias dimsum.core.trefines.steps_impl_elim]
theorem steps_impl_elim (m : ModTrans EV) (xs : Trace EV)
    (Pσ : Bool → Option EV → (m.m_state → Prop) → Prop) (σ : m.m_state) :
    σ -{m}-> Pσ → σ ~{m, xs}~>ₜ - →
    under_tall xs (fun ys => tnil ⊆ ys ∨
      ∃ b κ zs Q, Pσ b κ Q ∧ tapp (option_trace κ) zs ⊆ ys ∧
        ∀ y, Q y → y ~{m, zs}~>ₜ -) := by
  intro hd ht
  obtain ⟨n,hn⟩ := (thas_trace_n m σ xs _).mp ht
  refine under_tall_mono' _ _ _ (steps_impl_elim_n m xs Pσ σ n hd hn) ?_
  rintro ys (h | ⟨b,k,zs,Q,n',hp,he,_,hq⟩)
  · exact .inl h
  · exact .inr ⟨b,k,zs,Q,hp,he,fun y hy => (thas_trace_n m y zs _).mpr ⟨n',hq y hy⟩⟩

@[rocq_alias dimsum.core.trefines.steps_impl_submodule]
theorem steps_impl_submodule {EV₁ EV₂ : Type _} (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂)
    (f : m₁.m_state → m₂.m_state) (σ : m₁.m_state)
    (P₁ : Bool → Option EV₁ → (m₁.m_state → Prop) → Prop)
    (P₂ : Bool → Option EV₂ → (m₂.m_state → Prop) → Prop) :
    σ -{m₁}-> P₁ →
    (∀ b x, P₁ b none (x = ·) → P₂ b none (f x = ·)) →
    (∀ x κ Q, m₂.m_step (f x) κ Q →
      ∃ κ' R, m₁.m_step x κ' R ∧ (P₁ true κ' R → P₂ true κ Q) ∧
        (κ' = none → κ = none ∧ ∀ y, R y → Q (f y))) →
    f σ -{m₂}-> P₂ := by
  intro hd
  refine prop_least_fixpoint_pair_ind (steps_impl_rec m₁)
    (fun y P => ∀ S : Bool → Option EV₂ → (m₂.m_state → Prop) → Prop,
      (∀ b x, P b none (x = ·) → S b none (f x = ·)) →
      (∀ x κ Q, m₂.m_step (f x) κ Q →
        ∃ κ' R, m₁.m_step x κ' R ∧ (P true κ' R → S true κ Q) ∧
          (κ' = none → κ = none ∧ ∀ z, R z → Q (f z))) →
      f y -{m₂}-> S) ?_ σ P₁ hd P₂
  rintro x P (hp | ih) S hend hstep
  · exact steps_impl_end m₂ (f x) S (hend _ _ hp)
  apply steps_impl_step
  intro k Q hs
  obtain ⟨k',R,hr,hp,hk⟩ := hstep x k Q hs
  rcases ih k' R hr with h | ⟨y,hy,he,hi⟩
  · exact .inl (hp h)
  · obtain ⟨he',hq⟩ := hk he
    exact .inr ⟨f y,hq y hy,he',hi (fun _ => S true) (fun _ => hend true) hstep⟩

/-! ## Inverting a trace in a proof (889–913) -/

scoped macro "thas_trace_inv" h:ident : tactic =>
  `(tactic| (
    first
      | have hinv := thas_trace_inv _ _ _ _ $h
      | have hinv := tnhas_trace_inv _ _ _ _ _ $h
    clear $h
    first
      | refine under_tall_mono' _ _ _ hinv ?_
      | refine thas_trace_under_tall _ _ _ _ _ _ hinv (by first | assumption | exact subtrace.refl _) ?_
      | refine tnhas_trace_under_tall _ _ _ _ _ _ _ hinv (by first | assumption | exact subtrace.refl _) ?_
      | refine subtrace_under_tall _ _ _ hinv ?_
    clear hinv
    first
      | rintro _ (⟨_,_⟩ | ⟨_,_,_,_,_,_,_,_⟩)
      | rintro _ (⟨_,_⟩ | ⟨_,_,_,_,_,_⟩)))

open Lean Elab Tactic in
scoped elab "thas_trace_inv" : tactic => withMainContext do
  for fvar in (← getLCtx).getFVarIds.reverse do
    let decl ← fvar.getDecl
    if !decl.isImplementationDetail &&
        (decl.type.isAppOf ``thas_trace || decl.type.isAppOf ``tnhas_trace) then
      let h := mkIdent decl.userName
      return ← evalTactic (← `(tactic| thas_trace_inv $h))
  throwError "expected a tree trace hypothesis"

end DimSum
