/-
DimSum, dimsum/seq_product.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
public import DimSum.Product
public import DimSum.StateTransform
import DimSum.Axioms

/-! Sequential products and the program–filter protocol. -/

@[expose] public section

namespace DimSum

universe s e₁ e₂
variable {EV₁ : Type e₁} {EV₂ : Type e₂}

/-! ## Sequential product (5–62) -/

@[rocq_alias dimsum.core.seq_product.seq_product_side]
inductive SeqProductSide where
  | SPLeft
  | SPRight

attribute [rocq_alias dimsum.core.seq_product.SPLeft] SeqProductSide.SPLeft
attribute [rocq_alias dimsum.core.seq_product.SPRight] SeqProductSide.SPRight
export SeqProductSide (SPLeft SPRight)

@[rocq_alias dimsum.core.seq_product.seq_product_side_inhabited]
instance seq_product_side_inhabited : Inhabited SeqProductSide := ⟨SPLeft⟩

@[rocq_alias dimsum.core.seq_product.seq_product_side_eq_dec]
instance seq_product_side_eq_dec : DecidableEq SeqProductSide := fun x y => by
  cases x <;> cases y
  · exact isTrue rfl
  · exact isFalse (by intro h; cases h)
  · exact isFalse (by intro h; cases h)
  · exact isTrue rfl

@[rocq_alias dimsum.core.seq_product.sp_opp]
def sp_opp : SeqProductSide → SeqProductSide
  | SPLeft => SPRight
  | SPRight => SPLeft

@[rocq_alias dimsum.core.seq_product.seq_product_case]
abbrev SeqProductCase := Option SeqProductSide

@[rocq_alias dimsum.core.seq_product.seq_product_event]
inductive SeqProductEvent (EV₁ : Type e₁) (EV₂ : Type e₂) where
  | SPELeft (e : EV₁) (next : SeqProductCase)
  | SPERight (e : EV₂) (next : SeqProductCase)
  | SPENone (next : SeqProductCase)

attribute [rocq_alias dimsum.core.seq_product.SPELeft] SeqProductEvent.SPELeft
attribute [rocq_alias dimsum.core.seq_product.SPERight] SeqProductEvent.SPERight
attribute [rocq_alias dimsum.core.seq_product.SPENone] SeqProductEvent.SPENone
export SeqProductEvent (SPELeft SPERight SPENone)

@[rocq_alias dimsum.core.seq_product.seq_product_step]
inductive seq_product_step (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂) :
    (SeqProductCase × m₁.m_state) × m₂.m_state →
      Option (SeqProductEvent EV₁ EV₂) →
      ((SeqProductCase × m₁.m_state) × m₂.m_state → Prop) → Prop where
  | SPNoneS {x y p} :
      seq_product_step m₁ m₂ ((none,x),y) (some (SPENone p)) (fun z => z = ((p,x),y))
  | SPLeftS {e x y p P} :
      m₁.m_step x e P → (match e with | none => p = some SPLeft | some _ => True) →
      seq_product_step m₁ m₂ ((some SPLeft,x),y) (e.map fun k => SPELeft k p)
        (fun z => p = z.1.1 ∧ P z.1.2 ∧ y = z.2)
  | SPRightS {e x y p P} :
      m₂.m_step y e P → (match e with | none => p = some SPRight | some _ => True) →
      seq_product_step m₁ m₂ ((some SPRight,x),y) (e.map fun k => SPERight k p)
        (fun z => p = z.1.1 ∧ x = z.1.2 ∧ P z.2)

attribute [rocq_alias dimsum.core.seq_product.SPNoneS] seq_product_step.SPNoneS
attribute [rocq_alias dimsum.core.seq_product.SPLeftS] seq_product_step.SPLeftS
attribute [rocq_alias dimsum.core.seq_product.SPRightS] seq_product_step.SPRightS
export seq_product_step (SPNoneS SPLeftS SPRightS)

@[rocq_alias dimsum.core.seq_product.seq_product_trans, instance_reducible]
def seq_product_trans (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂) :
    ModTrans (SeqProductEvent EV₁ EV₂) := ⟨seq_product_step m₁ m₂⟩

@[rocq_alias dimsum.core.seq_product.seq_product_vis_no_all]
instance seq_product_vis_no_all (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂)
    [VisNoAng m₁] [VisNoAng m₂] : VisNoAng (seq_product_trans m₁ m₂) where
  vis_no_all := by
    rintro ⟨⟨p,x⟩,y⟩ k P h
    generalize he : some k = e at h
    cases h with
    | SPNoneS => exact ⟨_,fun _ => Iff.rfl⟩
    | @SPLeftS e _ _ p Q hs _ =>
      cases e with
      | none => cases he
      | some a =>
        obtain ⟨u,hu⟩ := vis_no_all (m := m₁) x a Q hs
        refine ⟨((p,u),y),?_⟩
        rintro ⟨⟨p',x'⟩,y'⟩
        change p = p' ∧ Q x' ∧ y = y' ↔ ((p',x'),y') = ((p,u),y)
        rw [hu,Prod.mk.injEq,Prod.mk.injEq]
        exact ⟨fun ⟨hp,hx,hy⟩ => ⟨⟨hp.symm,hx⟩,hy.symm⟩,fun ⟨⟨hp,hx⟩,hy⟩ => ⟨hp.symm,hx,hy.symm⟩⟩
    | @SPRightS e _ _ p Q hs _ =>
      cases e with
      | none => cases he
      | some a =>
        obtain ⟨v,hv⟩ := vis_no_all (m := m₂) y a Q hs
        refine ⟨((p,x),v),?_⟩
        rintro ⟨⟨p',x'⟩,y'⟩
        change p = p' ∧ x = x' ∧ Q y' ↔ ((p',x'),y') = ((p,x),v)
        rw [hv,Prod.mk.injEq,Prod.mk.injEq]
        exact ⟨fun ⟨hp,hx,hy⟩ => ⟨⟨hp.symm,hx.symm⟩,hy⟩,fun ⟨⟨hp,hx⟩,hy⟩ => ⟨hp.symm,hx.symm,hy⟩⟩

@[rocq_alias dimsum.core.seq_product.seq_product_mod]
abbrev seq_product_mod (m₁ : Module EV₁) (m₂ : Module EV₂) (p : SeqProductCase) :
    Module (SeqProductEvent EV₁ EV₂) :=
  ⟨seq_product_trans m₁.m_trans m₂.m_trans,((p,m₁.m_init),m₂.m_init)⟩

/-! ## Trace correspondence (64–240) -/

@[rocq_alias dimsum.core.seq_product.seq_product_rel]
inductive seq_product_rel : SeqProductCase → Trace.{s,max e₁ e₂} (SeqProductEvent EV₁ EV₂) →
    Trace.{s,e₁} EV₁ → Trace.{s,e₂} EV₂ → Prop where
  | SPR_nil {p xs} : tnil ⊆ xs → seq_product_rel p xs tnil tnil
  | SPR_None {p xs xs' ys zs} :
      seq_product_rel p xs' ys zs → tcons (SPENone p) xs' ⊆ xs →
      seq_product_rel none xs ys zs
  | SPR_cons_l {k xs xs' ys zs p} :
      seq_product_rel p xs' ys zs → tcons (SPELeft k p) xs' ⊆ xs →
      seq_product_rel (some SPLeft) xs (tcons k ys) zs
  | SPR_cons_r {k xs xs' ys zs p} :
      seq_product_rel p xs' ys zs → tcons (SPERight k p) xs' ⊆ xs →
      seq_product_rel (some SPRight) xs ys (tcons k zs)
  | SPR_ex1 {T f xs zs} :
      (∀ a, seq_product_rel (some SPLeft) xs (f a) zs) →
      seq_product_rel (some SPLeft) xs (tex T f) zs
  | SPR_ex2 {T f xs ys} :
      (∀ a, seq_product_rel (some SPRight) xs ys (f a)) →
      seq_product_rel (some SPRight) xs ys (tex T f)
  | SPR_all1 {T} (a : T) {f xs zs p} :
      seq_product_rel p xs (f a) zs → seq_product_rel p xs (tall T f) zs
  | SPR_all2 {T} (a : T) {f xs ys p} :
      seq_product_rel p xs ys (f a) → seq_product_rel p xs ys (tall T f)
  | SPR_all {T f xs ys zs p} :
      (∀ a, seq_product_rel p (f a) ys zs) → tall T f ⊆ xs → seq_product_rel p xs ys zs

attribute [rocq_alias dimsum.core.seq_product.SPR_nil] seq_product_rel.SPR_nil
attribute [rocq_alias dimsum.core.seq_product.SPR_None] seq_product_rel.SPR_None
attribute [rocq_alias dimsum.core.seq_product.SPR_cons_l] seq_product_rel.SPR_cons_l
attribute [rocq_alias dimsum.core.seq_product.SPR_cons_r] seq_product_rel.SPR_cons_r
attribute [rocq_alias dimsum.core.seq_product.SPR_ex1] seq_product_rel.SPR_ex1
attribute [rocq_alias dimsum.core.seq_product.SPR_ex2] seq_product_rel.SPR_ex2
attribute [rocq_alias dimsum.core.seq_product.SPR_all1] seq_product_rel.SPR_all1
attribute [rocq_alias dimsum.core.seq_product.SPR_all2] seq_product_rel.SPR_all2
attribute [rocq_alias dimsum.core.seq_product.SPR_all] seq_product_rel.SPR_all
export seq_product_rel (SPR_nil SPR_None SPR_cons_l SPR_cons_r SPR_ex1 SPR_ex2 SPR_all1 SPR_all2 SPR_all)

@[rocq_alias dimsum.core.seq_product.seq_product_rel_mono]
theorem seq_product_rel_mono (p : SeqProductCase) (xs xs' : Trace (SeqProductEvent EV₁ EV₂))
    (ys : Trace EV₁) (zs : Trace EV₂) :
    seq_product_rel p xs ys zs → xs ⊆ xs' → seq_product_rel p xs' ys zs := by
  intro h
  induction h generalizing xs' with
  | SPR_nil he => exact fun g => SPR_nil (subtrace.trans he g)
  | SPR_None h he _ => exact fun g => SPR_None h (subtrace.trans he g)
  | SPR_cons_l h he _ => exact fun g => SPR_cons_l h (subtrace.trans he g)
  | SPR_cons_r h he _ => exact fun g => SPR_cons_r h (subtrace.trans he g)
  | SPR_ex1 _ ih => exact fun g => SPR_ex1 fun a => ih a xs' g
  | SPR_ex2 _ ih => exact fun g => SPR_ex2 fun a => ih a xs' g
  | SPR_all1 a _ ih => exact fun g => SPR_all1 a (ih xs' g)
  | SPR_all2 a _ ih => exact fun g => SPR_all2 a (ih xs' g)
  | SPR_all h he _ => exact fun g => SPR_all h (subtrace.trans he g)

@[rocq_alias dimsum.core.seq_product.seq_product_to_mods]
theorem seq_product_to_mods (m₁ : ModTrans.{s,e₁} EV₁) (m₂ : ModTrans.{s,e₂} EV₂)
    (σ : (seq_product_trans m₁ m₂).m_state) (P : (seq_product_trans m₁ m₂).m_state → Prop)
    (xs : Trace (SeqProductEvent EV₁ EV₂)) [VisNoAng m₁] [VisNoAng m₂] :
    σ ~{seq_product_trans m₁ m₂, xs}~>ₜ P →
    ∃ ts : Trace EV₁ × Trace EV₂, seq_product_rel σ.1.1 xs ts.1 ts.2 ∧
      σ.1.2 ~{m₁, ts.1}~>ₜ - ∧ σ.2 ~{m₂, ts.2}~>ₜ - := by
  intro ht
  induction ht with
  | TTraceEnd _ he => exact ⟨(tnil,tnil),SPR_nil he,TTraceEnd trivial .nil,TTraceEnd trivial .nil⟩
  | TTraceStep hs _ he ih =>
    cases hs with
    | SPNoneS =>
      obtain ⟨ts,hr,h₁,h₂⟩ := ih _ rfl
      exact ⟨ts,SPR_None hr he,h₁,h₂⟩
    | @SPLeftS e x y p Q hs hp =>
      have h := fun u (hu : Q u) => ih ((p,u),y) ⟨rfl,hu,rfl⟩
      cases e with
      | some a =>
        obtain ⟨u,hu⟩ := vis_no_all (m := m₁) x a Q hs
        obtain ⟨t,hr,h₁,h₂⟩ := h u ((hu _).mpr rfl)
        refine ⟨(tcons a t.1,t.2),SPR_cons_l hr he,TTraceStepSome m₁ x Q _ a _ hs ?_,h₂⟩
        intro z hz
        obtain rfl := (hu z).mp hz
        exact h₁
      | none =>
        change p = some SPLeft at hp
        subst p
        obtain ⟨f,hf⟩ := AxChoice1 h
        refine ⟨(tex _ (fun a => (f a).1),tall _ (fun a => (f a).2)),
          seq_product_rel_mono _ _ _ _ _ ?_ he,TTraceStepNone m₁ x Q _ _ hs ?_,?_⟩
        · exact SPR_ex1 fun a => SPR_all2 a (hf a.val a.property).1
        · exact fun u hu => thas_trace_ex ⟨u,hu⟩ (fun a => (f a).1) _ _ _ (hf u hu).2.1
        · exact thas_trace_all _ _ _ _ fun a => (hf a.val a.property).2.2
    | @SPRightS e x y p Q hs hp =>
      have h := fun v (hv : Q v) => ih ((p,x),v) ⟨rfl,rfl,hv⟩
      cases e with
      | some a =>
        obtain ⟨v,hv⟩ := vis_no_all (m := m₂) y a Q hs
        obtain ⟨t,hr,h₁,h₂⟩ := h v ((hv _).mpr rfl)
        refine ⟨(t.1,tcons a t.2),SPR_cons_r hr he,h₁,TTraceStepSome m₂ y Q _ a _ hs ?_⟩
        intro z hz
        obtain rfl := (hv z).mp hz
        exact h₂
      | none =>
        change p = some SPRight at hp
        subst p
        obtain ⟨f,hf⟩ := AxChoice1 h
        refine ⟨(tall _ (fun a => (f a).1),tex _ (fun a => (f a).2)),
          seq_product_rel_mono _ _ _ _ _ ?_ he,?_,TTraceStepNone m₂ y Q _ _ hs ?_⟩
        · exact SPR_ex2 fun a => SPR_all1 a (hf a.val a.property).1
        · exact thas_trace_all _ _ _ _ fun a => (hf a.val a.property).2.1
        · exact fun v hv => thas_trace_ex ⟨v,hv⟩ (fun a => (f a).2) _ _ _ (hf v hv).2.2
  | @TTraceAll T g _ _ _ _ he ih =>
    obtain ⟨f,hf⟩ := AxChoice _ _ _ ih
    exact ⟨(tall T (fun a => (f a).1),tall T (fun a => (f a).2)),
      SPR_all (fun a => SPR_all1 a (SPR_all2 a (hf a).1)) he,
      thas_trace_all _ _ _ _ (fun a => (hf a).2.1),thas_trace_all _ _ _ _ (fun a => (hf a).2.2)⟩

@[rocq_alias dimsum.core.seq_product.seq_product_nil_l]
theorem seq_product_nil_l (m₁ : ModTrans.{s,e₁} EV₁) (m₂ : ModTrans.{s,e₂} EV₂)
    (x : m₁.m_state) (y : m₂.m_state) (P : m₁.m_state → Prop) (xs : Trace EV₁) :
    x ~{m₁, xs}~>ₜ P → xs ⊆ tnil →
    ((some SPLeft,x),y) ~{seq_product_trans m₁ m₂, tnil}~>ₜ
      (fun z => z.1.1 = some SPLeft ∧ P z.1.2 ∧ y = z.2) := by
  intro ht
  induction ht with
  | TTraceEnd hp _ => exact fun _ => TTraceEnd ⟨rfl,hp,rfl⟩ .nil
  | @TTraceStep _ _ _ k _ _ hs _ he ih =>
    intro h
    have hsub := subtrace.trans he h
    cases k with
    | some _ => cases hsub
    | none =>
      refine TTraceStepNone _ _ _ _ _ (SPLeftS (p := some SPLeft) hs rfl) ?_
      rintro ⟨⟨_,u⟩,_⟩ ⟨rfl,hu,rfl⟩
      exact ih u hu hsub
  | TTraceAll _ he ih =>
    intro h
    obtain ⟨a,ha⟩ := subtrace_all_nil_inv _ _ _ (subtrace.trans he h)
    exact ih a ha

@[rocq_alias dimsum.core.seq_product.seq_product_nil_r]
theorem seq_product_nil_r (m₁ : ModTrans.{s,e₁} EV₁) (m₂ : ModTrans.{s,e₂} EV₂)
    (x : m₁.m_state) (y : m₂.m_state) (P : m₂.m_state → Prop) (xs : Trace EV₂) :
    y ~{m₂, xs}~>ₜ P → xs ⊆ tnil →
    ((some SPRight,x),y) ~{seq_product_trans m₁ m₂, tnil}~>ₜ
      (fun z => z.1.1 = some SPRight ∧ x = z.1.2 ∧ P z.2) := by
  intro ht
  induction ht with
  | TTraceEnd hp _ => exact fun _ => TTraceEnd ⟨rfl,rfl,hp⟩ .nil
  | @TTraceStep _ _ _ k _ _ hs _ he ih =>
    intro h
    have hsub := subtrace.trans he h
    cases k with
    | some _ => cases hsub
    | none =>
      refine TTraceStepNone _ _ _ _ _ (SPRightS (p := some SPRight) hs rfl) ?_
      rintro ⟨⟨_,_⟩,v⟩ ⟨rfl,rfl,hv⟩
      exact ih v hv hsub
  | TTraceAll _ he ih =>
    intro h
    obtain ⟨a,ha⟩ := subtrace_all_nil_inv _ _ _ (subtrace.trans he h)
    exact ih a ha

@[rocq_alias dimsum.core.seq_product.mods_to_seq_product]
theorem mods_to_seq_product (m₁ : ModTrans.{s,e₁} EV₁) (m₂ : ModTrans.{s,e₂} EV₂)
    (x : m₁.m_state) (y : m₂.m_state) (xs : Trace (SeqProductEvent EV₁ EV₂))
    (ys : Trace EV₁) (zs : Trace EV₂) (p : SeqProductCase) :
    seq_product_rel p xs ys zs → x ~{m₁, ys}~>ₜ - → y ~{m₂, zs}~>ₜ - →
    ((p,x),y) ~{seq_product_trans m₁ m₂, xs}~>ₜ - := by
  intro hr
  induction hr generalizing x y with
  | SPR_nil he => exact fun _ _ => TTraceEnd trivial he
  | SPR_None _ he ih =>
    intro h₁ h₂
    refine thas_trace_mono' _ _ _ _ (TTraceStepSome _ _ _ _ _ _ SPNoneS ?_) he
    rintro _ rfl
    exact ih x y h₁ h₂
  | @SPR_cons_l k _ _ _ _ p _ he ih =>
    intro h₁ h₂
    have h := thas_trace_cons_inv _ _ m₁ x _ h₁
    refine thas_trace_mono' _ _ _ _ ?_ he
    refine thas_trace_trans tnil _ _ _ _ _ (seq_product_nil_l m₁ m₂ x y _ _ h .nil) ?_
    rintro ⟨⟨_,u⟩,_⟩ ⟨rfl,⟨P,hp,hc⟩,rfl⟩
    refine TTraceStepSome _ _ _ _ _ _ (SPLeftS (p := p) hp trivial) ?_
    rintro ⟨⟨_,v⟩,_⟩ ⟨rfl,hv,rfl⟩
    exact ih v y (hc v hv) h₂
  | @SPR_cons_r k _ _ _ _ p _ he ih =>
    intro h₁ h₂
    have h := thas_trace_cons_inv _ _ m₂ y _ h₂
    refine thas_trace_mono' _ _ _ _ ?_ he
    refine thas_trace_trans tnil _ _ _ _ _ (seq_product_nil_r m₁ m₂ x y _ _ h .nil) ?_
    rintro ⟨⟨_,_⟩,v⟩ ⟨rfl,rfl,⟨P,hp,hc⟩⟩
    refine TTraceStepSome _ _ _ _ _ _ (SPRightS (p := p) hp trivial) ?_
    rintro ⟨⟨_,_⟩,w⟩ ⟨rfl,rfl,hw⟩
    exact ih x w h₁ (hc w hw)
  | SPR_ex1 _ ih =>
    intro h₁ h₂
    have h := thas_trace_ex_inv _ _ m₁ x _ h₁
    refine thas_trace_trans tnil _ _ _ _ _ (seq_product_nil_l m₁ m₂ x y _ _ h .nil) ?_
    rintro ⟨⟨_,u⟩,_⟩ ⟨rfl,⟨a,ha⟩,rfl⟩
    exact ih a u y ha h₂
  | SPR_ex2 _ ih =>
    intro h₁ h₂
    have h := thas_trace_ex_inv _ _ m₂ y _ h₂
    refine thas_trace_trans tnil _ _ _ _ _ (seq_product_nil_r m₁ m₂ x y _ _ h .nil) ?_
    rintro ⟨⟨_,_⟩,v⟩ ⟨rfl,rfl,⟨a,ha⟩⟩
    exact ih a x v h₁ ha
  | SPR_all1 a _ ih =>
    exact fun h₁ h₂ => ih x y (thas_trace_all_inv _ _ _ _ _ h₁ a) h₂
  | SPR_all2 a _ ih =>
    exact fun h₁ h₂ => ih x y h₁ (thas_trace_all_inv _ _ _ _ _ h₂ a)
  | SPR_all _ he ih =>
    exact fun h₁ h₂ => thas_trace_mono' _ _ _ _ (thas_trace_all _ _ _ _ fun a => ih a x y h₁ h₂) he

@[rocq_alias dimsum.core.seq_product.seq_product_mod_trefines]
theorem seq_product_mod_trefines (m₁ m₁' : Module.{s,e₁} EV₁) (m₂ m₂' : Module.{s,e₂} EV₂)
    (p : SeqProductCase) [VisNoAng m₁.m_trans] [VisNoAng m₂.m_trans] :
    trefines m₁ m₁' → trefines m₂ m₂' →
    trefines (seq_product_mod m₁ m₂ p) (seq_product_mod m₁' m₂' p) := by
  rintro ⟨h₁⟩ ⟨h₂⟩
  constructor
  intro xs ht
  obtain ⟨⟨ys,zs⟩,hr,hy,hz⟩ := seq_product_to_mods m₁.m_trans m₂.m_trans _ _ _ ht
  exact mods_to_seq_product _ _ _ _ _ _ _ _ hr (h₁ ys hy) (h₂ zs hz)

/-! ## Operational rules (241–315) -/

@[rocq_alias dimsum.core.seq_product.seq_product_trans_step_None_i]
instance seq_product_trans_step_None_i (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂)
    (x : m₁.m_state) (y : m₂.m_state) :
    TStepI (seq_product_trans m₁ m₂) ((none,x),y)
      (fun G => ∀ p, G true (some (SPENone p)) (fun G' => G' ((p,x),y))) where
  tstepi_proof _ hg := by
    apply steps_impl_step_end
    intro k Q hs
    cases hs with
    | @SPNoneS _ _ p => exact ⟨true,_,hg p,id,fun _ h => ⟨_,rfl,h⟩⟩

@[rocq_alias dimsum.core.seq_product.seq_product_trans_step_l_i]
instance seq_product_trans_step_l_i (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂)
    (x : m₁.m_state) (y : m₂.m_state) (P) [h : TStepI m₁ x P] :
    TStepI (seq_product_trans m₁ m₂) ((some SPLeft,x),y) (fun G => P (fun b κ Q =>
      ∀ p, (match κ with | none => p = some SPLeft | some _ => True) →
        G b (κ.map fun e => SPELeft e p) (fun G' => Q (fun z => G' ((p,z),y))))) where
  tstepi_proof _ hp := by
    refine steps_impl_submodule m₁ (seq_product_trans m₁ m₂) (fun u => ((some SPLeft,u),y))
      x _ _ (h.tstepi_proof _ hp) ?_ ?_
    · rintro b u ⟨b',Q,hg,hb,hg'⟩
      refine ⟨b',_,hg (some SPLeft) rfl,hb,?_⟩
      intro R hr
      obtain ⟨_,rfl,h'⟩ := hg' _ hr
      exact ⟨_,rfl,h'⟩
    intro u k Q hs
    cases hs with
    | @SPLeftS e _ _ p R hs he =>
      refine ⟨e,R,hs,?_,?_⟩
      · rintro ⟨b,P',hg,hb,hg'⟩
        refine ⟨b,_,hg p (by cases e <;> exact he),hb,?_⟩
        intro S' hs'
        obtain ⟨v,hv,hv'⟩ := hg' _ hs'
        exact ⟨((p,v),y),⟨rfl,hv,rfl⟩,hv'⟩
      · rintro rfl
        change p = some SPLeft at he
        subst p
        exact ⟨rfl,fun _ hv => ⟨rfl,hv,rfl⟩⟩

@[rocq_alias dimsum.core.seq_product.seq_product_trans_step_r_i]
instance seq_product_trans_step_r_i (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂)
    (x : m₁.m_state) (y : m₂.m_state) (P) [h : TStepI m₂ y P] :
    TStepI (seq_product_trans m₁ m₂) ((some SPRight,x),y) (fun G => P (fun b κ Q =>
      ∀ p, (match κ with | none => p = some SPRight | some _ => True) →
        G b (κ.map fun e => SPERight e p) (fun G' => Q (fun z => G' ((p,x),z))))) where
  tstepi_proof _ hp := by
    refine steps_impl_submodule m₂ (seq_product_trans m₁ m₂) (fun u => ((some SPRight,x),u))
      y _ _ (h.tstepi_proof _ hp) ?_ ?_
    · rintro b u ⟨b',Q,hg,hb,hg'⟩
      refine ⟨b',_,hg (some SPRight) rfl,hb,?_⟩
      intro R hr
      obtain ⟨_,rfl,h'⟩ := hg' _ hr
      exact ⟨_,rfl,h'⟩
    intro u k Q hs
    cases hs with
    | @SPRightS e _ _ p R hs he =>
      refine ⟨e,R,hs,?_,?_⟩
      · rintro ⟨b,P',hg,hb,hg'⟩
        refine ⟨b,_,hg p (by cases e <;> exact he),hb,?_⟩
        intro S' hs'
        obtain ⟨v,hv,hv'⟩ := hg' _ hs'
        exact ⟨((p,x),v),⟨rfl,rfl,hv⟩,hv'⟩
      · rintro rfl
        change p = some SPRight at he
        subst p
        exact ⟨rfl,fun _ hv => ⟨rfl,rfl,hv⟩⟩

@[rocq_alias dimsum.core.seq_product.seq_product_trans_step_None_s]
instance seq_product_trans_step_None_s (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂)
    (x : m₁.m_state) (y : m₂.m_state) :
    TStepS (seq_product_trans m₁ m₂) ((none,x),y)
      (fun G => ∃ p, G (some (SPENone p)) (fun G' => G' ((p,x),y))) where
  tsteps_proof _ hp := by
    obtain ⟨p,hg⟩ := hp
    refine ⟨_,_,hg,?_⟩
    intro Q h
    refine steps_spec_step_end _ _ _ _ _ SPNoneS ?_
    rintro _ rfl
    exact h

@[rocq_alias dimsum.core.seq_product.seq_product_trans_step_l_s]
instance seq_product_trans_step_l_s (m₁ : ModTrans.{s,e₁} EV₁) (m₂ : ModTrans.{s,e₂} EV₂)
    (x : m₁.m_state) (y : m₂.m_state) (P) [h : TStepS m₁ x P] :
    TStepS (seq_product_trans m₁ m₂) ((some SPLeft,x),y) (fun G => P (fun κ Q =>
      ∃ p, (match κ with | none => p = some SPLeft | some _ => True) ∧
        G (κ.map fun e => SPELeft e p) (fun G' => Q (fun z => G' ((p,z),y))))) where
  tsteps_proof _ hp := by
    obtain ⟨k,Q,⟨p,he,hg⟩,hg'⟩ := h.tsteps_proof _ hp
    refine ⟨_,_,hg,?_⟩
    intro R hr
    have ht := steps_spec_has_trace_1 m₁ x k _ (hg' _ hr)
    apply steps_spec_has_trace_elim
    refine thas_trace_mono _ _ _ _ _ (seq_product_nil_l m₁ m₂ x y _ _ ht .nil) .nil ?_
    rintro ⟨⟨_,u⟩,_⟩ ⟨rfl,hu,rfl⟩
    cases k with
    | none =>
      change p = some SPLeft at he
      subst p
      exact steps_spec_end _ _ _ hu
    | some a =>
      obtain ⟨L,hl,hc⟩ := hu
      refine steps_spec_step_end _ _ _ _ _ (SPLeftS (p := p) hl trivial) ?_
      rintro ⟨⟨_,v⟩,_⟩ ⟨rfl,hv,rfl⟩
      exact hc v hv

@[rocq_alias dimsum.core.seq_product.seq_product_trans_step_r_s]
instance seq_product_trans_step_r_s (m₁ : ModTrans.{s,e₁} EV₁) (m₂ : ModTrans.{s,e₂} EV₂)
    (x : m₁.m_state) (y : m₂.m_state) (P) [h : TStepS m₂ y P] :
    TStepS (seq_product_trans m₁ m₂) ((some SPRight,x),y) (fun G => P (fun κ Q =>
      ∃ p, (match κ with | none => p = some SPRight | some _ => True) ∧
        G (κ.map fun e => SPERight e p) (fun G' => Q (fun z => G' ((p,x),z))))) where
  tsteps_proof _ hp := by
    obtain ⟨k,Q,⟨p,he,hg⟩,hg'⟩ := h.tsteps_proof _ hp
    refine ⟨_,_,hg,?_⟩
    intro R hr
    have ht := steps_spec_has_trace_1 m₂ y k _ (hg' _ hr)
    apply steps_spec_has_trace_elim
    refine thas_trace_mono _ _ _ _ _ (seq_product_nil_r m₁ m₂ x y _ _ ht .nil) .nil ?_
    rintro ⟨⟨_,_⟩,u⟩ ⟨rfl,rfl,hu⟩
    cases k with
    | none =>
      change p = some SPRight at he
      subst p
      exact steps_spec_end _ _ _ hu
    | some a =>
      obtain ⟨L,hl,hc⟩ := hu
      refine steps_spec_step_end _ _ _ _ _ (SPRightS (p := p) hl trivial) ?_
      rintro ⟨⟨_,_⟩,v⟩ ⟨rfl,rfl,hv⟩
      exact hc v hv

/-! ## Sequential event mapper (317–393) -/

-- The control state can occupy the common module-state universe,
-- including a larger level than that of the received events.
@[rocq_alias dimsum.core.seq_product.seq_map_case]
inductive SeqMapCase (EV₁ : Type e₁) : Type (max s e₁) where
  | SMProg
  | SMProgRecv (e : EV₁)
  | SMFilter
  | SMFilterRecv (e : EV₁)

attribute [rocq_alias dimsum.core.seq_product.SMProg] SeqMapCase.SMProg
attribute [rocq_alias dimsum.core.seq_product.SMProgRecv] SeqMapCase.SMProgRecv
attribute [rocq_alias dimsum.core.seq_product.SMFilter] SeqMapCase.SMFilter
attribute [rocq_alias dimsum.core.seq_product.SMFilterRecv] SeqMapCase.SMFilterRecv
export SeqMapCase (SMProg SMProgRecv SMFilter SMFilterRecv)

@[rocq_alias dimsum.core.seq_product.seq_map_case_inhabited]
instance seq_map_case_inhabited : Inhabited (SeqMapCase.{s,e₁} EV₁) := ⟨SMProg⟩

@[rocq_alias dimsum.core.seq_product.sm_event]
inductive SMEvent (EV₁ : Type e₁) (EV₂ : Type e₂) where
  | SMERecv (e : EV₁)
  | SMEEmit (e : EV₂)
  | SMEReturn (e : Option EV₁)

attribute [rocq_alias dimsum.core.seq_product.SMERecv] SMEvent.SMERecv
attribute [rocq_alias dimsum.core.seq_product.SMEEmit] SMEvent.SMEEmit
attribute [rocq_alias dimsum.core.seq_product.SMEReturn] SMEvent.SMEReturn
export SMEvent (SMERecv SMEEmit SMEReturn)

@[rocq_alias dimsum.core.seq_product.seq_map_filter]
inductive seq_map_filter : SeqMapCase.{s,e₁} EV₁ →
    SeqProductEvent EV₁ (SMEvent EV₁ EV₂) → Option EV₂ → SeqMapCase.{s,e₁} EV₁ → Bool → Prop where
  | SeqMapToFilter {e} :
      seq_map_filter SMProg (SPELeft e (some SPRight)) none (SMFilterRecv e) true
  | SeqMapFilterRecv {e} :
      seq_map_filter (SMFilterRecv e) (SPERight (SMERecv e) (some SPRight)) none SMFilter true
  | SeqMapFilterOut {e} :
      seq_map_filter SMFilter (SPERight (SMEEmit e) (some SPRight)) (some e) SMFilter true
  | SeqMapFilterToProg {e} :
      seq_map_filter SMFilter (SPERight (SMEReturn e) (some SPLeft)) none
        (match e with | some a => SMProgRecv a | none => SMProg) true
  | SeqMapProgRecv {e} :
      seq_map_filter (SMProgRecv e) (SPELeft e (some SPLeft)) none SMProg true

attribute [rocq_alias dimsum.core.seq_product.SeqMapToFilter] seq_map_filter.SeqMapToFilter
attribute [rocq_alias dimsum.core.seq_product.SeqMapFilterRecv] seq_map_filter.SeqMapFilterRecv
attribute [rocq_alias dimsum.core.seq_product.SeqMapFilterOut] seq_map_filter.SeqMapFilterOut
attribute [rocq_alias dimsum.core.seq_product.SeqMapFilterToProg] seq_map_filter.SeqMapFilterToProg
attribute [rocq_alias dimsum.core.seq_product.SeqMapProgRecv] seq_map_filter.SeqMapProgRecv
export seq_map_filter (SeqMapToFilter SeqMapFilterRecv SeqMapFilterOut SeqMapFilterToProg SeqMapProgRecv)

universe t

@[rocq_alias dimsum.core.seq_product.seq_map_state_trans]
abbrev seq_map_state_trans (m : ModTrans.{s,e₁} EV₁) (f : ModTrans.{t,max e₁ e₂} (SMEvent EV₁ EV₂))
    (σ : (SeqMapCase.{max s t,e₁} EV₁ × m.m_state) × f.m_state) :=
  ((((match σ.1.1 with
        | SMProg | SMProgRecv _ => some SPLeft
        | SMFilter | SMFilterRecv _ => some SPRight),σ.1.2),σ.2),(σ.1.1,true))

@[rocq_alias dimsum.core.seq_product.seq_map_state_trans_inj]
instance seq_map_state_trans_inj (m : ModTrans EV₁) (f : ModTrans (SMEvent EV₁ EV₂)) :
    Inj Eq Eq (seq_map_state_trans m f) where
  inj := by
    rintro ⟨⟨p,x⟩,y⟩ ⟨⟨q,z⟩,w⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain ⟨h₃,rfl⟩ := Prod.mk.inj h₁
    obtain ⟨_,rfl⟩ := Prod.mk.inj h₃
    obtain ⟨rfl,_⟩ := Prod.mk.inj h₂
    rfl

@[rocq_alias dimsum.core.seq_product.seq_map_trans, instance_reducible]
def seq_map_trans (m : ModTrans.{s,e₁} EV₁) (f : ModTrans.{t,max e₁ e₂} (SMEvent EV₁ EV₂)) :
    ModTrans EV₂ :=
  state_transform_trans (map_trans (seq_product_trans m f) (seq_map_filter.{max s t,e₁,e₂}))
    (fun x y => y = seq_map_state_trans m f x)

@[rocq_alias dimsum.core.seq_product.seq_map_trans_transform_wf]
instance seq_map_trans_transform_wf (m : ModTrans.{s,e₁} EV₁)
    (f : ModTrans.{t,max e₁ e₂} (SMEvent EV₁ EV₂)) :
    StateTransformWf
      (map_trans (seq_product_trans m f) (seq_map_filter.{max s t,e₁,e₂}))
      (fun x y => y = seq_map_state_trans m f x) where
  stwf_fun _ _ _ h g := h.trans g.symm
  stwf_exist := by
    rintro ⟨⟨p,x⟩,y⟩ z ⟨⟨⟨q,u⟩,v⟩,r,ok⟩ k P hs hp hz
    refine ⟨((r,u),v),?_⟩
    change (product_trans (seq_product_trans m f)
      (map_mod_trans (seq_map_filter.{max s t,e₁,e₂} (EV₁ := EV₁) (EV₂ := EV₂)))).m_state → Prop at P
    cases hs with
    | FilterStep hs hr =>
      cases hs with
      | @ProductStepL e _ _ Q hs =>
        cases e with
        | some _ => cases hr
        | none =>
          obtain ⟨hs',he⟩ := hp
          obtain ⟨hz₁,hz₂⟩ := Prod.mk.inj hz
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (he.symm.trans hz₂)
          generalize hevent : (none : Option (SeqProductEvent EV₁ (SMEvent EV₁ EV₂))) = k' at hs
          cases hs with
          | SPNoneS => cases hevent
          | @SPLeftS e _ _ p' _ h hc =>
            cases e with
            | some _ => cases hevent
            | none =>
              have side := (Prod.mk.inj (Prod.mk.inj hz₁).1).1
              exact congrArg (fun a => (((a,u),v),(_,true)))
                (hs'.1.symm.trans (hc.trans side))
          | @SPRightS e _ _ p' _ h hc =>
            cases e with
            | some _ => cases hevent
            | none =>
              have side := (Prod.mk.inj (Prod.mk.inj hz₁).1).1
              exact congrArg (fun a => (((a,u),v),(_,true)))
                (hs'.1.symm.trans (hc.trans side))
      | ProductStepR hs =>
        cases hs with
        | MapS _ => cases hr
        | MapUbS => cases hz
      | @ProductStepBoth e _ _ _ _ _ hs hf =>
        cases hf with
        | @MapS _ e' out r' ok' hf =>
          change some (e',out) = some (e,k) at hr
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr)
          obtain ⟨hs',he⟩ := hp
          cases he
          generalize hevent : some e' = k' at hs
          cases hs with
          | SPNoneS => cases hevent; cases hf
          | @SPLeftS k _ _ p' _ _ _ | @SPRightS k _ _ p' _ _ _ =>
            cases k with
            | none => cases hevent
            | some e =>
              cases hevent
              have hq : p' = q := hs'.1
              subst q
              cases hf <;> try rfl
              all_goals split <;> rfl

@[rocq_alias dimsum.core.seq_product.seq_map_vis_no_all]
instance seq_map_vis_no_all (m : ModTrans.{s,e₁} EV₁) (f : ModTrans.{t,max e₁ e₂} (SMEvent EV₁ EV₂))
    [VisNoAng m] [VisNoAng f] : VisNoAng (seq_map_trans m f) := by
  apply mod_state_transform_vis_no_all
  rintro x e P ⟨⟨⟨p,u⟩,v⟩,q,ok⟩ hs hp
  refine ⟨((q,u),v),?_⟩
  suffices h : (((p,u),v),(q,ok)) = seq_map_state_trans m f ((q,u),v) by
    intro z
    constructor
    · exact fun hz => Inj.inj (R := Eq) (S := Eq) (f := seq_map_state_trans m f) _ _ (h.symm.trans hz)
    · rintro rfl
      exact h
  change (product_trans (seq_product_trans m f)
    (map_mod_trans (seq_map_filter.{max s t,e₁,e₂} (EV₁ := EV₁) (EV₂ := EV₂)))).m_state → Prop at P
  cases hs with
  | FilterStep hs hr =>
    cases hs with
    | @ProductStepL k _ _ _ _ => cases k <;> cases hr
    | ProductStepR h =>
      cases h with
      | MapS _ => cases hr
      | MapUbS => cases hr
    | @ProductStepBoth a _ _ _ _ _ h hf =>
      cases hf with
      | @MapS _ a' out q' ok' hf =>
        change some (a',out) = some (a,some e) at hr
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr)
        obtain ⟨hp,he⟩ := hp
        cases he
        cases hf
        generalize hk : some (SPERight (SMEEmit e) (some SPRight) : SeqProductEvent EV₁
          (SMEvent EV₁ EV₂)) = k at h
        cases h with
        | SPNoneS => cases hk
        | @SPLeftS k _ _ _ _ _ _ => cases k <;> cases hk
        | @SPRightS k _ _ next _ _ _ =>
          cases k with
          | none => cases hk
          | some a =>
            have hp' : next = p := hp.1
            subst p
            cases hk
            rfl

@[rocq_alias dimsum.core.seq_product.seq_map_mod]
abbrev seq_map_mod (m : Module.{s,e₁} EV₁) (f : Module.{t,max e₁ e₂} (SMEvent EV₁ EV₂))
    (p : SeqMapCase.{max s t,e₁} EV₁) : Module EV₂ :=
  ⟨seq_map_trans m.m_trans f.m_trans,((p,m.m_init),f.m_init)⟩

@[rocq_alias dimsum.core.seq_product.seq_map_mod_trefines]
theorem seq_map_mod_trefines (m₁ m₂ : Module.{max s e₁ e₂,e₁} EV₁)
    (f : Module.{max s e₁ e₂,max e₁ e₂} (SMEvent EV₁ EV₂))
    (p : SeqMapCase.{max s e₁ e₂,e₁} EV₁) [VisNoAng m₁.m_trans] [VisNoAng f.m_trans] :
    trefines m₁ m₂ → trefines (seq_map_mod m₁ f p) (seq_map_mod m₂ f p) := by
  intro h
  let side := (seq_map_state_trans m₁.m_trans f.m_trans ((p,m₁.m_init),f.m_init)).1.1.1
  let F := seq_map_filter.{max s e₁ e₂,e₁,e₂} (EV₁ := EV₁) (EV₂ := EV₂)
  refine state_transform_mod_trefines.{max s e₁,e₂}
    (map_mod (seq_product_mod m₁ f side) F p) (map_mod (seq_product_mod m₂ f side) F p)
    (fun x y => y = seq_map_state_trans m₁.m_trans f.m_trans x)
    (fun x y => y = seq_map_state_trans m₂.m_trans f.m_trans x) _ _ ?_ rfl rfl
  exact map_mod_trefines.{max s e₁,max e₁ e₂,e₂} _ _ F p
    (seq_product_mod_trefines m₁ m₂ f f side h (trefines.refl _))

/-! ## Operational rules for the mapper (419–560) -/

-- These are the two shared inversions of the underlying transition
-- and map steps. The link implementation rules use the same inversions.
theorem map_seq_left_inv {S E : Type _} (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂)
    (F : map_mod_fn (SeqProductEvent EV₁ EV₂) E S) (x : m₁.m_state) (y : m₂.m_state)
    (r : S) (k : Option E) (Q : (map_trans (seq_product_trans m₁ m₂) F).m_state → Prop) :
    (map_trans (seq_product_trans m₁ m₂) F).m_step (((some SPLeft,x),y),(r,true)) k Q →
    (∃ P, m₁.m_step x none P ∧ k = none ∧
      ∀ z, P z → Q (((some SPLeft,z),y),(r,true))) ∨
    ∃ a P p r' ok, m₁.m_step x (some a) P ∧ F r (SPELeft a p) k r' ok ∧
      ∀ z, P z → Q (((p,z),y),(r',ok)) := by
  intro hs
  change (product_trans (seq_product_trans m₁ m₂) (map_mod_trans F)).m_state → Prop at Q
  cases hs with
  | FilterStep hs hr =>
    cases hs with
    | ProductStepL h =>
      cases h with
      | @SPLeftS e _ _ p P h he =>
        cases e with
        | some _ => cases hr
        | none =>
          change p = some SPLeft at he
          subst p
          exact .inl ⟨P,h,hr,fun z hz => ⟨⟨rfl,hz,rfl⟩,rfl⟩⟩
    | ProductStepR h => cases h with | MapS _ => cases hr
    | @ProductStepBoth a _ _ _ _ _ h hf =>
      cases hf with
      | @MapS _ a' out r' ok hf =>
        change some (a',out) = some (a,k) at hr
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr)
        generalize hk : some a' = l at h
        cases h with
        | @SPLeftS e _ _ p P h _ =>
          cases e with
          | none => cases hk
          | some e =>
            cases hk
            exact .inr ⟨e,P,p,r',ok,h,hf,fun z hz => ⟨⟨rfl,hz,rfl⟩,rfl⟩⟩

theorem map_seq_right_inv {S E : Type _} (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂)
    (F : map_mod_fn (SeqProductEvent EV₁ EV₂) E S) (x : m₁.m_state) (y : m₂.m_state)
    (r : S) (k : Option E) (Q : (map_trans (seq_product_trans m₁ m₂) F).m_state → Prop) :
    (map_trans (seq_product_trans m₁ m₂) F).m_step (((some SPRight,x),y),(r,true)) k Q →
    (∃ P, m₂.m_step y none P ∧ k = none ∧
      ∀ z, P z → Q (((some SPRight,x),z),(r,true))) ∨
    ∃ a P p r' ok, m₂.m_step y (some a) P ∧ F r (SPERight a p) k r' ok ∧
      ∀ z, P z → Q (((p,x),z),(r',ok)) := by
  intro hs
  change (product_trans (seq_product_trans m₁ m₂) (map_mod_trans F)).m_state → Prop at Q
  cases hs with
  | FilterStep hs hr =>
    cases hs with
    | ProductStepL h =>
      cases h with
      | @SPRightS e _ _ p P h he =>
        cases e with
        | some _ => cases hr
        | none =>
          change p = some SPRight at he
          subst p
          exact .inl ⟨P,h,hr,fun z hz => ⟨⟨rfl,rfl,hz⟩,rfl⟩⟩
    | ProductStepR h => cases h with | MapS _ => cases hr
    | @ProductStepBoth a _ _ _ _ _ h hf =>
      cases hf with
      | @MapS _ a' out r' ok hf =>
        change some (a',out) = some (a,k) at hr
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr)
        generalize hk : some a' = l at h
        cases h with
        | @SPRightS e _ _ p P h _ =>
          cases e with
          | none => cases hk
          | some e =>
            cases hk
            exact .inr ⟨e,P,p,r',ok,h,hf,fun z hz => ⟨⟨rfl,rfl,hz⟩,rfl⟩⟩

@[rocq_alias dimsum.core.seq_product.seq_map_trans_step_filter_i]
instance (priority := 960) seq_map_trans_step_filter_i (m : ModTrans EV₁)
    (f : ModTrans (SMEvent EV₁ EV₂)) (σ : m.m_state) (σf : f.m_state) (P) [h : TStepI f σf P] :
    TStepI (seq_map_trans m f) ((SMFilter,σ),σf) (fun G => P (fun b κ Q =>
      match κ with
      | none => G b none (fun G' => Q (fun x => G' ((SMFilter,σ),x)))
      | some (SMEEmit e) => G b (some e) (fun G' => Q (fun x => G' ((SMFilter,σ),x)))
      | some (SMEReturn e) => G b none (fun G' => Q (fun x =>
          G' (((match e with | some a => SMProgRecv a | none => SMProg),σ),x)))
      | _ => True)) where
  tstepi_proof _ hp := by
    refine steps_impl_submodule f (seq_map_trans m f) (fun x => ((SMFilter,σ),x)) σf _ _
      (h.tstepi_proof _ hp) ?_ ?_
    · rintro b y ⟨a,Q,hg,hb,hg'⟩
      refine ⟨a,_,hg,hb,?_⟩
      intro R hr
      obtain ⟨_,rfl,h'⟩ := hg' _ hr
      exact ⟨_,rfl,h'⟩
    intro x k Q hs
    cases hs with
    | StateTransformStep hs he =>
      subst_vars
      rcases map_seq_right_inv m f seq_map_filter σ x SMFilter k _ hs with
        ⟨R,hstep,rfl,hq⟩ | ⟨a,R,p,r,ok,hstep,hf,hq⟩
      · refine ⟨none,R,hstep,?_,fun _ => ⟨rfl,fun y hy => ⟨_,rfl,hq y hy⟩⟩⟩
        rintro ⟨a,L,hg,hb,hg'⟩
        refine ⟨a,_,hg,hb,?_⟩
        intro S hS
        obtain ⟨y,hy,h'⟩ := hg' _ hS
        exact ⟨((SMFilter,σ),y),⟨_,rfl,hq y hy⟩,h'⟩
      · refine ⟨some a,R,hstep,?_,by intro he; cases he⟩
        rintro ⟨b,L,hg,hb,hg'⟩
        cases hf with
        | SeqMapFilterOut =>
          refine ⟨b,_,hg,hb,?_⟩
          intro S hS
          obtain ⟨y,hy,h'⟩ := hg' _ hS
          exact ⟨((SMFilter,σ),y),⟨_,rfl,hq y hy⟩,h'⟩
        | @SeqMapFilterToProg e =>
          refine ⟨b,_,hg,hb,?_⟩
          intro S hS
          obtain ⟨y,hy,h'⟩ := hg' _ hS
          cases e with
          | some e => exact ⟨((SMProgRecv e,σ),y),⟨_,rfl,hq y hy⟩,h'⟩
          | none => exact ⟨((SMProg,σ),y),⟨_,rfl,hq y hy⟩,h'⟩

@[rocq_alias dimsum.core.seq_product.seq_map_trans_step_filter_recv_i]
instance (priority := 960) seq_map_trans_step_filter_recv_i (m : ModTrans EV₁)
    (f : ModTrans (SMEvent EV₁ EV₂)) (σ : m.m_state) (σf : f.m_state) (P) [h : TStepI f σf P] (e : EV₁) :
    TStepI (seq_map_trans m f) ((SMFilterRecv e,σ),σf) (fun G => P (fun b κ Q =>
      match κ with
      | some e' => SMERecv e = e' → G b none (fun G' => Q (fun x => G' ((SMFilter,σ),x)))
      | none => G b none (fun G' => Q (fun x => G' ((SMFilterRecv e,σ),x))))) where
  tstepi_proof _ hp := by
    refine steps_impl_submodule f (seq_map_trans m f) (fun x => ((SMFilterRecv e,σ),x)) σf _ _
      (h.tstepi_proof _ hp) ?_ ?_
    · rintro b y ⟨a,Q,hg,hb,hg'⟩
      refine ⟨a,_,hg,hb,?_⟩
      intro R hr
      obtain ⟨_,rfl,h'⟩ := hg' _ hr
      exact ⟨_,rfl,h'⟩
    intro x k Q hs
    cases hs with
    | StateTransformStep hs he =>
      subst_vars
      rcases map_seq_right_inv m f seq_map_filter σ x (SMFilterRecv e) k _ hs with
        ⟨R,hstep,rfl,hq⟩ | ⟨a,R,p,r,ok,hstep,hf,hq⟩
      · refine ⟨none,R,hstep,?_,fun _ => ⟨rfl,fun y hy => ⟨_,rfl,hq y hy⟩⟩⟩
        rintro ⟨a,L,hg,hb,hg'⟩
        refine ⟨a,_,hg,hb,?_⟩
        intro S hS
        obtain ⟨y,hy,h'⟩ := hg' _ hS
        exact ⟨((SMFilterRecv e,σ),y),⟨_,rfl,hq y hy⟩,h'⟩
      · refine ⟨some a,R,hstep,?_,by intro he; cases he⟩
        rintro ⟨b,L,hg,hb,hg'⟩
        cases hf
        refine ⟨b,_,hg rfl,hb,?_⟩
        intro S hS
        obtain ⟨y,hy,h'⟩ := hg' _ hS
        exact ⟨((SMFilter,σ),y),⟨_,rfl,hq y hy⟩,h'⟩

@[rocq_alias dimsum.core.seq_product.seq_map_trans_step_prog_i]
instance (priority := 960) seq_map_trans_step_prog_i (m : ModTrans EV₁)
    (f : ModTrans (SMEvent EV₁ EV₂)) (σ : m.m_state) (σf : f.m_state) (P) [h : TStepI m σ P] :
    TStepI (seq_map_trans m f) ((SMProg,σ),σf) (fun G => P (fun b κ Q =>
      G b none (fun G' => Q (fun x => match κ with
        | some e => G' ((SMFilterRecv e,x),σf)
        | none => G' ((SMProg,x),σf))))) where
  tstepi_proof _ hp := by
    refine steps_impl_submodule m (seq_map_trans m f) (fun x => ((SMProg,x),σf)) σ _ _
      (h.tstepi_proof _ hp) ?_ ?_
    · rintro b y ⟨a,Q,hg,hb,hg'⟩
      refine ⟨a,_,hg,hb,?_⟩
      intro R hr
      obtain ⟨_,rfl,h'⟩ := hg' _ hr
      exact ⟨_,rfl,h'⟩
    intro x k Q hs
    cases hs with
    | StateTransformStep hs he =>
      subst_vars
      rcases map_seq_left_inv m f seq_map_filter x σf (SMProg) k _ hs with
        ⟨R,hstep,rfl,hq⟩ | ⟨a,R,p,r,ok,hstep,hf,hq⟩
      · refine ⟨none,R,hstep,?_,fun _ => ⟨rfl,fun y hy => ⟨_,rfl,hq y hy⟩⟩⟩
        rintro ⟨a,L,hg,hb,hg'⟩
        refine ⟨a,_,hg,hb,?_⟩
        intro S hS
        obtain ⟨y,hy,h'⟩ := hg' _ hS
        exact ⟨((SMProg,y),σf),⟨_,rfl,hq y hy⟩,h'⟩
      · refine ⟨some a,R,hstep,?_,by intro he; cases he⟩
        rintro ⟨b,L,hg,hb,hg'⟩
        cases hf
        refine ⟨b,_,hg,hb,?_⟩
        intro S hS
        obtain ⟨y,hy,h'⟩ := hg' _ hS
        exact ⟨((SMFilterRecv a,y),σf),⟨_,rfl,hq y hy⟩,h'⟩

@[rocq_alias dimsum.core.seq_product.seq_map_trans_step_prog_recv_i]
instance (priority := 960) seq_map_trans_step_prog_recv_i (m : ModTrans EV₁)
    (f : ModTrans (SMEvent EV₁ EV₂)) (σ : m.m_state) (σf : f.m_state) (P) [h : TStepI m σ P] (e : EV₁) :
    TStepI (seq_map_trans m f) ((SMProgRecv e,σ),σf) (fun G => P (fun b κ Q =>
      match κ with
      | some e' => e = e' → G b none (fun G' => Q (fun x => G' ((SMProg,x),σf)))
      | none => G b none (fun G' => Q (fun x => G' ((SMProgRecv e,x),σf))))) where
  tstepi_proof _ hp := by
    refine steps_impl_submodule m (seq_map_trans m f) (fun x => ((SMProgRecv e,x),σf)) σ _ _
      (h.tstepi_proof _ hp) ?_ ?_
    · rintro b y ⟨a,Q,hg,hb,hg'⟩
      refine ⟨a,_,hg,hb,?_⟩
      intro R hr
      obtain ⟨_,rfl,h'⟩ := hg' _ hr
      exact ⟨_,rfl,h'⟩
    intro x k Q hs
    cases hs with
    | StateTransformStep hs he =>
      subst_vars
      rcases map_seq_left_inv m f seq_map_filter x σf (SMProgRecv e) k _ hs with
        ⟨R,hstep,rfl,hq⟩ | ⟨a,R,p,r,ok,hstep,hf,hq⟩
      · refine ⟨none,R,hstep,?_,fun _ => ⟨rfl,fun y hy => ⟨_,rfl,hq y hy⟩⟩⟩
        rintro ⟨a,L,hg,hb,hg'⟩
        refine ⟨a,_,hg,hb,?_⟩
        intro S hS
        obtain ⟨y,hy,h'⟩ := hg' _ hS
        exact ⟨((SMProgRecv e,y),σf),⟨_,rfl,hq y hy⟩,h'⟩
      · refine ⟨some a,R,hstep,?_,by intro he; cases he⟩
        rintro ⟨b,L,hg,hb,hg'⟩
        cases hf
        refine ⟨b,_,hg rfl,hb,?_⟩
        intro S hS
        obtain ⟨y,hy,h'⟩ := hg' _ hS
        exact ⟨((SMProg,y),σf),⟨_,rfl,hq y hy⟩,h'⟩

@[rocq_alias dimsum.core.seq_product.seq_map_trans_step_filter_s]
instance (priority := 960) seq_map_trans_step_filter_s
    (m : ModTrans.{max s e₁ e₂,e₁} EV₁) (f : ModTrans.{max s e₁ e₂,max e₁ e₂} (SMEvent EV₁ EV₂))
    (σ : m.m_state) (σf : f.m_state) (P) [h : TStepS f σf P] :
    TStepS (seq_map_trans m f) ((SMFilter,σ),σf) (fun G => P (fun κ Q =>
      match κ with
      | none => G none (fun G' => Q (fun x => G' ((SMFilter,σ),x)))
      | some (SMEEmit e) => G (some e) (fun G' => Q (fun x => G' ((SMFilter,σ),x)))
      | some (SMEReturn e) => G none (fun G' => Q (fun x =>
          G' (((match e with | some a => SMProgRecv a | none => SMProg),σ),x)))
      | _ => False)) where
  tsteps_proof _ hp := by
    obtain ⟨k,Q,hg,hg'⟩ := h.tsteps_proof _ hp
    clear h
    have rule := state_transform_tstep_s
      (map_trans (seq_product_trans m f) seq_map_filter.{max s e₁ e₂,e₁,e₂})
      (seq_map_state_trans m f) ((SMFilter,σ),σf) _ (h :=
        map_trans_step_s.{max s e₁,max e₁ e₂,e₂} (seq_product_trans m f) seq_map_filter.{max s e₁ e₂,e₁,e₂}
          ((some SPRight,σ),σf) (SMFilter) _)
    cases k with
    | some k =>
      cases k with
      | SMERecv e => exact False.elim hg
      | SMEEmit e =>
        refine ⟨_,_,hg,?_⟩
        intro R hr
        have ht := hg' _ hr
        refine steps_spec_tstep_s _ _ _ _ (h := rule) ?_
        refine ⟨some (SMEEmit e),some SPRight,trivial,some e,SMFilter,true,SeqMapFilterOut,rfl,?_⟩
        refine steps_spec_mono _ _ _ _ _ ht ?_
        rintro y hy z he
        obtain rfl := Inj.inj (R := Eq) (S := Eq) (f := seq_map_state_trans m f)
          ((SMFilter,σ),y) z he
        exact hy
      | SMEReturn e =>
        refine ⟨_,_,hg,?_⟩
        intro R hr
        have ht := hg' _ hr
        refine steps_spec_tstep_s _ _ _ _ (h := rule) ?_
        refine ⟨some (SMEReturn e),some SPLeft,trivial,none,_,true,SeqMapFilterToProg,rfl,?_⟩
        refine steps_spec_mono _ _ _ _ _ ht ?_
        cases e with
        | none =>
          rintro y hy z he
          obtain rfl := Inj.inj (R := Eq) (S := Eq) (f := seq_map_state_trans m f)
            ((SMProg,σ),y) z he
          exact hy
        | some a =>
          rintro y hy z he
          obtain rfl := Inj.inj (R := Eq) (S := Eq) (f := seq_map_state_trans m f)
            ((SMProgRecv a,σ),y) z he
          exact hy
    | none =>
      refine ⟨_,_,hg,?_⟩
      intro R hr
      have ht := hg' _ hr
      refine steps_spec_tstep_s _ _ _ _ (h := rule) ?_
      refine ⟨none,some SPRight,rfl,none,SMFilter,true,⟨rfl,rfl,rfl⟩,rfl,?_⟩
      refine steps_spec_mono _ _ _ _ _ ht ?_
      rintro y hy z he
      obtain rfl := Inj.inj (R := Eq) (S := Eq) (f := seq_map_state_trans m f)
        ((SMFilter,σ),y) z he
      exact hy

@[rocq_alias dimsum.core.seq_product.seq_map_trans_step_filter_recv_s]
instance (priority := 960) seq_map_trans_step_filter_recv_s
    (m : ModTrans.{max s e₁ e₂,e₁} EV₁) (f : ModTrans.{max s e₁ e₂,max e₁ e₂} (SMEvent EV₁ EV₂))
    (σ : m.m_state) (σf : f.m_state) (P) [h : TStepS f σf P] (e : EV₁) :
    TStepS (seq_map_trans m f) ((SMFilterRecv e,σ),σf) (fun G => P (fun κ Q =>
      G none (fun G' => match κ with
        | some e' => SMERecv e = e' ∧ Q (fun x => G' ((SMFilter,σ),x))
        | none => Q (fun x => G' ((SMFilterRecv e,σ),x))))) where
  tsteps_proof _ hp := by
    obtain ⟨k,Q,hg,hg'⟩ := h.tsteps_proof _ hp
    refine ⟨none,_,hg,?_⟩
    intro R hr
    clear h
    have rule := state_transform_tstep_s
      (map_trans (seq_product_trans m f) seq_map_filter.{max s e₁ e₂,e₁,e₂})
      (seq_map_state_trans m f) ((SMFilterRecv e,σ),σf) _ (h :=
        map_trans_step_s.{max s e₁,max e₁ e₂,e₂} (seq_product_trans m f) seq_map_filter.{max s e₁ e₂,e₁,e₂}
          ((some SPRight,σ),σf) (SMFilterRecv e) _)
    refine steps_spec_tstep_s _ _ _ _ (h := rule) ?_
    cases k with
    | some a =>
      obtain ⟨rfl,hr⟩ := hr
      refine ⟨some (SMERecv e),some SPRight,trivial,none,SMFilter,true,SeqMapFilterRecv,rfl,?_⟩
      refine steps_spec_mono _ _ _ _ _ (hg' _ hr) ?_
      rintro y hy z he
      obtain rfl := Inj.inj (R := Eq) (S := Eq) (f := seq_map_state_trans m f)
        ((SMFilter,σ),y) z he
      exact hy
    | none =>
      refine ⟨none,some SPRight,rfl,none,SMFilterRecv e,true,⟨rfl,rfl,rfl⟩,rfl,?_⟩
      refine steps_spec_mono _ _ _ _ _ (hg' _ hr) ?_
      rintro y hy z he
      obtain rfl := Inj.inj (R := Eq) (S := Eq) (f := seq_map_state_trans m f)
        ((SMFilterRecv e,σ),y) z he
      exact hy

@[rocq_alias dimsum.core.seq_product.seq_map_trans_step_prog_s]
instance (priority := 960) seq_map_trans_step_prog_s
    (m : ModTrans.{max s e₁ e₂,e₁} EV₁) (f : ModTrans.{max s e₁ e₂,max e₁ e₂} (SMEvent EV₁ EV₂))
    (σ : m.m_state) (σf : f.m_state) (P) [h : TStepS m σ P] :
    TStepS (seq_map_trans m f) ((SMProg,σ),σf) (fun G => P (fun κ Q =>
      G none (fun G' => Q (fun x => match κ with
        | some e => G' ((SMFilterRecv e,x),σf)
        | none => G' ((SMProg,x),σf))))) where
  tsteps_proof _ hp := by
    obtain ⟨k,Q,hg,hg'⟩ := h.tsteps_proof _ hp
    refine ⟨none,_,hg,?_⟩
    intro R hr
    clear h
    have rule := state_transform_tstep_s
      (map_trans (seq_product_trans m f) seq_map_filter.{max s e₁ e₂,e₁,e₂})
      (seq_map_state_trans m f) ((SMProg,σ),σf) _ (h :=
        map_trans_step_s.{max s e₁,max e₁ e₂,e₂} (seq_product_trans m f) seq_map_filter.{max s e₁ e₂,e₁,e₂}
          ((some SPLeft,σ),σf) (SMProg) _)
    refine steps_spec_tstep_s _ _ _ _ (h := rule) ?_
    cases k with
    | some a =>
      refine ⟨some a,some SPRight,trivial,none,SMFilterRecv a,true,SeqMapToFilter,rfl,?_⟩
      refine steps_spec_mono _ _ _ _ _ (hg' _ hr) ?_
      rintro y hy z he
      obtain rfl := Inj.inj (R := Eq) (S := Eq) (f := seq_map_state_trans m f)
        ((SMFilterRecv a,y),σf) z he
      exact hy
    | none =>
      refine ⟨none,some SPLeft,rfl,none,SMProg,true,⟨rfl,rfl,rfl⟩,rfl,?_⟩
      refine steps_spec_mono _ _ _ _ _ (hg' _ hr) ?_
      rintro y hy z he
      obtain rfl := Inj.inj (R := Eq) (S := Eq) (f := seq_map_state_trans m f)
        ((SMProg,y),σf) z he
      exact hy

@[rocq_alias dimsum.core.seq_product.seq_map_trans_step_prog_recv_s]
instance (priority := 960) seq_map_trans_step_prog_recv_s
    (m : ModTrans.{max s e₁ e₂,e₁} EV₁) (f : ModTrans.{max s e₁ e₂,max e₁ e₂} (SMEvent EV₁ EV₂))
    (σ : m.m_state) (σf : f.m_state) (P) [h : TStepS m σ P] (e : EV₁) :
    TStepS (seq_map_trans m f) ((SMProgRecv e,σ),σf) (fun G => P (fun κ Q =>
      G none (fun G' => match κ with
        | some e' => e = e' ∧ Q (fun x => G' ((SMProg,x),σf))
        | none => Q (fun x => G' ((SMProgRecv e,x),σf))))) where
  tsteps_proof _ hp := by
    obtain ⟨k,Q,hg,hg'⟩ := h.tsteps_proof _ hp
    refine ⟨none,_,hg,?_⟩
    intro R hr
    clear h
    have rule := state_transform_tstep_s
      (map_trans (seq_product_trans m f) seq_map_filter.{max s e₁ e₂,e₁,e₂})
      (seq_map_state_trans m f) ((SMProgRecv e,σ),σf) _ (h :=
        map_trans_step_s.{max s e₁,max e₁ e₂,e₂} (seq_product_trans m f) seq_map_filter.{max s e₁ e₂,e₁,e₂}
          ((some SPLeft,σ),σf) (SMProgRecv e) _)
    refine steps_spec_tstep_s _ _ _ _ (h := rule) ?_
    cases k with
    | some a =>
      obtain ⟨rfl,hr⟩ := hr
      refine ⟨some e,some SPLeft,trivial,none,SMProg,true,SeqMapProgRecv,rfl,?_⟩
      refine steps_spec_mono _ _ _ _ _ (hg' _ hr) ?_
      rintro y hy z he
      obtain rfl := Inj.inj (R := Eq) (S := Eq) (f := seq_map_state_trans m f)
        ((SMProg,y),σf) z he
      exact hy
    | none =>
      refine ⟨none,some SPLeft,rfl,none,SMProgRecv e,true,⟨rfl,rfl,rfl⟩,rfl,?_⟩
      refine steps_spec_mono _ _ _ _ _ (hg' _ hr) ?_
      rintro y hy z he
      obtain rfl := Inj.inj (R := Eq) (S := Eq) (f := seq_map_state_trans m f)
        ((SMProgRecv e,y),σf) z he
      exact hy

end DimSum
