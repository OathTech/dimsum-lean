/-
DimSum, dimsum/product.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
import DimSum.SRefines
public import DimSum.Filter
import DimSum.Axioms

/-! Parallel product of transitions and relational event maps. -/

@[expose] public section

namespace DimSum

universe s e₁ e₂
variable {EV₁ : Type e₁} {EV₂ : Type e₂}

/-! ## Product steps (5–45) -/

@[rocq_alias dimsum.core.product.product_step]
inductive product_step (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂) :
    m₁.m_state × m₂.m_state → Option (Option EV₁ × Option EV₂) →
    (m₁.m_state × m₂.m_state → Prop) → Prop where
  | ProductStepL {e x y P} :
      m₁.m_step x e P →
      product_step m₁ m₂ (x,y) (match e with | some k => some (some k,none) | none => none)
        (fun z => P z.1 ∧ y = z.2)
  | ProductStepR {e x y P} :
      m₂.m_step y e P →
      product_step m₁ m₂ (x,y) (match e with | some k => some (none,some k) | none => none)
        (fun z => x = z.1 ∧ P z.2)
  | ProductStepBoth {e₁ e₂ x y P Q} :
      m₁.m_step x (some e₁) P → m₂.m_step y (some e₂) Q →
      product_step m₁ m₂ (x,y) (some (some e₁,some e₂)) (fun z => P z.1 ∧ Q z.2)

attribute [rocq_alias dimsum.core.product.ProductStepL] product_step.ProductStepL
attribute [rocq_alias dimsum.core.product.ProductStepR] product_step.ProductStepR
attribute [rocq_alias dimsum.core.product.ProductStepBoth] product_step.ProductStepBoth
export product_step (ProductStepL ProductStepR ProductStepBoth)

@[rocq_alias dimsum.core.product.product_trans, instance_reducible]
def product_trans (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂) :
    ModTrans (Option EV₁ × Option EV₂) :=
  ⟨product_step m₁ m₂⟩

@[rocq_alias dimsum.core.product.product_vis_no_all]
instance product_vis_no_all (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂) [VisNoAng m₁] [VisNoAng m₂] :
    VisNoAng (product_trans m₁ m₂) where
  vis_no_all := by
    rintro ⟨x,y⟩ k P h
    generalize he : some k = e at h
    cases h with
    | @ProductStepL e _ _ Q hs =>
      cases e with
      | none => cases he
      | some a =>
        obtain ⟨u,hu⟩ := vis_no_all (m := m₁) x a Q hs
        refine ⟨(u,y),?_⟩
        rintro ⟨x',y'⟩
        exact (and_congr (hu x') eq_comm).trans (iff_of_eq (Prod.mk.injEq _ _ _ _)).symm
    | @ProductStepR e _ _ Q hs =>
      cases e with
      | none => cases he
      | some a =>
        obtain ⟨v,hv⟩ := vis_no_all (m := m₂) y a Q hs
        refine ⟨(x,v),?_⟩
        rintro ⟨x',y'⟩
        exact (and_congr eq_comm (hv y')).trans (iff_of_eq (Prod.mk.injEq _ _ _ _)).symm
    | @ProductStepBoth a b _ _ Q R hs ht =>
      obtain ⟨u,hu⟩ := vis_no_all (m := m₁) x a Q hs
      obtain ⟨v,hv⟩ := vis_no_all (m := m₂) y b R ht
      refine ⟨(u,v),?_⟩
      rintro ⟨x',y'⟩
      exact (and_congr (hu x') (hv y')).trans (iff_of_eq (Prod.mk.injEq _ _ _ _)).symm

@[rocq_alias dimsum.core.product.product_mod]
abbrev product_mod (m₁ : Module EV₁) (m₂ : Module EV₂) : Module (Option EV₁ × Option EV₂) :=
  ⟨product_trans m₁.m_trans m₂.m_trans,(m₁.m_init,m₂.m_init)⟩

/-! ## Relating a product trace to its two components (47–254) -/

@[rocq_alias dimsum.core.product.mod_product_rel]
inductive mod_product_rel :
    Trace.{s,max e₁ e₂} (Option EV₁ × Option EV₂) →
      Trace.{s,e₁} EV₁ → Trace.{s,e₂} EV₂ → Prop where
  | MPR_nil {xs} :
      tnil ⊆ xs → mod_product_rel xs tnil tnil
  | MPR_ex1 {T f xs zs} :
      (∀ a, mod_product_rel xs (f a) zs) → mod_product_rel xs (tex T f) zs
  | MPR_ex2 {T f xs ys} :
      (∀ a, mod_product_rel xs ys (f a)) → mod_product_rel xs ys (tex T f)
  | MPR_all1 {T} (a : T) {f xs zs} :
      mod_product_rel xs (f a) zs → mod_product_rel xs (tall T f) zs
  | MPR_all2 {T} (a : T) {f xs ys} :
      mod_product_rel xs ys (f a) → mod_product_rel xs ys (tall T f)
  | MPR_all {T f xs ys zs} :
      (∀ a, mod_product_rel (f a) ys zs) → tall T f ⊆ xs → mod_product_rel xs ys zs
  | MPR_cons_l {k xs xs' ys zs} :
      mod_product_rel xs' ys zs → tcons (some k,none) xs' ⊆ xs →
      mod_product_rel xs (tcons k ys) zs
  | MPR_cons_r {k xs xs' ys zs} :
      mod_product_rel xs' ys zs → tcons (none,some k) xs' ⊆ xs →
      mod_product_rel xs ys (tcons k zs)
  | MPR_cons_both {k₁ k₂ xs xs' ys zs} :
      mod_product_rel xs' ys zs → tcons (some k₁,some k₂) xs' ⊆ xs →
      mod_product_rel xs (tcons k₁ ys) (tcons k₂ zs)

attribute [rocq_alias dimsum.core.product.MPR_nil] mod_product_rel.MPR_nil
attribute [rocq_alias dimsum.core.product.MPR_ex1] mod_product_rel.MPR_ex1
attribute [rocq_alias dimsum.core.product.MPR_ex2] mod_product_rel.MPR_ex2
attribute [rocq_alias dimsum.core.product.MPR_all1] mod_product_rel.MPR_all1
attribute [rocq_alias dimsum.core.product.MPR_all2] mod_product_rel.MPR_all2
attribute [rocq_alias dimsum.core.product.MPR_all] mod_product_rel.MPR_all
attribute [rocq_alias dimsum.core.product.MPR_cons_l] mod_product_rel.MPR_cons_l
attribute [rocq_alias dimsum.core.product.MPR_cons_r] mod_product_rel.MPR_cons_r
attribute [rocq_alias dimsum.core.product.MPR_cons_both] mod_product_rel.MPR_cons_both
export mod_product_rel (MPR_nil MPR_ex1 MPR_ex2 MPR_all1 MPR_all2 MPR_all MPR_cons_l
  MPR_cons_r MPR_cons_both)

@[rocq_alias dimsum.core.product.mod_product_rel_mono]
theorem mod_product_rel_mono (xs xs' : Trace (Option EV₁ × Option EV₂))
    (ys : Trace EV₁) (zs : Trace EV₂) :
    mod_product_rel xs ys zs → xs ⊆ xs' → mod_product_rel xs' ys zs := by
  intro h
  induction h generalizing xs' with
  | MPR_nil he => exact fun g => MPR_nil (subtrace.trans he g)
  | MPR_ex1 _ ih => exact fun g => MPR_ex1 fun a => ih a xs' g
  | MPR_ex2 _ ih => exact fun g => MPR_ex2 fun a => ih a xs' g
  | MPR_all1 a _ ih => exact fun g => MPR_all1 a (ih xs' g)
  | MPR_all2 a _ ih => exact fun g => MPR_all2 a (ih xs' g)
  | MPR_all h he _ => exact fun g => MPR_all h (subtrace.trans he g)
  | MPR_cons_l h he _ => exact fun g => MPR_cons_l h (subtrace.trans he g)
  | MPR_cons_r h he _ => exact fun g => MPR_cons_r h (subtrace.trans he g)
  | MPR_cons_both h he _ => exact fun g => MPR_cons_both h (subtrace.trans he g)

@[rocq_alias dimsum.core.product.tmod_product_to_mods]
theorem tmod_product_to_mods (m₁ : ModTrans.{s,e₁} EV₁) (m₂ : ModTrans.{s,e₂} EV₂)
    (σ : (product_trans m₁ m₂).m_state) (P : (product_trans m₁ m₂).m_state → Prop)
    (xs : Trace (Option EV₁ × Option EV₂)) :
    σ ~{product_trans m₁ m₂, xs}~>ₜ P →
    ∃ ts : Trace EV₁ × Trace EV₂, mod_product_rel xs ts.1 ts.2 ∧
      σ.1 ~{m₁, ts.1}~>ₜ - ∧ σ.2 ~{m₂, ts.2}~>ₜ - := by
  intro ht
  induction ht with
  | TTraceEnd _ he =>
    exact ⟨(tnil,tnil),mod_product_rel_mono _ _ _ _ (MPR_nil .nil) he,
      TTraceEnd trivial .nil,TTraceEnd trivial .nil⟩
  | @TTraceStep _ _ _ _ _ ys hs _ he ih =>
    cases hs with
    | @ProductStepL e x y P hs =>
      obtain ⟨f,hf⟩ := AxChoice1 (P := P) fun u hu => ih (u,y) ⟨hu,rfl⟩
      refine ⟨(tapp (option_trace e) (tex _ (fun a => (f a).1)),tall _ (fun a => (f a).2)),
        mod_product_rel_mono _ _ _ _ ?_ he,TTraceStep hs ?_ (subtrace.refl _),?_⟩
      · have h : mod_product_rel ys (tex _ (fun a => (f a).1)) (tall _ (fun a => (f a).2)) :=
          MPR_ex1 fun a => MPR_all2 a (hf a.val a.property).1
        cases e with
        | some _ => exact MPR_cons_l h (subtrace.refl _)
        | none => exact h
      · intro u hu
        exact thas_trace_ex ⟨u,hu⟩ (fun a => (f a).1) m₁ u _
          (thas_trace_mono _ _ _ _ _ (hf u hu).2.1 (subtrace.refl _) (fun _ => id))
      · exact thas_trace_all _ _ _ _ fun a =>
          thas_trace_mono _ _ _ _ _ (hf a.val a.property).2.2 (subtrace.refl _) fun _ => id
    | @ProductStepR e x y P hs =>
      obtain ⟨f,hf⟩ := AxChoice1 (P := P) fun v hv => ih (x,v) ⟨rfl,hv⟩
      refine ⟨(tall _ (fun a => (f a).1),tapp (option_trace e) (tex _ (fun a => (f a).2))),
        mod_product_rel_mono _ _ _ _ ?_ he,?_,TTraceStep hs ?_ (subtrace.refl _)⟩
      · have h : mod_product_rel ys (tall _ (fun a => (f a).1)) (tex _ (fun a => (f a).2)) :=
          MPR_ex2 fun a => MPR_all1 a (hf a.val a.property).1
        cases e with
        | some _ => exact MPR_cons_r h (subtrace.refl _)
        | none => exact h
      · exact thas_trace_all _ _ _ _ fun a =>
          thas_trace_mono _ _ _ _ _ (hf a.val a.property).2.1 (subtrace.refl _) fun _ => id
      · intro v hv
        exact thas_trace_ex ⟨v,hv⟩ (fun a => (f a).2) m₂ v _
          (thas_trace_mono _ _ _ _ _ (hf v hv).2.2 (subtrace.refl _) (fun _ => id))
    | @ProductStepBoth k l x y P Q h₁ h₂ =>
      obtain ⟨f,hf⟩ := AxChoice2 (P₁ := P) (P₂ := Q) fun u v hu hv => ih (u,v) ⟨hu,hv⟩
      refine ⟨(tcons k (tex _ fun a => tall _ fun b => (f a b).1),
        tcons l (tex _ fun b => tall _ fun a => (f a b).2)),
        mod_product_rel_mono _ _ _ _ ?_ he,
        TTraceStepSome m₁ x P _ k _ h₁ ?_,TTraceStepSome m₂ y Q _ l _ h₂ ?_⟩
      · exact MPR_cons_both (MPR_ex1 fun a => MPR_ex2 fun b =>
          MPR_all1 b (MPR_all2 a (hf a.val b.val a.property b.property).1)) (subtrace.refl _)
      · intro u hu
        refine thas_trace_ex (⟨u,hu⟩ : Subtype P) _ _ _ _ ?_
        exact thas_trace_all _ _ _ _ fun b => (hf u b.val hu b.property).2.1
      · intro v hv
        refine thas_trace_ex (⟨v,hv⟩ : Subtype Q) _ _ _ _ ?_
        exact thas_trace_all _ _ _ _ fun a => (hf a.val v a.property hv).2.2
  | @TTraceAll T g x _ _ _ he ih =>
    obtain ⟨f,hf⟩ := AxChoice _ _ _ ih
    refine ⟨(tall T (fun a => (f a).1),tall T (fun a => (f a).2)),
      mod_product_rel_mono _ _ _ _ ?_ he,
      thas_trace_all _ _ _ _ (fun a => (hf a).2.1),thas_trace_all _ _ _ _ (fun a => (hf a).2.2)⟩
    exact MPR_all (fun a => MPR_all1 a (MPR_all2 a (hf a).1)) (subtrace.refl _)

@[rocq_alias dimsum.core.product.mod_product_nil_l]
theorem mod_product_nil_l (m₁ : ModTrans.{s,e₁} EV₁) (m₂ : ModTrans.{s,e₂} EV₂)
    (x : m₁.m_state) (y : m₂.m_state) (P : m₁.m_state → Prop) (xs : Trace EV₁) :
    x ~{m₁, xs}~>ₜ P → xs ⊆ tnil →
    (x,y) ~{product_trans m₁ m₂, tnil}~>ₜ (fun z => P z.1 ∧ y = z.2) := by
  intro ht
  induction ht with
  | TTraceEnd hp _ => exact fun _ => TTraceEnd ⟨hp,rfl⟩ .nil
  | @TTraceStep _ _ _ k _ _ hs _ he ih =>
    intro h
    have hsub := subtrace.trans he h
    cases k with
    | some _ => cases hsub
    | none =>
      refine TTraceStepNone _ _ _ _ _ (ProductStepL hs) ?_
      rintro ⟨u,_⟩ ⟨hu,rfl⟩
      exact ih u hu hsub
  | TTraceAll _ he ih =>
    intro h
    obtain ⟨a,ha⟩ := subtrace_all_nil_inv _ _ _ (subtrace.trans he h)
    exact ih a ha

@[rocq_alias dimsum.core.product.mod_product_nil_r]
theorem mod_product_nil_r (m₁ : ModTrans.{s,e₁} EV₁) (m₂ : ModTrans.{s,e₂} EV₂)
    (x : m₁.m_state) (y : m₂.m_state) (P : m₂.m_state → Prop) (xs : Trace EV₂) :
    y ~{m₂, xs}~>ₜ P → xs ⊆ tnil →
    (x,y) ~{product_trans m₁ m₂, tnil}~>ₜ (fun z => P z.2 ∧ x = z.1) := by
  intro ht
  induction ht with
  | TTraceEnd hp _ => exact fun _ => TTraceEnd ⟨hp,rfl⟩ .nil
  | @TTraceStep _ _ _ k _ _ hs _ he ih =>
    intro h
    have hsub := subtrace.trans he h
    cases k with
    | some _ => cases hsub
    | none =>
      refine TTraceStepNone _ _ _ _ _ (ProductStepR hs) ?_
      rintro ⟨_,v⟩ ⟨rfl,hv⟩
      exact ih v hv hsub
  | TTraceAll _ he ih =>
    intro h
    obtain ⟨a,ha⟩ := subtrace_all_nil_inv _ _ _ (subtrace.trans he h)
    exact ih a ha

@[rocq_alias dimsum.core.product.tmods_to_mod_product]
theorem tmods_to_mod_product (m₁ : ModTrans.{s,e₁} EV₁) (m₂ : ModTrans.{s,e₂} EV₂)
    (σ : m₁.m_state × m₂.m_state) (xs : Trace (Option EV₁ × Option EV₂))
    (ys : Trace EV₁) (zs : Trace EV₂) :
    mod_product_rel xs ys zs → σ.1 ~{m₁, ys}~>ₜ - → σ.2 ~{m₂, zs}~>ₜ - →
    σ ~{product_trans m₁ m₂, xs}~>ₜ - := by
  intro hr
  induction hr generalizing σ with
  | MPR_nil he => exact fun _ _ => TTraceEnd trivial he
  | MPR_ex1 _ ih =>
    rcases σ with ⟨x,y⟩
    intro h₁ h₂
    have h := thas_trace_ex_inv _ _ m₁ x _ h₁
    refine thas_trace_trans tnil _ _ _ _ _ (mod_product_nil_l m₁ m₂ x y _ _ h .nil) ?_
    rintro ⟨u,_⟩ ⟨⟨a,ha⟩,rfl⟩
    exact ih a (u,y) ha h₂
  | MPR_ex2 _ ih =>
    rcases σ with ⟨x,y⟩
    intro h₁ h₂
    have h := thas_trace_ex_inv _ _ m₂ y _ h₂
    refine thas_trace_trans tnil _ _ _ _ _ (mod_product_nil_r m₁ m₂ x y _ _ h .nil) ?_
    rintro ⟨_,v⟩ ⟨⟨a,ha⟩,rfl⟩
    exact ih a (x,v) h₁ ha
  | MPR_all1 a _ ih =>
    exact fun h₁ h₂ => ih σ (thas_trace_all_inv _ _ _ _ _ h₁ a) h₂
  | MPR_all2 a _ ih =>
    exact fun h₁ h₂ => ih σ h₁ (thas_trace_all_inv _ _ _ _ _ h₂ a)
  | MPR_all _ he ih =>
    intro h₁ h₂
    refine thas_trace_mono _ _ _ _ _ ?_ he (fun _ => id)
    exact thas_trace_all _ _ _ _ fun a => ih a σ h₁ h₂
  | MPR_cons_l _ he ih =>
    rcases σ with ⟨x,y⟩
    intro h₁ h₂
    have h := thas_trace_cons_inv _ _ m₁ x _ h₁
    refine thas_trace_mono _ _ _ _ _ ?_ he (fun _ => id)
    refine thas_trace_trans tnil _ _ _ _ _ (mod_product_nil_l m₁ m₂ x y _ _ h .nil) ?_
    rintro ⟨u,_⟩ ⟨⟨P,hp,hc⟩,rfl⟩
    refine TTraceStepSome _ _ _ _ _ _ (ProductStepL hp) ?_
    rintro ⟨v,_⟩ ⟨hv,rfl⟩
    exact ih (v,y) (hc v hv) h₂
  | MPR_cons_r _ he ih =>
    rcases σ with ⟨x,y⟩
    intro h₁ h₂
    have h := thas_trace_cons_inv _ _ m₂ y _ h₂
    refine thas_trace_mono _ _ _ _ _ ?_ he (fun _ => id)
    refine thas_trace_trans tnil _ _ _ _ _ (mod_product_nil_r m₁ m₂ x y _ _ h .nil) ?_
    rintro ⟨_,v⟩ ⟨⟨P,hp,hc⟩,rfl⟩
    refine TTraceStepSome _ _ _ _ _ _ (ProductStepR hp) ?_
    rintro ⟨_,w⟩ ⟨rfl,hw⟩
    exact ih (x,w) h₁ (hc w hw)
  | MPR_cons_both _ he ih =>
    rcases σ with ⟨x,y⟩
    intro h₁ h₂
    have h := thas_trace_cons_inv _ _ m₁ x _ h₁
    have g := thas_trace_cons_inv _ _ m₂ y _ h₂
    refine thas_trace_mono _ _ _ _ _ ?_ he (fun _ => id)
    refine thas_trace_trans tnil _ _ _ _ _ (mod_product_nil_l m₁ m₂ x y _ _ h .nil) ?_
    rintro ⟨u,_⟩ ⟨⟨P,hp,hc⟩,rfl⟩
    refine thas_trace_trans tnil _ _ _ _ _ (mod_product_nil_r m₁ m₂ u y _ _ g .nil) ?_
    rintro ⟨_,v⟩ ⟨⟨Q,hq,hd⟩,rfl⟩
    refine TTraceStepSome _ _ _ _ _ _ (ProductStepBoth hp hq) ?_
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact ih (a,b) (hc a ha) (hd b hb)

@[rocq_alias dimsum.core.product.product_mod_trefines]
theorem product_mod_trefines (m₁ m₁' : Module.{s,e₁} EV₁) (m₂ m₂' : Module.{s,e₂} EV₂) :
    trefines m₁ m₁' → trefines m₂ m₂' →
    trefines (product_mod m₁ m₂) (product_mod m₁' m₂') := by
  rintro ⟨h₁⟩ ⟨h₂⟩
  constructor
  intro xs ht
  obtain ⟨⟨ys,zs⟩,hr,hy,hz⟩ := tmod_product_to_mods m₁.m_trans m₂.m_trans _ _ _ ht
  exact tmods_to_mod_product _ _ _ _ _ _ hr (h₁ ys hy) (h₂ zs hz)

/-! ## The proof via completeness of wp (256–306) -/

@[rocq_alias dimsum.core.product.product_mod_trefines']
theorem product_mod_trefines' (m₁ m₁' : Module.{max s e₁ e₂,e₁} EV₁)
    (m₂ m₂' : Module.{max s e₁ e₂,e₂} EV₂) :
    trefines m₁ m₁' → trefines m₂ m₂' →
    trefines (product_mod m₁ m₂) (product_mod m₁' m₂') := by
  intro h₁ h₂
  have hw₁ := wp_complete.{max s e₂,e₁} m₁ m₁' h₁
  have hw₂ := wp_complete.{max s e₁,e₂} m₂ m₂' h₂
  rcases m₁ with ⟨m₁,x⟩
  rcases m₁' with ⟨m₁',u⟩
  rcases m₂ with ⟨m₂,y⟩
  rcases m₂' with ⟨m₂',v⟩
  apply wp_implies_refines
  intro n
  refine o_lt_ind (fun j => ∀ x u y v, wp m₁ m₁' j x u → wp m₂ m₂' j y v →
    wp (product_trans m₁ m₂) (product_trans m₁' m₂') j (x,y) (u,v))
    ?_ n x u y v (hw₁ n) (hw₂ n)
  intro j ih x u y v hw hq
  apply Wp_step
  intro P j' k ho hs
  cases hs with
  | @ProductStepL e _ _ Q hs =>
    obtain ⟨R,ht,hr⟩ := wp.unfold.mp hw Q e j' ho hs
    have finish : ∀ a, a ~{m₁', tnil}~>ₜ R →
        (a,v) ~{product_trans m₁' m₂', tnil}~>ₜ (fun z => ∃ w : m₁.m_state × m₂.m_state,
          (Q w.1 ∧ y = w.2) ∧ wp (product_trans m₁ m₂) (product_trans m₁' m₂') j' w z) := by
      intro a ha
      refine thas_trace_mono _ _ _ _ _ (mod_product_nil_l m₁' m₂' a v _ _ ha .nil) .nil ?_
      rintro ⟨b,_⟩ ⟨hb,rfl⟩
      obtain ⟨c,hc,hw'⟩ := hr b hb
      exact ⟨(c,y),⟨hc,rfl⟩,ih j' ho c b y v hw'
        (wp_mono _ _ _ _ _ _ hq (o_lt_impl_le _ _ ho))⟩
    cases e with
    | some a =>
      have h := thas_trace_cons_inv tnil a m₁' u _ ht
      refine thas_trace_trans tnil _ _ _ _ _ (mod_product_nil_l m₁' m₂' u v _ _ h .nil) ?_
      rintro ⟨u',_⟩ ⟨⟨S,he,hc⟩,rfl⟩
      refine TTraceStepSome _ _ _ _ _ _ (ProductStepL he) ?_
      rintro ⟨b,_⟩ ⟨hb,rfl⟩
      exact finish b (hc b hb)
    | none => exact finish u ht
  | @ProductStepR e _ _ Q hs =>
    obtain ⟨R,ht,hr⟩ := wp.unfold.mp hq Q e j' ho hs
    have finish : ∀ a, a ~{m₂', tnil}~>ₜ R →
        (u,a) ~{product_trans m₁' m₂', tnil}~>ₜ (fun z => ∃ w : m₁.m_state × m₂.m_state,
          (x = w.1 ∧ Q w.2) ∧ wp (product_trans m₁ m₂) (product_trans m₁' m₂') j' w z) := by
      intro a ha
      refine thas_trace_mono _ _ _ _ _ (mod_product_nil_r m₁' m₂' u a _ _ ha .nil) .nil ?_
      rintro ⟨_,b⟩ ⟨hb,rfl⟩
      obtain ⟨c,hc,hw'⟩ := hr b hb
      exact ⟨(x,c),⟨rfl,hc⟩,ih j' ho x u c b
        (wp_mono _ _ _ _ _ _ hw (o_lt_impl_le _ _ ho)) hw'⟩
    cases e with
    | some a =>
      have h := thas_trace_cons_inv tnil a m₂' v _ ht
      refine thas_trace_trans tnil _ _ _ _ _ (mod_product_nil_r m₁' m₂' u v _ _ h .nil) ?_
      rintro ⟨_,v'⟩ ⟨⟨S,he,hc⟩,rfl⟩
      refine TTraceStepSome _ _ _ _ _ _ (ProductStepR he) ?_
      rintro ⟨_,b⟩ ⟨rfl,hb⟩
      exact finish b (hc b hb)
    | none => exact finish v ht
  | @ProductStepBoth a b _ _ Q R h₁ h₂ =>
    obtain ⟨S,ht₁,hs⟩ := wp.unfold.mp hw Q _ _ ho h₁
    obtain ⟨T,ht₂,ht⟩ := wp.unfold.mp hq R _ _ ho h₂
    have hc := thas_trace_cons_inv tnil a m₁' u _ ht₁
    refine thas_trace_trans tnil _ _ _ _ _ (mod_product_nil_l m₁' m₂' u v _ _ hc .nil) ?_
    rintro ⟨u',_⟩ ⟨⟨P₁,hp₁,hc₁⟩,rfl⟩
    have hd := thas_trace_cons_inv tnil b m₂' v _ ht₂
    refine thas_trace_trans tnil _ _ _ _ _ (mod_product_nil_r m₁' m₂' u' v _ _ hd .nil) ?_
    rintro ⟨_,v'⟩ ⟨⟨P₂,hp₂,hc₂⟩,rfl⟩
    refine TTraceStepSome _ _ _ _ _ _ (ProductStepBoth hp₁ hp₂) ?_
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    refine thas_trace_trans tnil tnil _ _ _ _
      (mod_product_nil_l m₁' m₂' z w _ _ (hc₁ z hz) .nil) ?_
    rintro ⟨p,_⟩ ⟨hp,rfl⟩
    obtain ⟨i,hi,hw₁⟩ := hs p hp
    refine thas_trace_mono _ _ _ _ _
      (mod_product_nil_r m₁' m₂' p w _ _ (hc₂ w hw) .nil) .nil ?_
    rintro ⟨_,q⟩ ⟨hq,rfl⟩
    obtain ⟨k,hk,hw₂⟩ := ht q hq
    exact ⟨(i,k),⟨hi,hk⟩,ih j' ho i p k q hw₁ hw₂⟩

/-! ## Mapping events through a stateful relation (308–389) -/

@[rocq_alias dimsum.core.product.map_mod_fn]
abbrev map_mod_fn (EV₁ EV₂ S : Type _) := S → EV₁ → Option EV₂ → S → Bool → Prop

variable {S : Type s}

@[rocq_alias dimsum.core.product.map_mod_step]
inductive map_mod_step (f : map_mod_fn EV₁ EV₂ S) :
    S × Bool → Option (EV₁ × Option EV₂) → (S × Bool → Prop) → Prop where
  | MapS {σ e₁ e₂ σ' ok} :
      f σ e₁ e₂ σ' ok → map_mod_step f (σ,true) (some (e₁,e₂)) (fun y => y = (σ',ok))
  | MapUbS {σ} : map_mod_step f (σ,false) none (fun _ => False)

attribute [rocq_alias dimsum.core.product.MapS] map_mod_step.MapS
attribute [rocq_alias dimsum.core.product.MapUbS] map_mod_step.MapUbS
export map_mod_step (MapS MapUbS)

@[rocq_alias dimsum.core.product.map_mod_trans, instance_reducible]
def map_mod_trans (f : map_mod_fn EV₁ EV₂ S) : ModTrans (EV₁ × Option EV₂) :=
  ⟨map_mod_step f⟩

@[rocq_alias dimsum.core.product.map_mod_mod_vis_no_all]
instance map_mod_mod_vis_no_all (f : map_mod_fn EV₁ EV₂ S) : VisNoAng (map_mod_trans f) where
  vis_no_all _ _ _ h := by
    cases h with
    | MapS _ => exact ⟨_,fun _ => Iff.rfl⟩

@[rocq_alias dimsum.core.product.map_trans]
abbrev map_trans (m : ModTrans EV₁) (f : map_mod_fn EV₁ EV₂ S) : ModTrans EV₂ :=
  filter_trans (product_trans m (map_mod_trans f)) (fun e er => e.2 = Option.map (fun x => (x,er)) e.1)

@[rocq_alias dimsum.core.product.map_mod]
abbrev map_mod (m : Module EV₁) (f : map_mod_fn EV₁ EV₂ S) (σf : S) : Module EV₂ :=
  ⟨map_trans m.m_trans f,(m.m_init,(σf,true))⟩

@[rocq_alias dimsum.core.product.map_mod_trefines]
theorem map_mod_trefines {S : Type (max s e₂)} (m₁ m₂ : Module.{max s e₂,e₁} EV₁)
    (f : map_mod_fn EV₁ EV₂ S) (σf : S) :
    trefines m₁ m₂ → trefines (map_mod m₁ f σf) (map_mod m₂ f σf) := by
  intro h
  let mf : Module (EV₁ × Option EV₂) := ⟨map_mod_trans f,(σf,true)⟩
  exact filter_mod_trefines.{s,max e₁ e₂,e₂} (fun e er => e.2 = Option.map (fun x => (x,er)) e.1)
    (product_mod m₁ mf) (product_mod m₂ mf) (product_mod_trefines m₁ m₂ mf mf h (trefines.refl _))

@[rocq_alias dimsum.core.product.map_trans_nil]
theorem map_trans_nil {S : Type (max s e₂)} (m : ModTrans.{max s e₂,e₁} EV₁)
    (f : map_mod_fn EV₁ EV₂ S) (σ : m.m_state) (P : m.m_state → Prop)
    (Q : (map_trans m f).m_state → Prop) (σf : S × Bool) (xs : Trace EV₂) :
    σ ~{m, tnil}~>ₜ P →
    (∀ x, P x → (x,σf) ~{map_trans m f, xs}~>ₜ Q) →
    (σ,σf) ~{map_trans m f, xs}~>ₜ Q := by
  intro ht hc
  have h := mod_product_nil_l m (map_mod_trans f) σ σf P tnil ht .nil
  have hf := tmod_to_mod_filter.{s,max e₁ e₂,e₂} (product_trans m (map_mod_trans f))
    (fun e er => e.2 = Option.map (fun x => (x,er)) e.1) _ _ tnil h
  refine thas_trace_trans tnil xs (map_trans m f) _ _ _ hf ?_
  rintro ⟨x,_⟩ ⟨hx,rfl⟩
  exact hc x hx

@[rocq_alias dimsum.core.product.map_trans_step_i]
instance map_trans_step_i (m : ModTrans EV₁) (f : map_mod_fn EV₁ EV₂ S)
    (σ : m.m_state) (σf : S) (P) [h : TStepI m σ P] :
    TStepI (map_trans m f) (σ,(σf,true)) (fun G => P (fun b κ P' =>
      ∀ κ' σf' ok, (match κ with
        | some e => f σf e κ' σf' ok
        | none => κ' = none ∧ σf' = σf ∧ ok = true) →
        G b κ' (fun G' => P' (fun x => G' (x,(σf',ok)))))) where
  tstepi_proof G hp := by
    refine steps_impl_submodule m (map_trans m f) (fun x => (x,(σf,true))) σ _ _
      (h.tstepi_proof _ hp) ?_ ?_
    · rintro b y ⟨b',Q,hg,hb,hg'⟩
      refine ⟨b',_,hg none σf true ⟨rfl,rfl,rfl⟩,hb,?_⟩
      intro R hr
      obtain ⟨_,rfl,h'⟩ := hg' _ hr
      exact ⟨_,rfl,h'⟩
    intro x k Q hs
    change (product_trans m (map_mod_trans f)).m_state → Prop at Q
    cases hs with
    | FilterStep hs hr =>
      cases hs with
      | @ProductStepL e _ _ R hs =>
        cases e with
        | some a => cases hr
        | none =>
          change k = none at hr
          subst k
          refine ⟨none,R,hs,?_,fun _ => ⟨rfl,fun _ hx => ⟨hx,rfl⟩⟩⟩
          rintro ⟨b,P',hg,hb,hg'⟩
          refine ⟨b,_,hg none σf true ⟨rfl,rfl,rfl⟩,hb,?_⟩
          intro S' hs'
          obtain ⟨y,hy,h'⟩ := hg' _ hs'
          exact ⟨(y,(σf,true)),⟨hy,rfl⟩,h'⟩
      | ProductStepR hs =>
        cases hs with
        | MapS _ => cases hr
      | @ProductStepBoth a b _ _ R _ hs hf =>
        cases hf with
        | @MapS _ a' out σf' ok hf =>
          change some (a',out) = some (a,k) at hr
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr)
          refine ⟨some a',R,hs,?_,by intro he; cases he⟩
          rintro ⟨b,P',hg,hb,hg'⟩
          refine ⟨b,_,hg _ σf' ok hf,hb,?_⟩
          intro S' hs'
          obtain ⟨y,hy,h'⟩ := hg' _ hs'
          exact ⟨(y,(σf',ok)),⟨hy,rfl⟩,h'⟩

@[rocq_alias dimsum.core.product.map_trans_step_s]
instance map_trans_step_s {S : Type (max s e₂)} (m : ModTrans.{max s e₂,e₁} EV₁)
    (f : map_mod_fn EV₁ EV₂ S) (σ : m.m_state) (σf : S) (P) [h : TStepS m σ P] :
    TStepS (map_trans m f) (σ,(σf,true)) (fun G => P (fun κ P' =>
      ∃ κ' σf' ok, (match κ with
        | some e => f σf e κ' σf' ok
        | none => κ' = none ∧ σf' = σf ∧ ok = true) ∧
        G κ' (fun G' => P' (fun x => G' (x,(σf',ok)))))) where
  tsteps_proof G hp := by
    obtain ⟨k,Q,⟨k',σf',ok,hf,hg⟩,hg'⟩ := h.tsteps_proof _ hp
    refine ⟨k',_,hg,?_⟩
    intro R hr
    have ht := steps_spec_has_trace_1 m σ k _ (hg' _ hr)
    apply steps_spec_has_trace_elim
    refine map_trans_nil.{s,e₁,e₂} m f σ _ _ _ _ ht ?_
    intro x hx
    refine TTraceEnd ?_ .nil
    cases k with
    | some a =>
      obtain ⟨S',hs,hc⟩ := hx
      refine steps_spec_step_end _ _ _ _ _
        (FilterStep (ProductStepBoth hs (MapS hf)) rfl) ?_
      rintro ⟨y,z⟩ ⟨hy,hz⟩
      change z = (σf',ok) at hz
      subst z
      exact hc y hy
    | none =>
      obtain ⟨rfl,rfl,rfl⟩ := hf
      exact steps_spec_end _ _ _ hx

@[rocq_alias dimsum.core.product.map_trans_ub_s]
instance map_trans_ub_s (m : ModTrans EV₁) (f : map_mod_fn EV₁ EV₂ S) (σ : m.m_state) (σf : S) :
    TStepS (map_trans m f) (σ,(σf,false)) (fun G => G none (fun _ => True)) where
  tsteps_proof _ h := by
    refine ⟨none,_,h,?_⟩
    intro R _
    refine steps_spec_step_end _ _ _ _ _ (FilterStep (ProductStepR MapUbS) rfl) ?_
    exact fun _ h => False.elim h.2

end DimSum
