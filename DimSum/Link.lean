/-
DimSum, dimsum/link.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
import DimSum.Product
public import DimSum.SeqProduct
import DimSum.StateTransform
public import DimSum.IOMod

/-! Linking via the sequential product, stateful mapping and state transformation. -/

@[expose] public section

namespace DimSum

universe u e t s v
variable {EV : Type e} {S : Type t}

/-! ## The active link construction (75–153) -/

abbrev LinkRel (EV : Type e) (S : Type t) :=
  SeqProductCase → S → EV → SeqProductCase → S → EV → Bool → Prop

@[rocq_alias dimsum.core.link.link_case]
inductive LinkCase (EV : Type e) : Type (max u e) where
  | MLFRun (sp : SeqProductCase)
  | MLFRecv (sp : SeqProductSide) (e : EV)
  | MLFUb (sp : SeqProductCase)

attribute [rocq_alias dimsum.core.link.MLFRun] LinkCase.MLFRun
attribute [rocq_alias dimsum.core.link.MLFRecv] LinkCase.MLFRecv
attribute [rocq_alias dimsum.core.link.MLFUb] LinkCase.MLFUb
export LinkCase (MLFRun MLFRecv MLFUb)

@[rocq_alias dimsum.core.link.link_case_inhabited]
instance link_case_inhabited : Inhabited (LinkCase.{u,e} EV) := ⟨MLFUb default⟩

@[rocq_alias dimsum.core.link.link_to_case]
def link_to_case (ok : Bool) (p : SeqProductCase) (a : EV) : LinkCase.{u,e} EV :=
  if ok then match p with
    | some p' => MLFRecv p' a
    | none => MLFRun none
  else MLFUb p

@[rocq_alias dimsum.core.link.link_filter]
inductive link_filter (R : LinkRel EV S) :
    LinkCase.{u,e} EV × S → SeqProductEvent (io_event EV) (io_event EV) →
    Option (io_event EV) → LinkCase.{u,e} EV × S → Bool → Prop where
  | MLFLeftS {s a p' s' a' ok} :
      R (some SPLeft) s a p' s' a' ok →
      link_filter R (MLFRun (some SPLeft),s) (SPELeft (Outgoing,a) p')
        (match p',ok with | none,true => ¡a' | _,_ => none)
        (link_to_case ok p' a',s') ok
  | MLFLeftRecvS {s a} :
      link_filter R (MLFRecv SPLeft a,s) (SPELeft (Incoming,a) (some SPLeft)) none
        (MLFRun (some SPLeft),s) true
  | MLFRightS {s a p' s' a' ok} :
      R (some SPRight) s a p' s' a' ok →
      link_filter R (MLFRun (some SPRight),s) (SPERight (Outgoing,a) p')
        (match p',ok with | none,true => ¡a' | _,_ => none)
        (link_to_case ok p' a',s') ok
  | MLFRightRecvS {s a} :
      link_filter R (MLFRecv SPRight a,s) (SPERight (Incoming,a) (some SPRight)) none
        (MLFRun (some SPRight),s) true
  | MLFNoneS {s a p' s' a' ok} :
      R none s a (some p') s' a' ok →
      link_filter R (MLFRun none,s) (SPENone (some p')) (¿a')
        (link_to_case ok (some p') a',s') ok

attribute [rocq_alias dimsum.core.link.MLFLeftS] link_filter.MLFLeftS
attribute [rocq_alias dimsum.core.link.MLFLeftRecvS] link_filter.MLFLeftRecvS
attribute [rocq_alias dimsum.core.link.MLFRightS] link_filter.MLFRightS
attribute [rocq_alias dimsum.core.link.MLFRightRecvS] link_filter.MLFRightRecvS
attribute [rocq_alias dimsum.core.link.MLFNoneS] link_filter.MLFNoneS
export link_filter (MLFLeftS MLFLeftRecvS MLFRightS MLFRightRecvS MLFNoneS)

@[rocq_alias dimsum.core.link.link_state_trans]
abbrev link_state_trans (_R : LinkRel EV S) (m₁ : ModTrans.{s,e} (io_event EV))
    (m₂ : ModTrans.{v,e} (io_event EV))
    (σ : ((LinkCase.{max s v,e} EV × S) × m₁.m_state) × m₂.m_state) :=
  ((((match σ.1.1.1 with
      | MLFRun p => p
      | MLFRecv p _ => some p
      | MLFUb p => p),σ.1.2),σ.2),
    (σ.1.1,(match σ.1.1.1 with | MLFUb _ => false | _ => true)))

@[rocq_alias dimsum.core.link.link_trans, instance_reducible]
def link_trans (R : LinkRel EV S) (m₁ : ModTrans.{s,e} (io_event EV))
    (m₂ : ModTrans.{v,e} (io_event EV)) : ModTrans (io_event EV) :=
  state_transform_trans (map_trans (seq_product_trans m₁ m₂) (link_filter R))
    (fun x y => y = link_state_trans R m₁ m₂ x)

private theorem link_state_trans_inj (R : LinkRel EV S) (m₁ m₂ : ModTrans (io_event EV))
    {x y} (h : link_state_trans R m₁ m₂ x = link_state_trans R m₁ m₂ y) : x = y := by
  rcases x with ⟨⟨p,a⟩,b⟩
  rcases y with ⟨⟨q,c⟩,d⟩
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  obtain ⟨h₃,rfl⟩ := Prod.mk.inj h₁
  obtain ⟨_,rfl⟩ := Prod.mk.inj h₃
  obtain ⟨rfl,_⟩ := Prod.mk.inj h₂
  rfl

private theorem link_state_trans_next (R : LinkRel EV S) (m₁ m₂ : ModTrans (io_event EV))
    (p : SeqProductCase) (a : EV) (ok : Bool) (s : S) (x : m₁.m_state) (y : m₂.m_state) :
    (((p,x),y),((link_to_case ok p a,s),ok)) =
      link_state_trans R m₁ m₂ (((link_to_case ok p a,s),x),y) := by
  cases p <;> cases ok <;> rfl

-- In both inversions a visible step determines the next side through
-- the filter. A silent product step needs the original side to agree.
private theorem link_mapped_step (R : LinkRel EV S) (m₁ : ModTrans.{s,e} (io_event EV))
    (m₂ : ModTrans.{v,e} (io_event EV))
    (z : (map_trans (seq_product_trans m₁ m₂) (link_filter.{max s v,e,t} R)).m_state)
    (p : SeqProductCase) (x : m₁.m_state) (y : m₂.m_state)
    (c : LinkCase.{max s v,e} EV) (s : S) (ok : Bool) (k : Option (io_event EV)) (P) :
    (map_trans (seq_product_trans m₁ m₂) (link_filter.{max s v,e,t} R)).m_step z k P →
    P (((p,x),y),((c,s),ok)) →
    (k = none → ∃ w, z = link_state_trans R m₁ m₂ w) →
    (((p,x),y),((c,s),ok)) = link_state_trans R m₁ m₂ (((c,s),x),y) := by
  intro hs hp hz
  change (product_trans (seq_product_trans m₁ m₂)
    (map_mod_trans (link_filter.{max s v,e,t} R))).m_state → Prop at P
  cases hs with
  | FilterStep hs hr =>
    cases hs with
    | @ProductStepL event _ _ Q hs =>
      cases event with
      | some _ => cases hr
      | none =>
        obtain ⟨w,hw⟩ := hz hr
        obtain ⟨hs',he⟩ := hp
        obtain ⟨hz₁,hz₂⟩ := Prod.mk.inj hw
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj (he.symm.trans hz₂)
        rcases w with ⟨⟨⟨q,r⟩,u⟩,v⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
        subst ok
        generalize hevent : (none : Option (SeqProductEvent (io_event EV) (io_event EV))) = k' at hs
        cases hs with
        | SPNoneS => cases hevent
        | @SPLeftS e _ _ p' _ _ hc | @SPRightS e _ _ p' _ _ hc =>
          cases e with
          | some _ => cases hevent
          | none =>
            have side := (Prod.mk.inj (Prod.mk.inj hz₁).1).1
            exact congrArg (fun a => (((a,x),y),(_,_))) (hs'.1.symm.trans (hc.trans side))
    | ProductStepR hs =>
      cases hs with
      | MapS _ => cases hr
      | MapUbS => exact False.elim hp.2
    | @ProductStepBoth e _ _ _ _ _ hs hf =>
      cases hf with
      | @MapS _ e' out r' ok' hf =>
        change some (e',out) = some (e,k) at hr
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr)
        obtain ⟨hs',he⟩ := hp
        cases he
        generalize hevent : some e' = k' at hs
        cases hs with
        | SPNoneS =>
          cases hevent
          obtain ⟨h,rfl⟩ := Prod.mk.inj hs'
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          cases hf
          exact link_state_trans_next _ _ _ _ _ _ _ _ _
        | @SPLeftS k _ _ p' _ _ _ | @SPRightS k _ _ p' _ _ _ =>
          cases k with
          | none => cases hevent
          | some a =>
            cases hevent
            have hq : p' = p := hs'.1
            subst p
            cases hf
            · exact link_state_trans_next _ _ _ _ _ _ _ _ _
            · rfl

@[rocq_alias dimsum.core.link.link_trans_transform_wf]
instance link_trans_transform_wf (R : LinkRel EV S) (m₁ : ModTrans.{s,e} (io_event EV))
    (m₂ : ModTrans.{v,e} (io_event EV)) :
    StateTransformWf (map_trans (seq_product_trans m₁ m₂) (link_filter R))
      (fun x y => y = link_state_trans R m₁ m₂ x) where
  stwf_fun _ _ _ h g := h.trans g.symm
  stwf_exist := by
    rintro w z ⟨⟨⟨p,x⟩,y⟩,⟨c,s⟩,ok⟩ k P hs hp hz
    exact ⟨_,link_mapped_step R m₁ m₂ z p x y c s ok k P hs hp (fun _ => ⟨w,hz⟩)⟩

@[rocq_alias dimsum.core.link.link_vis_no_all]
instance link_vis_no_all (R : LinkRel EV S) (m₁ m₂ : ModTrans (io_event EV))
    [VisNoAng m₁] [VisNoAng m₂] : VisNoAng (link_trans R m₁ m₂) := by
  apply mod_state_transform_vis_no_all
  rintro z e P ⟨⟨⟨p,x⟩,y⟩,⟨c,s⟩,ok⟩ hs hp
  have h := link_mapped_step R m₁ m₂ z p x y c s ok _ P hs hp (by intro he; cases he)
  refine ⟨(((c,s),x),y),?_⟩
  intro w
  constructor
  · exact fun hw => link_state_trans_inj R m₁ m₂ (h.symm.trans hw)
  · rintro rfl
    exact h

@[rocq_alias dimsum.core.link.link_mod]
abbrev link_mod (R : LinkRel EV S) (m₁ m₂ : Module (io_event EV)) (σ : S) : Module (io_event EV) :=
  ⟨link_trans R m₁.m_trans m₂.m_trans,(((MLFRun none,σ),m₁.m_init),m₂.m_init)⟩

@[rocq_alias dimsum.core.link.link_mod_trefines]
theorem link_mod_trefines (R : LinkRel EV S) (m₁ m₂ m₁' m₂' : Module.{max s e t,e} (io_event EV))
    (σ : S) [VisNoAng m₁.m_trans] [VisNoAng m₂.m_trans] :
    trefines m₁ m₁' → trefines m₂ m₂' →
    trefines (link_mod R m₁ m₂ σ) (link_mod R m₁' m₂' σ) := by
  intro h₁ h₂
  let F := link_filter.{max s e t,e,t} R
  refine state_transform_mod_trefines.{max s t,e}
    (map_mod (seq_product_mod m₁ m₂ none) F (MLFRun none,σ))
    (map_mod (seq_product_mod m₁' m₂' none) F (MLFRun none,σ))
    (fun x y => y = link_state_trans R m₁.m_trans m₂.m_trans x)
    (fun x y => y = link_state_trans R m₁'.m_trans m₂'.m_trans x) _ _ ?_ rfl rfl
  exact map_mod_trefines.{max s t,e,e} _ _ F (MLFRun none,σ)
    (seq_product_mod_trefines m₁ m₁' m₂ m₂' none h₁ h₂)

/-! ## Operational rules (155–338) -/

@[rocq_alias dimsum.core.link.link_trans_step_left_i]
theorem link_trans_step_left_i (R : LinkRel EV S)
    (m₁ m₂ : ModTrans (io_event EV)) (s : S) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state)
    (P) [h : TStepI m₁ σ₁ P] :
    TStepI (link_trans R m₁ m₂) (((MLFRun (some SPLeft),s),σ₁),σ₂) (fun G => P (fun b κ Q =>
      match κ with
      | none => G b none (fun G' => Q (fun x => G' (((MLFRun (some SPLeft),s),x),σ₂)))
      | some a => ∀ p' s' a' ok, R (some SPLeft) s a.2 p' s' a' ok → a.1 = Outgoing →
          G b (match p',ok with | none,true => ¡a' | _,_ => none)
            (fun G' => Q (fun x => G' (((link_to_case ok p' a',s'),x),σ₂))))) where
  tstepi_proof _ hp := by
    refine steps_impl_submodule m₁ (link_trans R m₁ m₂) (fun x => (((MLFRun (some SPLeft),s),x),σ₂))
      σ₁ _ _ (h.tstepi_proof _ hp) ?_ ?_
    · rintro b y ⟨a,Q,hg,hb,hg'⟩
      refine ⟨a,_,hg,hb,?_⟩
      intro W hw
      obtain ⟨_,rfl,h'⟩ := hg' _ hw
      exact ⟨_,rfl,h'⟩
    intro x k Q hs
    cases hs with
    | StateTransformStep hs he =>
      subst_vars
      rcases map_seq_left_inv m₁ m₂ (link_filter R) x σ₂ (MLFRun (some SPLeft),s) k _ hs with
        ⟨L,hstep,rfl,hq⟩ | ⟨a,L,p',r,ok,hstep,hf,hq⟩
      · refine ⟨none,L,hstep,?_,fun _ => ⟨rfl,fun y hy => ⟨_,rfl,hq y hy⟩⟩⟩
        rintro ⟨a,T,hg,hb,hg'⟩
        refine ⟨a,_,hg,hb,?_⟩
        intro W hw
        obtain ⟨y,hy,h'⟩ := hg' _ hw
        exact ⟨(((MLFRun (some SPLeft),s),y),σ₂),⟨_,rfl,hq y hy⟩,h'⟩
      · refine ⟨some a,L,hstep,?_,by intro he; cases he⟩
        rintro ⟨b,T,hg,hb,hg'⟩
        cases hf with
        | @MLFLeftS _ _ _ s' a' _ hr =>
          refine ⟨b,_,hg _ _ _ _ hr rfl,hb,?_⟩
          intro W hw
          obtain ⟨y,hy,h'⟩ := hg' _ hw
          exact ⟨(((link_to_case ok p' a',s'),y),σ₂),⟨_,link_state_trans_next R m₁ m₂ p' a' ok s' _ _,hq y hy⟩,h'⟩

@[rocq_alias dimsum.core.link.link_trans_step_right_i]
theorem link_trans_step_right_i (R : LinkRel EV S)
    (m₁ m₂ : ModTrans (io_event EV)) (s : S) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state)
    (P) [h : TStepI m₂ σ₂ P] :
    TStepI (link_trans R m₁ m₂) (((MLFRun (some SPRight),s),σ₁),σ₂) (fun G => P (fun b κ Q =>
      match κ with
      | none => G b none (fun G' => Q (fun x => G' (((MLFRun (some SPRight),s),σ₁),x)))
      | some a => ∀ p' s' a' ok, R (some SPRight) s a.2 p' s' a' ok → a.1 = Outgoing →
          G b (match p',ok with | none,true => ¡a' | _,_ => none)
            (fun G' => Q (fun x => G' (((link_to_case ok p' a',s'),σ₁),x))))) where
  tstepi_proof _ hp := by
    refine steps_impl_submodule m₂ (link_trans R m₁ m₂) (fun x => (((MLFRun (some SPRight),s),σ₁),x))
      σ₂ _ _ (h.tstepi_proof _ hp) ?_ ?_
    · rintro b y ⟨a,Q,hg,hb,hg'⟩
      refine ⟨a,_,hg,hb,?_⟩
      intro W hw
      obtain ⟨_,rfl,h'⟩ := hg' _ hw
      exact ⟨_,rfl,h'⟩
    intro x k Q hs
    cases hs with
    | StateTransformStep hs he =>
      subst_vars
      rcases map_seq_right_inv m₁ m₂ (link_filter R) σ₁ x (MLFRun (some SPRight),s) k _ hs with
        ⟨L,hstep,rfl,hq⟩ | ⟨a,L,p',r,ok,hstep,hf,hq⟩
      · refine ⟨none,L,hstep,?_,fun _ => ⟨rfl,fun y hy => ⟨_,rfl,hq y hy⟩⟩⟩
        rintro ⟨a,T,hg,hb,hg'⟩
        refine ⟨a,_,hg,hb,?_⟩
        intro W hw
        obtain ⟨y,hy,h'⟩ := hg' _ hw
        exact ⟨(((MLFRun (some SPRight),s),σ₁),y),⟨_,rfl,hq y hy⟩,h'⟩
      · refine ⟨some a,L,hstep,?_,by intro he; cases he⟩
        rintro ⟨b,T,hg,hb,hg'⟩
        cases hf with
        | @MLFRightS _ _ _ s' a' _ hr =>
          refine ⟨b,_,hg _ _ _ _ hr rfl,hb,?_⟩
          intro W hw
          obtain ⟨y,hy,h'⟩ := hg' _ hw
          exact ⟨(((link_to_case ok p' a',s'),σ₁),y),⟨_,link_state_trans_next R m₁ m₂ p' a' ok s' _ _,hq y hy⟩,h'⟩

@[rocq_alias dimsum.core.link.link_trans_step_left_recv_i]
theorem link_trans_step_left_recv_i (R : LinkRel EV S)
    (m₁ m₂ : ModTrans (io_event EV)) (s : S) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state)
    (e : EV) (P) [h : TStepI m₁ σ₁ P] :
    TStepI (link_trans R m₁ m₂) (((MLFRecv SPLeft e,s),σ₁),σ₂) (fun G => P (fun b κ Q =>
      match κ with
      | none => G b none (fun G' => Q (fun x => G' (((MLFRecv SPLeft e,s),x),σ₂)))
      | some a => a = (Incoming,e) → G b none (fun G' => Q (fun x => G' (((MLFRun (some SPLeft),s),x),σ₂))))) where
  tstepi_proof _ hp := by
    refine steps_impl_submodule m₁ (link_trans R m₁ m₂) (fun x => (((MLFRecv SPLeft e,s),x),σ₂))
      σ₁ _ _ (h.tstepi_proof _ hp) ?_ ?_
    · rintro b y ⟨a,Q,hg,hb,hg'⟩
      refine ⟨a,_,hg,hb,?_⟩
      intro W hw
      obtain ⟨_,rfl,h'⟩ := hg' _ hw
      exact ⟨_,rfl,h'⟩
    intro x k Q hs
    cases hs with
    | StateTransformStep hs he =>
      subst_vars
      rcases map_seq_left_inv m₁ m₂ (link_filter R) x σ₂ (MLFRecv SPLeft e,s) k _ hs with
        ⟨L,hstep,rfl,hq⟩ | ⟨a,L,p',r,ok,hstep,hf,hq⟩
      · refine ⟨none,L,hstep,?_,fun _ => ⟨rfl,fun y hy => ⟨_,rfl,hq y hy⟩⟩⟩
        rintro ⟨a,T,hg,hb,hg'⟩
        refine ⟨a,_,hg,hb,?_⟩
        intro W hw
        obtain ⟨y,hy,h'⟩ := hg' _ hw
        exact ⟨(((MLFRecv SPLeft e,s),y),σ₂),⟨_,rfl,hq y hy⟩,h'⟩
      · refine ⟨some a,L,hstep,?_,by intro he; cases he⟩
        rintro ⟨b,T,hg,hb,hg'⟩
        cases hf
        refine ⟨b,_,hg rfl,hb,?_⟩
        intro W hw
        obtain ⟨y,hy,h'⟩ := hg' _ hw
        exact ⟨(((MLFRun (some SPLeft),s),y),σ₂),⟨_,rfl,hq y hy⟩,h'⟩

@[rocq_alias dimsum.core.link.link_trans_step_right_recv_i]
theorem link_trans_step_right_recv_i (R : LinkRel EV S)
    (m₁ m₂ : ModTrans (io_event EV)) (s : S) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state)
    (e : EV) (P) [h : TStepI m₂ σ₂ P] :
    TStepI (link_trans R m₁ m₂) (((MLFRecv SPRight e,s),σ₁),σ₂) (fun G => P (fun b κ Q =>
      match κ with
      | none => G b none (fun G' => Q (fun x => G' (((MLFRecv SPRight e,s),σ₁),x)))
      | some a => a = (Incoming,e) → G b none (fun G' => Q (fun x => G' (((MLFRun (some SPRight),s),σ₁),x))))) where
  tstepi_proof _ hp := by
    refine steps_impl_submodule m₂ (link_trans R m₁ m₂) (fun x => (((MLFRecv SPRight e,s),σ₁),x))
      σ₂ _ _ (h.tstepi_proof _ hp) ?_ ?_
    · rintro b y ⟨a,Q,hg,hb,hg'⟩
      refine ⟨a,_,hg,hb,?_⟩
      intro W hw
      obtain ⟨_,rfl,h'⟩ := hg' _ hw
      exact ⟨_,rfl,h'⟩
    intro x k Q hs
    cases hs with
    | StateTransformStep hs he =>
      subst_vars
      rcases map_seq_right_inv m₁ m₂ (link_filter R) σ₁ x (MLFRecv SPRight e,s) k _ hs with
        ⟨L,hstep,rfl,hq⟩ | ⟨a,L,p',r,ok,hstep,hf,hq⟩
      · refine ⟨none,L,hstep,?_,fun _ => ⟨rfl,fun y hy => ⟨_,rfl,hq y hy⟩⟩⟩
        rintro ⟨a,T,hg,hb,hg'⟩
        refine ⟨a,_,hg,hb,?_⟩
        intro W hw
        obtain ⟨y,hy,h'⟩ := hg' _ hw
        exact ⟨(((MLFRecv SPRight e,s),σ₁),y),⟨_,rfl,hq y hy⟩,h'⟩
      · refine ⟨some a,L,hstep,?_,by intro he; cases he⟩
        rintro ⟨b,T,hg,hb,hg'⟩
        cases hf
        refine ⟨b,_,hg rfl,hb,?_⟩
        intro W hw
        obtain ⟨y,hy,h'⟩ := hg' _ hw
        exact ⟨(((MLFRun (some SPRight),s),σ₁),y),⟨_,rfl,hq y hy⟩,h'⟩

@[rocq_alias dimsum.core.link.link_trans_step_none_i]
theorem link_trans_step_none_i (R : LinkRel EV S)
    (m₁ : ModTrans.{s,e} (io_event EV)) (m₂ : ModTrans.{v,e} (io_event EV))
    (s : S) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state) :
    TStepI (link_trans R m₁ m₂) (((MLFRun none,s),σ₁),σ₂) (fun G =>
      ∀ a p' s' a' ok, R none s a (some p') s' a' ok →
        G true (¿a') (fun G' => G' (((link_to_case ok (some p') a',s'),σ₁),σ₂))) where
  tstepi_proof _ hg := by
    apply steps_impl_step_end
    intro k P hs
    cases hs with
    | @StateTransformStep z _ Q hs he =>
      subst z
      change (product_trans (seq_product_trans m₁ m₂)
        (map_mod_trans (link_filter.{max s v,e,t} R))).m_state → Prop at Q
      cases hs with
      | FilterStep hs hr =>
        change product_step (seq_product_trans m₁ m₂) (map_mod_trans (link_filter.{max s v,e,t} R))
          (((none,σ₁),σ₂),((MLFRun none,s),true)) _ _ at hs
        cases hs with
        | ProductStepL h => cases h with | SPNoneS => cases hr
        | ProductStepR h => cases h with | MapS _ => cases hr
        | @ProductStepBoth a _ _ _ _ _ h hf =>
          cases hf with
          | @MapS _ a' out c ok hf =>
            change some (a',out) = some (a,k) at hr
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr)
            cases h with
            | SPNoneS =>
              cases hf with
              | @MLFNoneS _ a p' s' e' _ hr =>
                refine ⟨true,_,hg _ _ _ _ _ hr,id,?_⟩
                intro W hw
                exact ⟨_,⟨_,link_state_trans_next R m₁ m₂ (some p') e' ok s' σ₁ σ₂,rfl,rfl⟩,hw⟩

@[rocq_alias dimsum.core.link.link_trans_step_left_s]
theorem link_trans_step_left_s (R : LinkRel EV S)
    (m₁ : ModTrans.{s,e} (io_event EV)) (m₂ : ModTrans.{v,e} (io_event EV))
    (s : S) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state)
    (P) [h : TStepS m₁ σ₁ P] :
    TStepS (link_trans R m₁ m₂) (((MLFRun (some SPLeft),s),σ₁),σ₂) (fun G => P (fun κ Q =>
      match κ with
      | none => G none (fun G' => Q (fun x => G' (((MLFRun (some SPLeft),s),x),σ₂)))
      | some (Outgoing,a) => ∃ p' s' a' ok, R (some SPLeft) s a p' s' a' ok ∧
          G (match p',ok with | none,true => ¡a' | _,_ => none)
            (fun G' => Q (fun x => G' (((link_to_case ok p' a',s'),x),σ₂)))
      | some _ => False)) where
  tsteps_proof _ hp := by
    obtain ⟨k,Q,hg,hg'⟩ := h.tsteps_proof _ hp
    clear h
    have rule := state_transform_tstep_s
      (map_trans (seq_product_trans m₁ m₂) (link_filter R))
      (link_state_trans R m₁ m₂) (((MLFRun (some SPLeft),s),σ₁),σ₂) _ (h :=
        map_trans_step_s.{max s v t,e,e} (seq_product_trans m₁ m₂)
          (link_filter.{max s v,e,t} R)
          ((some SPLeft,σ₁),σ₂) (MLFRun (some SPLeft),s) _)
    rcases k with _ | ⟨(_ | _),a⟩
    · refine ⟨_,_,hg,?_⟩
      intro W hw
      refine steps_spec_tstep_s _ _ _ _ (h := rule) ?_
      refine ⟨none,some SPLeft,rfl,none,(MLFRun (some SPLeft),s),true,⟨rfl,rfl,rfl⟩,rfl,?_⟩
      refine steps_spec_mono _ _ _ _ _ (hg' _ hw) ?_
      rintro y hy z he
      obtain rfl := link_state_trans_inj R m₁ m₂ (x := (((MLFRun (some SPLeft),s),y),σ₂)) (y := z) he
      exact hy
    · exact False.elim hg
    · obtain ⟨p',s',a',ok,hr,hg⟩ := hg
      refine ⟨_,_,hg,?_⟩
      intro W hw
      refine steps_spec_tstep_s _ _ _ _ (h := rule) ?_
      refine ⟨¡a,p',trivial,_,_,ok,MLFLeftS hr,rfl,?_⟩
      refine steps_spec_mono _ _ _ _ _ (hg' _ hw) ?_
      rintro y hy z he
      have hnext := link_state_trans_next R m₁ m₂ p' a' ok s' y σ₂
      obtain rfl := link_state_trans_inj R m₁ m₂ (y := z) (hnext.symm.trans he)
      exact hy

@[rocq_alias dimsum.core.link.link_trans_step_right_s]
theorem link_trans_step_right_s (R : LinkRel EV S)
    (m₁ : ModTrans.{s,e} (io_event EV)) (m₂ : ModTrans.{v,e} (io_event EV))
    (s : S) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state)
    (P) [h : TStepS m₂ σ₂ P] :
    TStepS (link_trans R m₁ m₂) (((MLFRun (some SPRight),s),σ₁),σ₂) (fun G => P (fun κ Q =>
      match κ with
      | none => G none (fun G' => Q (fun x => G' (((MLFRun (some SPRight),s),σ₁),x)))
      | some (Outgoing,a) => ∃ p' s' a' ok, R (some SPRight) s a p' s' a' ok ∧
          G (match p',ok with | none,true => ¡a' | _,_ => none)
            (fun G' => Q (fun x => G' (((link_to_case ok p' a',s'),σ₁),x)))
      | some _ => False)) where
  tsteps_proof _ hp := by
    obtain ⟨k,Q,hg,hg'⟩ := h.tsteps_proof _ hp
    clear h
    have rule := state_transform_tstep_s
      (map_trans (seq_product_trans m₁ m₂) (link_filter R))
      (link_state_trans R m₁ m₂) (((MLFRun (some SPRight),s),σ₁),σ₂) _ (h :=
        map_trans_step_s.{max s v t,e,e} (seq_product_trans m₁ m₂)
          (link_filter.{max s v,e,t} R)
          ((some SPRight,σ₁),σ₂) (MLFRun (some SPRight),s) _)
    rcases k with _ | ⟨(_ | _),a⟩
    · refine ⟨_,_,hg,?_⟩
      intro W hw
      refine steps_spec_tstep_s _ _ _ _ (h := rule) ?_
      refine ⟨none,some SPRight,rfl,none,(MLFRun (some SPRight),s),true,⟨rfl,rfl,rfl⟩,rfl,?_⟩
      refine steps_spec_mono _ _ _ _ _ (hg' _ hw) ?_
      rintro y hy z he
      obtain rfl := link_state_trans_inj R m₁ m₂ (x := (((MLFRun (some SPRight),s),σ₁),y)) (y := z) he
      exact hy
    · exact False.elim hg
    · obtain ⟨p',s',a',ok,hr,hg⟩ := hg
      refine ⟨_,_,hg,?_⟩
      intro W hw
      refine steps_spec_tstep_s _ _ _ _ (h := rule) ?_
      refine ⟨¡a,p',trivial,_,_,ok,MLFRightS hr,rfl,?_⟩
      refine steps_spec_mono _ _ _ _ _ (hg' _ hw) ?_
      rintro y hy z he
      have hnext := link_state_trans_next R m₁ m₂ p' a' ok s' σ₁ y
      obtain rfl := link_state_trans_inj R m₁ m₂ (y := z) (hnext.symm.trans he)
      exact hy

@[rocq_alias dimsum.core.link.link_trans_step_left_recv_s]
theorem link_trans_step_left_recv_s (R : LinkRel EV S)
    (m₁ : ModTrans.{s,e} (io_event EV)) (m₂ : ModTrans.{v,e} (io_event EV))
    (s : S) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state)
    (e : EV) (P) [h : TStepS m₁ σ₁ P] :
    TStepS (link_trans R m₁ m₂) (((MLFRecv SPLeft e,s),σ₁),σ₂) (fun G => P (fun κ Q =>
      match κ with
      | none => G none (fun G' => Q (fun x => G' (((MLFRecv SPLeft e,s),x),σ₂)))
      | some (Incoming,a) => G none (fun G' => e = a ∧ Q (fun x => G' (((MLFRun (some SPLeft),s),x),σ₂)))
      | some _ => False)) where
  tsteps_proof _ hp := by
    obtain ⟨k,Q,hg,hg'⟩ := h.tsteps_proof _ hp
    clear h
    have rule := state_transform_tstep_s
      (map_trans (seq_product_trans m₁ m₂) (link_filter R))
      (link_state_trans R m₁ m₂) (((MLFRecv SPLeft e,s),σ₁),σ₂) _ (h :=
        map_trans_step_s.{max s v t,e,e} (seq_product_trans m₁ m₂)
          (link_filter.{max s v,e,t} R)
          ((some SPLeft,σ₁),σ₂) (MLFRecv SPLeft e,s) _)
    rcases k with _ | ⟨(_ | _),a⟩
    · refine ⟨_,_,hg,?_⟩
      intro W hw
      refine steps_spec_tstep_s _ _ _ _ (h := rule) ?_
      refine ⟨none,some SPLeft,rfl,none,(MLFRecv SPLeft e,s),true,⟨rfl,rfl,rfl⟩,rfl,?_⟩
      refine steps_spec_mono _ _ _ _ _ (hg' _ hw) ?_
      rintro y hy z he
      obtain rfl := link_state_trans_inj R m₁ m₂ (x := (((MLFRecv SPLeft e,s),y),σ₂)) (y := z) he
      exact hy
    · refine ⟨_,_,hg,?_⟩
      rintro W ⟨rfl,hw⟩
      refine steps_spec_tstep_s _ _ _ _ (h := rule) ?_
      refine ⟨¿e,some SPLeft,trivial,none,(MLFRun (some SPLeft),s),true,MLFLeftRecvS,rfl,?_⟩
      refine steps_spec_mono _ _ _ _ _ (hg' _ hw) ?_
      rintro y hy z he
      obtain rfl := link_state_trans_inj R m₁ m₂ (x := (((MLFRun (some SPLeft),s),y),σ₂)) (y := z) he
      exact hy
    · exact False.elim hg

@[rocq_alias dimsum.core.link.link_trans_step_right_recv_s]
theorem link_trans_step_right_recv_s (R : LinkRel EV S)
    (m₁ : ModTrans.{s,e} (io_event EV)) (m₂ : ModTrans.{v,e} (io_event EV))
    (s : S) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state)
    (e : EV) (P) [h : TStepS m₂ σ₂ P] :
    TStepS (link_trans R m₁ m₂) (((MLFRecv SPRight e,s),σ₁),σ₂) (fun G => P (fun κ Q =>
      match κ with
      | none => G none (fun G' => Q (fun x => G' (((MLFRecv SPRight e,s),σ₁),x)))
      | some (Incoming,a) => G none (fun G' => e = a ∧ Q (fun x => G' (((MLFRun (some SPRight),s),σ₁),x)))
      | some _ => False)) where
  tsteps_proof _ hp := by
    obtain ⟨k,Q,hg,hg'⟩ := h.tsteps_proof _ hp
    clear h
    have rule := state_transform_tstep_s
      (map_trans (seq_product_trans m₁ m₂) (link_filter R))
      (link_state_trans R m₁ m₂) (((MLFRecv SPRight e,s),σ₁),σ₂) _ (h :=
        map_trans_step_s.{max s v t,e,e} (seq_product_trans m₁ m₂)
          (link_filter.{max s v,e,t} R)
          ((some SPRight,σ₁),σ₂) (MLFRecv SPRight e,s) _)
    rcases k with _ | ⟨(_ | _),a⟩
    · refine ⟨_,_,hg,?_⟩
      intro W hw
      refine steps_spec_tstep_s _ _ _ _ (h := rule) ?_
      refine ⟨none,some SPRight,rfl,none,(MLFRecv SPRight e,s),true,⟨rfl,rfl,rfl⟩,rfl,?_⟩
      refine steps_spec_mono _ _ _ _ _ (hg' _ hw) ?_
      rintro y hy z he
      obtain rfl := link_state_trans_inj R m₁ m₂ (x := (((MLFRecv SPRight e,s),σ₁),y)) (y := z) he
      exact hy
    · refine ⟨_,_,hg,?_⟩
      rintro W ⟨rfl,hw⟩
      refine steps_spec_tstep_s _ _ _ _ (h := rule) ?_
      refine ⟨¿e,some SPRight,trivial,none,(MLFRun (some SPRight),s),true,MLFRightRecvS,rfl,?_⟩
      refine steps_spec_mono _ _ _ _ _ (hg' _ hw) ?_
      rintro y hy z he
      obtain rfl := link_state_trans_inj R m₁ m₂ (x := (((MLFRun (some SPRight),s),σ₁),y)) (y := z) he
      exact hy
    · exact False.elim hg

@[rocq_alias dimsum.core.link.link_trans_step_none_s]
theorem link_trans_step_none_s (R : LinkRel EV S)
    (m₁ : ModTrans.{s,e} (io_event EV)) (m₂ : ModTrans.{v,e} (io_event EV))
    (s : S) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state) :
    TStepS (link_trans R m₁ m₂) (((MLFRun none,s),σ₁),σ₂) (fun G =>
      ∃ a p' s' a' ok, R none s a (some p') s' a' ok ∧
        G (¿a') (fun G' => G' (((link_to_case ok (some p') a',s'),σ₁),σ₂))) where
  tsteps_proof _ hp := by
    obtain ⟨a,p',s',a',ok,hr,hg⟩ := hp
    refine ⟨_,_,hg,?_⟩
    intro W hw
    have rule := state_transform_tstep_s
      (map_trans (seq_product_trans m₁ m₂) (link_filter R))
      (link_state_trans R m₁ m₂) (((MLFRun none,s),σ₁),σ₂) _ (h :=
        map_trans_step_s.{max s v t,e,e} (seq_product_trans m₁ m₂)
          (link_filter.{max s v,e,t} R)
          ((none,σ₁),σ₂) (MLFRun none,s) _)
    refine steps_spec_tstep_s _ _ _ _ (h := rule) ?_
    refine ⟨some p',_,_,ok,MLFNoneS hr,rfl,?_⟩
    intro z he
    have hnext := link_state_trans_next R m₁ m₂ (some p') a' ok s' σ₁ σ₂
    obtain rfl := link_state_trans_inj R m₁ m₂ (y := z) (hnext.symm.trans he)
    exact hw

@[rocq_alias dimsum.core.link.link_trans_step_ub_s]
theorem link_trans_step_ub_s (R : LinkRel EV S)
    (m₁ m₂ : ModTrans (io_event EV)) (s : S) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state)
    (sp : SeqProductCase) :
    TStepS (link_trans R m₁ m₂) (((MLFUb sp,s),σ₁),σ₂) (fun G => G none (fun _ => True)) where
  tsteps_proof _ hg := by
    refine ⟨_,_,hg,?_⟩
    intro W _
    haveI := map_trans_ub_s (seq_product_trans m₁ m₂) (link_filter R) ((sp,σ₁),σ₂) (MLFUb sp,s)
    unfold link_trans
    apply steps_spec_tstep_s; dsimp only
    exact ⟨rfl,trivial⟩

@[rocq_alias dimsum.core.link.link_trans_step_link_to_case_s]
theorem link_trans_step_link_to_case_s (R : LinkRel EV S)
    (m₁ m₂ : ModTrans (io_event EV)) (s : S) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state)
    (sp : SeqProductCase) (P : Prop) [Decidable P] (a : EV) :
    TStepS (link_trans R m₁ m₂) (((link_to_case (decide P) sp a,s),σ₁),σ₂)
      (fun G => G none (fun G' => P → G' (((link_to_case true sp a,s),σ₁),σ₂))) where
  tsteps_proof _ hg := by
    refine ⟨_,_,hg,?_⟩
    intro W hw
    by_cases h : P
    · rw [decide_eq_true h]
      exact steps_spec_end _ _ _ (hw h)
    · rw [decide_eq_false h]
      change (((MLFUb sp,s),σ₁),σ₂) -{link_trans R m₁ m₂,none}->ₛ W
      haveI := map_trans_ub_s (seq_product_trans m₁ m₂) (link_filter R) ((sp,σ₁),σ₂) (MLFUb sp,s)
      unfold link_trans
      apply steps_spec_tstep_s; dsimp only
      exact ⟨rfl,trivial⟩

attribute [instance 980]
  link_trans_step_left_i link_trans_step_right_i
  link_trans_step_left_recv_i link_trans_step_right_recv_i link_trans_step_none_i
  link_trans_step_left_s link_trans_step_right_s
  link_trans_step_left_recv_s link_trans_step_right_recv_s link_trans_step_none_s
  link_trans_step_ub_s
attribute [instance 970] link_trans_step_link_to_case_s

@[rocq_alias dimsum.core.link.LinkingFunctional]
class LinkingFunctional (R : LinkRel EV S) where
  linkFunctionalF : SeqProductCase → S → EV → Option ((SeqProductCase × S) × EV)
  linkFunctionalRel (p : SeqProductCase) (s : S) (a : EV) (p' : SeqProductCase)
      (s' : S) (a' : EV) (ok : Bool) :
    R p s a p' s' a' ok ↔ ok = true ∧ linkFunctionalF p s a = some ((p',s'),a')

attribute [rocq_alias dimsum.core.link.Build_LinkingFunctional] LinkingFunctional.mk
attribute [rocq_alias dimsum.core.link.linkFunctionalF] LinkingFunctional.linkFunctionalF
export LinkingFunctional (linkFunctionalF)

-- The source makes the relation argument explicit on both projections.
@[rocq_alias dimsum.core.link.linkFunctionalRel]
theorem linkFunctionalRel (R : LinkRel EV S) [h : LinkingFunctional R]
    (p : SeqProductCase) (s : S) (a : EV) (p' : SeqProductCase)
    (s' : S) (a' : EV) (ok : Bool) :
    R p s a p' s' a' ok ↔ ok = true ∧ linkFunctionalF R p s a = some ((p',s'),a') :=
  h.linkFunctionalRel p s a p' s' a' ok

/-! ## Swapping the linked modules (348–409) -/

private def linkCommInv {S₁ : Type t} {S₂ : Type v}
    (inv : SeqProductCase → S₁ → S₂ → Prop) (R₁ : LinkRel EV S₁) (R₂ : LinkRel EV S₂)
    (m₁ m₂ : ModTrans.{max s e t v,e} (io_event EV))
    (i : (link_trans R₁ m₁ m₂).m_state) (j : (link_trans R₂ m₂ m₁).m_state) : Prop :=
  ∃ p, (match i.1.1.1 with
    | MLFRun p' => p = p' ∧ j.1.1.1 = MLFRun (p.map sp_opp)
    | MLFRecv p' a => p = some p' ∧ j.1.1.1 = MLFRecv (sp_opp p') a
    | MLFUb _ => False) ∧ j.2 = i.1.2 ∧ j.1.2 = i.2 ∧ inv p i.1.1.2 j.1.1.2

@[rocq_alias dimsum.core.link.link_comm]
theorem link_comm {S₁ : Type t} {S₂ : Type v}
    (inv : SeqProductCase → S₁ → S₂ → Prop) (R₁ : LinkRel EV S₁) (R₂ : LinkRel EV S₂)
    (m₁ m₂ : Module.{max s e t v,e} (io_event EV)) (s₁ : S₁) (s₂ : S₂) :
    inv none s₁ s₂ →
    (∀ p s a p' s' a' ok t, R₁ p s a p' s' a' ok → inv p s t →
      ∃ t', R₂ (p.map sp_opp) t a (p'.map sp_opp) t' a' ok ∧ inv p' s' t') →
    trefines (link_mod R₁ m₁ m₂ s₁) (link_mod R₂ m₂ m₁ s₂) := by
  intro hi hc
  apply tsim_implies_trefines
  intro n
  refine tsim_remember (fun _ => linkCommInv.{e,t,s,v} inv R₁ R₂ m₁.m_trans m₂.m_trans)
    _ _ _ _ ⟨none,⟨rfl,rfl⟩,rfl,rfl,hi⟩ (fun _ _ _ _ _ => id) ?_
  rintro j _ loop ⟨⟨⟨c,s⟩,x⟩,y⟩ ⟨⟨⟨d,t⟩,y'⟩,x'⟩ ⟨p,hc',hx,hy,hinv⟩
  dsimp only at hx hy hinv
  subst x' y'
  cases c with
  | MLFUb => exact False.elim hc'
  | MLFRun q =>
    obtain ⟨rfl,hd⟩ := hc'
    dsimp only at hd
    subst d
    rcases p with _ | (_ | _) <;> dsimp only [Option.map, sp_opp]
    · tstep_i
      intro a p' s' a' ok hr
      obtain ⟨t',hr',hi'⟩ := hc _ _ _ _ _ _ _ _ hr hinv
      tstep_s
      refine ⟨a,sp_opp p',t',a',ok,hr',rfl,?_⟩
      cases ok with
      | false =>
        simp only [link_to_case, Bool.false_eq_true, ↓reduceIte]
        tstep_s
      | true => exact loop j _ _ (o_le.refl _) ⟨some p',⟨rfl,rfl⟩,rfl,rfl,hi'⟩
    · refine tsim_mirror m₁.m_trans x
        (fun m => link_trans R₁ m m₂.m_trans)
        (link_trans R₂ m₂.m_trans)
        (fun z => (((MLFRun (some SPLeft),s),z),y))
        (fun z => (((MLFRun (some SPRight),t),y),z)) _ _ ?_
      intro z l hl step
      tstep_both
      apply step
      rintro (_|ev) P hs hloop
      · tstep_trace
        exact ⟨none,tsim_mirror_s _ _ (fun _ => _) (fun _ => _) _ _ _ _ hs hloop⟩
      rcases ev with ⟨_,a⟩
      rintro p' s' a' ok hr rfl
      obtain ⟨t',hr',hi'⟩ := hc _ _ _ _ _ _ _ _ hr hinv
      tstep_trace
      refine ⟨¡a,p'.map sp_opp,t',a',ok,hr',?_⟩
      cases p' with
      | some p' =>
        refine steps_spec_step_end _ _ _ _ _ hs ?_
        intro u hu
        refine TTraceEnd ⟨u,hu,?_⟩ .nil
        cases ok with
        | false =>
          simp only [link_to_case, Bool.false_eq_true, ↓reduceIte]
          tstep_s
        | true => exact loop l _ _ hl ⟨some p',⟨rfl,rfl⟩,rfl,rfl,hi'⟩
      | none =>
        cases ok with
        | true =>
          refine ⟨tnil,.cons .nil,steps_spec_step_end _ _ _ _ _ hs ?_⟩
          intro u hu
          exact TTraceEnd ⟨u,hu,loop l _ _ hl ⟨none,⟨rfl,rfl⟩,rfl,rfl,hi'⟩⟩ .nil
        | false =>
          refine steps_spec_step_end _ _ _ _ _ hs ?_
          intro u hu
          refine TTraceEnd ⟨u,hu,?_⟩ .nil
          simp only [link_to_case, Bool.false_eq_true, ↓reduceIte]
          tstep_s
    · refine tsim_mirror m₂.m_trans y
        (link_trans R₁ m₁.m_trans)
        (fun m => link_trans R₂ m m₁.m_trans)
        (fun z => (((MLFRun (some SPRight),s),x),z))
        (fun z => (((MLFRun (some SPLeft),t),z),x)) _ _ ?_
      intro z l hl step
      tstep_both
      apply step
      rintro (_|ev) P hs hloop
      · tstep_trace
        exact ⟨none,tsim_mirror_s _ _ (fun _ => _) (fun _ => _) _ _ _ _ hs hloop⟩
      rcases ev with ⟨_,a⟩
      rintro p' s' a' ok hr rfl
      obtain ⟨t',hr',hi'⟩ := hc _ _ _ _ _ _ _ _ hr hinv
      tstep_trace
      refine ⟨¡a,p'.map sp_opp,t',a',ok,hr',?_⟩
      cases p' with
      | some p' =>
        refine steps_spec_step_end _ _ _ _ _ hs ?_
        intro u hu
        refine TTraceEnd ⟨u,hu,?_⟩ .nil
        cases ok with
        | false =>
          simp only [link_to_case, Bool.false_eq_true, ↓reduceIte]
          tstep_s
        | true => exact loop l _ _ hl ⟨some p',⟨rfl,rfl⟩,rfl,rfl,hi'⟩
      | none =>
        cases ok with
        | true =>
          refine ⟨tnil,.cons .nil,steps_spec_step_end _ _ _ _ _ hs ?_⟩
          intro u hu
          exact TTraceEnd ⟨u,hu,loop l _ _ hl ⟨none,⟨rfl,rfl⟩,rfl,rfl,hi'⟩⟩ .nil
        | false =>
          refine steps_spec_step_end _ _ _ _ _ hs ?_
          intro u hu
          refine TTraceEnd ⟨u,hu,?_⟩ .nil
          simp only [link_to_case, Bool.false_eq_true, ↓reduceIte]
          tstep_s
  | MLFRecv q a =>
    obtain ⟨rfl,hd⟩ := hc'
    dsimp only at hd
    subst d
    cases q <;> dsimp only [sp_opp]
    · refine tsim_mirror m₁.m_trans x
        (fun m => link_trans R₁ m m₂.m_trans)
        (link_trans R₂ m₂.m_trans)
        (fun z => (((MLFRecv SPLeft a,s),z),y))
        (fun z => (((MLFRecv SPRight a,t),y),z)) _ _ ?_
      intro z l hl step
      tstep_both
      apply step
      rintro (_|_) P hs hloop
      · tstep_trace
        exact ⟨none,tsim_mirror_s _ _ (fun _ => _) (fun _ => _) _ _ _ _ hs hloop⟩
      rintro rfl
      tstep_trace
      refine ⟨¿a,rfl,steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro u hu
      exact TTraceEnd ⟨u,hu,loop l _ _ hl ⟨some SPLeft,⟨rfl,rfl⟩,rfl,rfl,hinv⟩⟩ .nil
    · refine tsim_mirror m₂.m_trans y
        (link_trans R₁ m₁.m_trans)
        (fun m => link_trans R₂ m m₁.m_trans)
        (fun z => (((MLFRecv SPRight a,s),x),z))
        (fun z => (((MLFRecv SPLeft a,t),z),x)) _ _ ?_
      intro z l hl step
      tstep_both
      apply step
      rintro (_|_) P hs hloop
      · tstep_trace
        exact ⟨none,tsim_mirror_s _ _ (fun _ => _) (fun _ => _) _ _ _ _ hs hloop⟩
      rintro rfl
      tstep_trace
      refine ⟨¿a,rfl,steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro u hu
      exact TTraceEnd ⟨u,hu,loop l _ _ hl ⟨some SPRight,⟨rfl,rfl⟩,rfl,rfl,hinv⟩⟩ .nil

/-! ## Associativity (411–740) -/

@[rocq_alias dimsum.core.link.link_assoc_side]
inductive LinkAssocSide where
  | LALeft
  | LAMiddle
  | LARight

attribute [rocq_alias dimsum.core.link.LALeft] LinkAssocSide.LALeft
attribute [rocq_alias dimsum.core.link.LAMiddle] LinkAssocSide.LAMiddle
attribute [rocq_alias dimsum.core.link.LARight] LinkAssocSide.LARight
export LinkAssocSide (LALeft LAMiddle LARight)

@[rocq_alias dimsum.core.link.link_assoc_linker]
inductive LinkAssocLinker where
  | LA_1_23
  | LA_23
  | LA_12_3
  | LA_12

attribute [rocq_alias dimsum.core.link.LA_1_23] LinkAssocLinker.LA_1_23
attribute [rocq_alias dimsum.core.link.LA_23] LinkAssocLinker.LA_23
attribute [rocq_alias dimsum.core.link.LA_12_3] LinkAssocLinker.LA_12_3
attribute [rocq_alias dimsum.core.link.LA_12] LinkAssocLinker.LA_12
export LinkAssocLinker (LA_1_23 LA_23 LA_12_3 LA_12)

@[rocq_alias dimsum.core.link.la_side_to_sp_side]
def la_side_to_sp_side (ln : LinkAssocLinker) (la : Option LinkAssocSide) : Option SeqProductSide :=
  match ln with
  | LA_1_23 => match la with
    | some LALeft => some SPLeft
    | some LAMiddle => some SPRight
    | some LARight => some SPRight
    | none => none
  | LA_23 => match la with
    | some LALeft => none
    | some LAMiddle => some SPLeft
    | some LARight => some SPRight
    | none => none
  | LA_12_3 => match la with
    | some LALeft => some SPLeft
    | some LAMiddle => some SPLeft
    | some LARight => some SPRight
    | none => none
  | LA_12 => match la with
    | some LALeft => some SPLeft
    | some LAMiddle => some SPRight
    | some LARight => none
    | none => none

@[rocq_alias dimsum.core.link.la_wrap_R]
def la_wrap_R (R : LinkRel EV S) (pdest : SeqProductCase) : LinkRel EV S :=
  fun p s a p' s' a' ok =>
    if decide (p = pdest) then p = p' ∧ s' = s ∧ a' = a ∧ ok = true
    else R p s a p' s' a' ok

@[rocq_alias dimsum.core.link.la_side_to_fst_1_23]
def la_side_to_fst_1_23 (la : Option LinkAssocSide) : LinkAssocLinker :=
  match la with
  | some LALeft => LA_1_23
  | some LAMiddle => LA_23
  | some LARight => LA_23
  | none => LA_1_23

@[rocq_alias dimsum.core.link.la_side_to_fst_12_3]
def la_side_to_fst_12_3 (la : Option LinkAssocSide) : LinkAssocLinker :=
  match la with
  | some LALeft => LA_12
  | some LAMiddle => LA_12
  | some LARight => LA_12_3
  | none => LA_12_3

@[rocq_alias dimsum.core.link.la_side_to_snd_1_23]
def la_side_to_snd_1_23 (la : Option LinkAssocSide) : LinkAssocLinker :=
  match la with
  | some LALeft => LA_23
  | some LAMiddle => LA_1_23
  | some LARight => LA_1_23
  | none => LA_23

@[rocq_alias dimsum.core.link.la_side_to_snd_12_3]
def la_side_to_snd_12_3 (la : Option LinkAssocSide) : LinkAssocLinker :=
  match la with
  | some LALeft => LA_12_3
  | some LAMiddle => LA_12_3
  | some LARight => LA_12
  | none => LA_12

@[rocq_alias dimsum.core.link.la_sel_state]
def la_sel_state (ln : LinkAssocLinker) (s1_23 s23 s12_3 s12 : S) : S :=
  match ln with
  | LA_1_23 => s1_23
  | LA_23 => s23
  | LA_12_3 => s12_3
  | LA_12 => s12

@[rocq_alias dimsum.core.link.la_sel_state_rev]
def la_sel_state_rev (la : Option LinkAssocSide) (ln : LinkAssocLinker)
    (sf₁ sf₂ ss₁ ss₂ : S) : S :=
  match la with
  | some LALeft => match ln with
    | LA_1_23 => sf₁
    | LA_23 => ss₁
    | LA_12_3 => ss₂
    | LA_12 => sf₂
  | some LAMiddle => match ln with
    | LA_1_23 => ss₁
    | LA_23 => sf₁
    | LA_12_3 => ss₂
    | LA_12 => sf₂
  | some LARight => match ln with
    | LA_1_23 => ss₁
    | LA_23 => sf₁
    | LA_12_3 => sf₂
    | LA_12 => ss₂
  | none => match ln with
    | LA_1_23 => sf₁
    | LA_23 => ss₁
    | LA_12_3 => sf₂
    | LA_12 => ss₂

@[rocq_alias dimsum.core.link.la_sel_state_rev_fst_1_23]
theorem la_sel_state_rev_fst_1_23 (s x : S) (la : Option LinkAssocSide) :
    la_sel_state_rev la (la_side_to_fst_1_23 la) s x x x = s := by
  rcases la with _ | (_ | _ | _) <;> rfl

@[rocq_alias dimsum.core.link.la_sel_state_rev_fst_12_3]
theorem la_sel_state_rev_fst_12_3 (s x : S) (la : Option LinkAssocSide) :
    la_sel_state_rev la (la_side_to_fst_12_3 la) x s x x = s := by
  rcases la with _ | (_ | _ | _) <;> rfl

@[rocq_alias dimsum.core.link.la_sel_state_rev_snd_1_23]
theorem la_sel_state_rev_snd_1_23 (s x : S) (la : Option LinkAssocSide) :
    la_sel_state_rev la (la_side_to_snd_1_23 la) x x s x = s := by
  rcases la with _ | (_ | _ | _) <;> rfl

@[rocq_alias dimsum.core.link.la_sel_state_rev_snd_12_3]
theorem la_sel_state_rev_snd_12_3 (s x : S) (la : Option LinkAssocSide) :
    la_sel_state_rev la (la_side_to_snd_12_3 la) x x x s = s := by
  rcases la with _ | (_ | _ | _) <;> rfl

section Assoc

variable (R : LinkAssocLinker → LinkRel EV S)
    (inv : Option LinkAssocSide → S → S → S → S → Prop)
    (m₁ m₂ m₃ : Module.{max s e t,e} (io_event EV))

local notation "assocI" =>
  link_trans (R LA_1_23) m₁.m_trans (link_trans (R LA_23) m₂.m_trans m₃.m_trans)
local notation "assocS" =>
  link_trans (R LA_12_3) (link_trans (R LA_12) m₁.m_trans m₂.m_trans) m₃.m_trans

private def linkAssocInv (i : (assocI).m_state) (j : (assocS).m_state) : Prop :=
  ∃ a, i.1.1.1 = MLFRun (la_side_to_sp_side LA_1_23 a) ∧
    i.2.1.1.1 = MLFRun (la_side_to_sp_side LA_23 a) ∧
    j.1.1.1 = MLFRun (la_side_to_sp_side LA_12_3 a) ∧
    j.1.2.1.1.1 = MLFRun (la_side_to_sp_side LA_12 a) ∧
    j.1.2.1.2 = i.1.2 ∧ j.1.2.2 = i.2.1.2 ∧ j.2 = i.2.2 ∧
    inv a i.1.1.2 i.2.1.1.2 j.1.1.2 j.1.2.1.1.2

private abbrev assocLoop (n : Ordinal) : Prop :=
  ∀ j x y, j ⊆ n → linkAssocInv.{e,t,s} R inv m₁ m₂ m₃ x y → x ⪯{assocI,assocS,j,true} y

variable (s1_23 s23 s12_3 s12 : S) (x : m₁.m_trans.m_state) (y : m₂.m_trans.m_state)
    (z : m₃.m_trans.m_state) (n : Ordinal.{max s e t})

-- The same three receive arguments recur after different traversals.

private theorem linkAssocRecvLeft
    (loop : assocLoop.{e,t,s} R inv m₁ m₂ m₃ n) (a : EV) (hi : inv (some LALeft) s1_23 s23 s12_3 s12) :
    (((MLFRecv SPLeft a,s1_23),x),(((MLFRun none,s23),y),z))
      ⪯{assocI,assocS,n,true}
      (((MLFRun (some SPLeft),s12_3),(((MLFRecv SPLeft a,s12),x),y)),z) := by
  refine tsim_mirror m₁.m_trans x
    (fun _ => assocI)
    (fun _ => assocS)
    (fun w => (((MLFRecv SPLeft a,s1_23),w),(((MLFRun none,s23),y),z)))
    (fun w => (((MLFRun (some SPLeft),s12_3),(((MLFRecv SPLeft a,s12),w),y)),z)) _ _ ?_
  intro u j hj step
  tstep_both
  apply step
  rintro (_|_) P hs hloop
  · tstep_trace
    exact ⟨none,tsim_mirror_s _ _ (fun _ => _) (fun _ => _) _ _ _ _ hs hloop⟩
  rintro rfl
  tstep_trace
  refine ⟨¿a,rfl,steps_spec_step_end _ _ _ _ _ hs ?_⟩
  intro v hv
  exact TTraceEnd ⟨v,hv,loop j _ _ (o_lt_impl_le _ _ hj)
    ⟨some LALeft,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hi⟩⟩ .nil

private theorem linkAssocRecvMiddle
    (loop : assocLoop.{e,t,s} R inv m₁ m₂ m₃ n) (a : EV) (hi : inv (some LAMiddle) s1_23 s23 s12_3 s12) :
    (((MLFRun (some SPRight),s1_23),x),(((MLFRecv SPLeft a,s23),y),z))
      ⪯{assocI,assocS,n,true}
      (((MLFRun (some SPLeft),s12_3),(((MLFRecv SPRight a,s12),x),y)),z) := by
  refine tsim_mirror m₂.m_trans y
    (fun _ => assocI)
    (fun _ => assocS)
    (fun w => (((MLFRun (some SPRight),s1_23),x),(((MLFRecv SPLeft a,s23),w),z)))
    (fun w => (((MLFRun (some SPLeft),s12_3),(((MLFRecv SPRight a,s12),x),w)),z)) _ _ ?_
  intro u j hj step
  tstep_both
  apply step
  rintro (_|_) P hs hloop
  · tstep_trace
    exact ⟨none,tsim_mirror_s _ _ (fun _ => _) (fun _ => _) _ _ _ _ hs hloop⟩
  rintro rfl
  tstep_trace
  refine ⟨¿a,rfl,steps_spec_step_end _ _ _ _ _ hs ?_⟩
  intro v hv
  exact TTraceEnd ⟨v,hv,loop j _ _ (o_lt_impl_le _ _ hj)
    ⟨some LAMiddle,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hi⟩⟩ .nil

private theorem linkAssocRecvRight
    (loop : assocLoop.{e,t,s} R inv m₁ m₂ m₃ n) (a : EV) (hi : inv (some LARight) s1_23 s23 s12_3 s12) :
    (((MLFRun (some SPRight),s1_23),x),(((MLFRecv SPRight a,s23),y),z))
      ⪯{assocI,assocS,n,true}
      (((MLFRecv SPRight a,s12_3),(((MLFRun none,s12),x),y)),z) := by
  refine tsim_mirror m₃.m_trans z
    (fun _ => assocI)
    (fun _ => assocS)
    (fun u => (((MLFRun (some SPRight),s1_23),x),(((MLFRecv SPRight a,s23),y),u)))
    (fun u => (((MLFRecv SPRight a,s12_3),(((MLFRun none,s12),x),y)),u)) _ _ ?_
  intro u j hj step
  tstep_both
  apply step
  rintro (_|_) P hs hloop
  · tstep_trace
    exact ⟨none,tsim_mirror_s _ _ (fun _ => _) (fun _ => _) _ _ _ _ hs hloop⟩
  rintro rfl
  tstep_trace
  refine ⟨¿a,rfl,steps_spec_step_end _ _ _ _ _ hs ?_⟩
  intro v hv
  exact TTraceEnd ⟨v,hv,loop j _ _ (o_lt_impl_le _ _ hj)
    ⟨some LARight,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hi⟩⟩ .nil

variable (preserve : ∀ l p s a p' s' a' ok, R l p s a p' s' a' ok → a = a')
    (traverse : ∀ la p₁' s1_23 s23 s12_3 s12 sf₁' a₁ a₁' ok₁,
      let f₁ := la_side_to_fst_1_23 la
      let f₂ := la_side_to_fst_12_3 la
      let d₁ := la_side_to_snd_1_23 la
      let d₂ := la_side_to_snd_12_3 la
      inv la s1_23 s23 s12_3 s12 →
      R f₁ (la_side_to_sp_side f₁ la) (la_sel_state f₁ s1_23 s23 s12_3 s12)
        a₁ p₁' sf₁' a₁' ok₁ →
      ∃ la' sf₂', la_side_to_sp_side f₁ la' = p₁' ∧ ok₁ = true ∧
        R f₂ (la_side_to_sp_side f₂ la) (la_sel_state f₂ s1_23 s23 s12_3 s12)
          a₁ (la_side_to_sp_side f₂ la') sf₂' a₁' ok₁ ∧
        ∀ p₂' ss₁' a₂' ok₂,
          la_wrap_R (R d₁) (la_side_to_sp_side d₁ la') (la_side_to_sp_side d₁ la)
            (la_sel_state d₁ s1_23 s23 s12_3 s12) a₂' p₂' ss₁' a₁' ok₂ →
          ∃ ss₂', la_side_to_sp_side d₁ la' = p₂' ∧ ok₂ = true ∧
            la_wrap_R (R d₂) (la_side_to_sp_side d₂ la') (la_side_to_sp_side d₂ la)
              (la_sel_state d₂ s1_23 s23 s12_3 s12) a₂' (la_side_to_sp_side d₂ la') ss₂' a₁' ok₂ ∧
            inv la'
              (la_sel_state_rev la LA_1_23 sf₁' sf₂' ss₁' ss₂')
              (la_sel_state_rev la LA_23 sf₁' sf₂' ss₁' ss₂')
              (la_sel_state_rev la LA_12_3 sf₁' sf₂' ss₁' ss₂')
              (la_sel_state_rev la LA_12 sf₁' sf₂' ss₁' ss₂'))

include preserve traverse in
private theorem linkAssocFromLeft [VisNoAng m₁.m_trans]
    (loop : assocLoop.{e,t,s} R inv m₁ m₂ m₃ n) (hi : inv (some LALeft) s1_23 s23 s12_3 s12) :
    (((MLFRun (some SPLeft),s1_23),x),(((MLFRun none,s23),y),z))
      ⪯{assocI,assocS,n,false}
      (((MLFRun (some SPLeft),s12_3),(((MLFRun (some SPLeft),s12),x),y)),z) := by
  tstep_both
  apply steps_impl_step_end
  rintro (_ | ⟨_,a⟩) P hs
  · tstep_trace
    refine ⟨none,steps_spec_step_end _ _ _ _ _ hs ?_⟩
    intro w hw
    exact TTraceEnd ⟨w,hw,loop n _ _ (o_le.refl _)
      ⟨some LALeft,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hi⟩⟩ .nil
  rintro p' sf₁ a' ok hr rfl
  obtain ⟨la',sf₂,he,hk,hr',cont⟩ := traverse (some LALeft) _ _ _ _ _ _ _ _ _ hi hr
  subst p' ok
  rcases la' with _ | (_ | _ | _)
  · tstep_trace
    obtain ⟨ss₂,_,_,hs₂,hi'⟩ := cont none s23 a' true ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨¡a,none,sf₂,a',true,hr',none,ss₂,a',true,hs₂,
      tnil,.cons .nil,steps_spec_step_end _ _ _ _ _ hs ?_⟩
    intro w hw
    exact TTraceEnd ⟨w,hw,loop n _ _ (o_le.refl _)
      ⟨none,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hi'⟩⟩ .nil
  · tstep_trace
    refine ⟨¡a,some SPLeft,sf₂,a',true,hr',steps_spec_step_end _ _ _ _ _ hs ?_⟩
    intro w hw
    refine TTraceEnd ⟨w,hw,?_⟩ .nil
    obtain ⟨ss₂,_,_,hs₂,hi'⟩ := cont none s23 a' true ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨_,hss,_,_⟩ := hs₂
    subst ss₂
    exact linkAssocRecvLeft.{e,t,s} R inv m₁ m₂ m₃ sf₁ s23 s12_3 sf₂ w y z n loop a' hi'
  · tstep_trace
    refine ⟨¡a,some SPRight,sf₂,a',true,hr',steps_spec_step_end _ _ _ _ _ hs ?_⟩
    intro w hw
    refine TTraceEnd ⟨w,hw,?_⟩ .nil
    simp only [la_side_to_fst_1_23, la_side_to_sp_side, link_to_case, ↓reduceIte]
    tstep_i
    intro b q ss₁ a₂ ok₂ hr₂ he
    obtain rfl : a₂ = a' := (Prod.mk.inj he).2
    obtain ⟨ss₂,hq,hk,hs₂,hi'⟩ := cont (some q) ss₁ b ok₂ hr₂
    obtain rfl : SPLeft = q := Option.some.inj hq
    subst ok₂
    obtain ⟨_,hss,_,_⟩ := hs₂
    subst ss₂
    exact linkAssocRecvMiddle.{e,t,s} R inv m₁ m₂ m₃ sf₁ ss₁ s12_3 sf₂ w y z n loop a₂ hi'
  · obtain ⟨w,hw⟩ := vis_no_all (m := m₁.m_trans) _ _ _ hs
    refine TTraceEnd ⟨w,(hw w).mpr rfl,?_⟩ .nil
    simp only [la_side_to_fst_1_23, la_side_to_sp_side, link_to_case, ↓reduceIte]
    tstep_i
    intro b q ss₁ a₂ ok₂ hr₂ he
    obtain rfl : a₂ = a' := (Prod.mk.inj he).2
    obtain ⟨ss₂,hq,hk,hs₂,hi'⟩ := cont (some q) ss₁ b ok₂ hr₂
    obtain rfl : SPRight = q := Option.some.inj hq
    subst ok₂
    obtain rfl := preserve _ _ _ _ _ _ _ _ hr₂
    tstep_s
    refine ⟨¡a,none,sf₂,b,true,hr',some SPRight,ss₂,b,true,hs₂,
      steps_spec_step_end _ _ _ _ _ hs ?_⟩
    intro u hu
    obtain rfl := (hw u).mp hu
    exact linkAssocRecvRight.{e,t,s} R inv m₁ m₂ m₃ sf₁ ss₁ ss₂ sf₂ u y z n loop b hi'

include preserve traverse in
private theorem linkAssocFromMiddle
    (loop : assocLoop.{e,t,s} R inv m₁ m₂ m₃ n) (hi : inv (some LAMiddle) s1_23 s23 s12_3 s12) :
    (((MLFRun (some SPRight),s1_23),x),(((MLFRun (some SPLeft),s23),y),z))
      ⪯{assocI,assocS,n,false}
      (((MLFRun (some SPLeft),s12_3),(((MLFRun (some SPRight),s12),x),y)),z) := by
  tstep_both
  apply steps_impl_step_end
  rintro (_ | ⟨_,a⟩) P hs
  · tstep_trace
    refine ⟨none,steps_spec_step_end _ _ _ _ _ hs ?_⟩
    intro w hw
    exact TTraceEnd ⟨w,hw,loop n _ _ (o_le.refl _)
      ⟨some LAMiddle,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hi⟩⟩ .nil
  rintro p' sf₁ a' ok hr rfl
  obtain ⟨la',sf₂,he,hk,hr',cont⟩ := traverse (some LAMiddle) _ _ _ _ _ _ _ _ _ hi hr
  subst p' ok
  rcases la' with _ | (_ | _ | _)
  · intro q ss₁ b ok₂ hr₂ _
    obtain rfl := preserve _ _ _ _ _ _ _ _ hr₂
    obtain ⟨ss₂,hq,hk,hs₂,hi'⟩ := cont q ss₁ a' ok₂ hr₂
    subst q ok₂
    tstep_trace
    refine ⟨¡a,none,sf₂,a',true,hr',none,ss₂,a',true,hs₂,
      tnil,.cons .nil,steps_spec_step_end _ _ _ _ _ hs ?_⟩
    intro w hw
    exact TTraceEnd ⟨w,hw,loop n _ _ (o_le.refl _)
      ⟨none,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hi'⟩⟩ .nil
  · intro q ss₁ b ok₂ hr₂ _
    obtain rfl := preserve _ _ _ _ _ _ _ _ hr₂
    obtain ⟨ss₂,hq,hk,hs₂,hi'⟩ := cont q ss₁ a' ok₂ hr₂
    subst q ok₂
    obtain ⟨_,hss,_,_⟩ := hs₂
    subst ss₂
    tstep_trace
    refine ⟨¡a,some SPLeft,sf₂,a',true,hr',steps_spec_step_end _ _ _ _ _ hs ?_⟩
    intro w hw
    refine TTraceEnd ⟨w,hw,?_⟩ .nil
    exact linkAssocRecvLeft.{e,t,s} R inv m₁ m₂ m₃ ss₁ sf₁ s12_3 sf₂ x w z n loop a' hi'
  · tstep_trace
    refine ⟨¡a,some SPRight,sf₂,a',true,hr',steps_spec_step_end _ _ _ _ _ hs ?_⟩
    intro w hw
    refine TTraceEnd ⟨w,hw,?_⟩ .nil
    obtain ⟨ss₂,_,_,hs₂,hi'⟩ := cont (some SPRight) s1_23 a' true ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨_,hss,_,_⟩ := hs₂
    subst ss₂
    exact linkAssocRecvMiddle.{e,t,s} R inv m₁ m₂ m₃ s1_23 sf₁ s12_3 sf₂ x w z n loop a' hi'
  · tstep_trace
    obtain ⟨ss₂,_,_,hs₂,hi'⟩ := cont (some SPRight) s1_23 a' true ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨¡a,none,sf₂,a',true,hr',some SPRight,ss₂,a',true,hs₂,
      steps_spec_step_end _ _ _ _ _ hs ?_⟩
    intro w hw
    refine TTraceEnd ⟨w,hw,?_⟩ .nil
    exact linkAssocRecvRight.{e,t,s} R inv m₁ m₂ m₃ s1_23 sf₁ ss₂ sf₂ x w z n loop a' hi'

include preserve traverse in
private theorem linkAssocFromRight
    (loop : assocLoop.{e,t,s} R inv m₁ m₂ m₃ n) (hi : inv (some LARight) s1_23 s23 s12_3 s12) :
    (((MLFRun (some SPRight),s1_23),x),(((MLFRun (some SPRight),s23),y),z))
      ⪯{assocI,assocS,n,false}
      (((MLFRun (some SPRight),s12_3),(((MLFRun none,s12),x),y)),z) := by
  tstep_both
  apply steps_impl_step_end
  rintro (_ | ⟨_,a⟩) P hs
  · tstep_trace
    refine ⟨none,steps_spec_step_end _ _ _ _ _ hs ?_⟩
    intro w hw
    exact TTraceEnd ⟨w,hw,loop n _ _ (o_le.refl _)
      ⟨some LARight,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hi⟩⟩ .nil
  rintro p' sf₁ a' ok hr rfl
  obtain ⟨la',sf₂,he,hk,hr',cont⟩ := traverse (some LARight) _ _ _ _ _ _ _ _ _ hi hr
  subst p' ok
  rcases la' with _ | (_ | _ | _)
  · intro q ss₁ b ok₂ hr₂ _
    obtain rfl := preserve _ _ _ _ _ _ _ _ hr₂
    obtain ⟨ss₂,hq,hk,hs₂,hi'⟩ := cont q ss₁ a' ok₂ hr₂
    subst q ok₂
    obtain ⟨_,hss,_,_⟩ := hs₂
    subst ss₂
    tstep_trace
    refine ⟨¡a,none,sf₂,a',true,hr',tnil,.cons .nil,steps_spec_step_end _ _ _ _ _ hs ?_⟩
    intro w hw
    exact TTraceEnd ⟨w,hw,loop n _ _ (o_le.refl _)
      ⟨none,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hi'⟩⟩ .nil
  · intro q ss₁ b ok₂ hr₂ _
    obtain rfl := preserve _ _ _ _ _ _ _ _ hr₂
    obtain ⟨ss₂,hq,hk,hs₂,hi'⟩ := cont q ss₁ a' ok₂ hr₂
    subst q ok₂
    tstep_trace
    refine ⟨¡a,some SPLeft,sf₂,a',true,hr',steps_spec_step_end _ _ _ _ _ hs ?_⟩
    intro w hw
    refine TTraceEnd ⟨w,hw,?_⟩ .nil
    simp only [link_to_case, ↓reduceIte]
    tstep_s
    refine ⟨a',SPLeft,ss₂,a',true,hs₂,rfl,?_⟩
    exact linkAssocRecvLeft.{e,t,s} R inv m₁ m₂ m₃ ss₁ sf₁ sf₂ ss₂ x y w n loop a' hi'
  · tstep_trace
    refine ⟨¡a,some SPLeft,sf₂,a',true,hr',steps_spec_step_end _ _ _ _ _ hs ?_⟩
    intro w hw
    refine TTraceEnd ⟨w,hw,?_⟩ .nil
    obtain ⟨ss₂,_,_,hs₂,hi'⟩ := cont (some SPRight) s1_23 a' true ⟨rfl,rfl,rfl,rfl⟩
    simp only [link_to_case, ↓reduceIte]
    tstep_s
    refine ⟨a',SPRight,ss₂,a',true,hs₂,rfl,?_⟩
    exact linkAssocRecvMiddle.{e,t,s} R inv m₁ m₂ m₃ s1_23 sf₁ sf₂ ss₂ x y w n loop a' hi'
  · tstep_trace
    refine ⟨¡a,some SPRight,sf₂,a',true,hr',steps_spec_step_end _ _ _ _ _ hs ?_⟩
    intro w hw
    refine TTraceEnd ⟨w,hw,?_⟩ .nil
    obtain ⟨ss₂,_,_,hs₂,hi'⟩ := cont (some SPRight) s1_23 a' true ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨_,hss,_,_⟩ := hs₂
    subst ss₂
    exact linkAssocRecvRight.{e,t,s} R inv m₁ m₂ m₃ s1_23 sf₁ sf₂ s12 x y w n loop a' hi'

include traverse in
private theorem linkAssocFromEnv
    (loop : assocLoop.{e,t,s} R inv m₁ m₂ m₃ n) (hi : inv none s1_23 s23 s12_3 s12) :
    (((MLFRun none,s1_23),x),(((MLFRun none,s23),y),z))
      ⪯{assocI,assocS,n,false}
      (((MLFRun none,s12_3),(((MLFRun none,s12),x),y)),z) := by
  tstep_i
  intro a p' sf₁ a' ok hr
  obtain ⟨la',sf₂,he,hk,hr',cont⟩ := traverse none _ _ _ _ _ _ _ _ _ hi hr
  subst ok
  rcases la' with _ | (_ | _ | _)
  · cases he
  · obtain rfl : SPLeft = p' := Option.some.inj he
    tstep_s
    refine ⟨a,SPLeft,sf₂,a',true,hr',rfl,?_⟩
    obtain ⟨ss₂,_,_,hs₂,hi'⟩ := cont none s23 a' true ⟨rfl,rfl,rfl,rfl⟩
    simp only [link_to_case, ↓reduceIte]
    tstep_s
    refine ⟨a',SPLeft,ss₂,a',true,hs₂,rfl,?_⟩
    exact linkAssocRecvLeft.{e,t,s} R inv m₁ m₂ m₃ sf₁ s23 sf₂ ss₂ x y z n loop a' hi'
  · obtain rfl : SPRight = p' := Option.some.inj he
    tstep_s
    refine ⟨a,SPLeft,sf₂,a',true,hr',rfl,?_⟩
    simp only [link_to_case, ↓reduceIte]
    tstep_i
    intro b q ss₁ a₂ ok₂ hr₂ he
    obtain rfl : a₂ = a' := (Prod.mk.inj he).2
    obtain ⟨ss₂,hq,hk,hs₂,hi'⟩ := cont (some q) ss₁ b ok₂ hr₂
    obtain rfl : SPLeft = q := Option.some.inj hq
    subst ok₂
    tstep_s
    refine ⟨b,SPRight,ss₂,a₂,true,hs₂,rfl,?_⟩
    exact linkAssocRecvMiddle.{e,t,s} R inv m₁ m₂ m₃ sf₁ ss₁ sf₂ ss₂ x y z n loop a₂ hi'
  · obtain rfl : SPRight = p' := Option.some.inj he
    tstep_s
    refine ⟨a,SPRight,sf₂,a',true,hr',rfl,?_⟩
    simp only [link_to_case, ↓reduceIte]
    tstep_i
    intro b q ss₁ a₂ ok₂ hr₂ he
    obtain rfl : a₂ = a' := (Prod.mk.inj he).2
    obtain ⟨ss₂,hq,hk,hs₂,hi'⟩ := cont (some q) ss₁ b ok₂ hr₂
    obtain rfl : SPRight = q := Option.some.inj hq
    subst ok₂
    obtain ⟨_,hss,_,_⟩ := hs₂
    subst ss₂
    exact linkAssocRecvRight.{e,t,s} R inv m₁ m₂ m₃ sf₁ ss₁ sf₂ s12 x y z n loop a₂ hi'

@[rocq_alias dimsum.core.link.link_assoc1]
theorem link_assoc1 [VisNoAng m₁.m_trans] [VisNoAng m₂.m_trans] [VisNoAng m₃.m_trans] :
    (∀ l p s a p' s' a' ok, R l p s a p' s' a' ok → a = a') →
    inv none s1_23 s23 s12_3 s12 →
    (∀ la p₁' s1_23 s23 s12_3 s12 sf₁' a₁ a₁' ok₁,
      let f₁ := la_side_to_fst_1_23 la
      let f₂ := la_side_to_fst_12_3 la
      let d₁ := la_side_to_snd_1_23 la
      let d₂ := la_side_to_snd_12_3 la
      inv la s1_23 s23 s12_3 s12 →
      R f₁ (la_side_to_sp_side f₁ la) (la_sel_state f₁ s1_23 s23 s12_3 s12)
        a₁ p₁' sf₁' a₁' ok₁ →
      ∃ la' sf₂', la_side_to_sp_side f₁ la' = p₁' ∧ ok₁ = true ∧
        R f₂ (la_side_to_sp_side f₂ la) (la_sel_state f₂ s1_23 s23 s12_3 s12)
          a₁ (la_side_to_sp_side f₂ la') sf₂' a₁' ok₁ ∧
        ∀ p₂' ss₁' a₂' ok₂,
          la_wrap_R (R d₁) (la_side_to_sp_side d₁ la') (la_side_to_sp_side d₁ la)
            (la_sel_state d₁ s1_23 s23 s12_3 s12) a₂' p₂' ss₁' a₁' ok₂ →
          ∃ ss₂', la_side_to_sp_side d₁ la' = p₂' ∧ ok₂ = true ∧
            la_wrap_R (R d₂) (la_side_to_sp_side d₂ la') (la_side_to_sp_side d₂ la)
              (la_sel_state d₂ s1_23 s23 s12_3 s12) a₂' (la_side_to_sp_side d₂ la') ss₂' a₁' ok₂ ∧
            inv la'
              (la_sel_state_rev la LA_1_23 sf₁' sf₂' ss₁' ss₂')
              (la_sel_state_rev la LA_23 sf₁' sf₂' ss₁' ss₂')
              (la_sel_state_rev la LA_12_3 sf₁' sf₂' ss₁' ss₂')
              (la_sel_state_rev la LA_12 sf₁' sf₂' ss₁' ss₂')) →
    trefines (link_mod (R LA_1_23) m₁ (link_mod (R LA_23) m₂ m₃ s23) s1_23)
      (link_mod (R LA_12_3) (link_mod (R LA_12) m₁ m₂ s12) m₃ s12_3) := by
  intro he hinit hr
  apply tsim_implies_trefines
  intro n
  refine tsim_remember (fun _ => linkAssocInv.{e,t,s} R inv m₁ m₂ m₃) _ _ _ _
    ⟨none,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hinit⟩ (fun _ _ _ _ _ => id) ?_
  rintro j _ loop ⟨⟨⟨a,s₁⟩,x⟩,⟨⟨b,s₂⟩,y⟩,z⟩ ⟨⟨⟨c,t₁⟩,⟨⟨d,t₂⟩,x'⟩,y'⟩,z'⟩
    ⟨la,ha,hb,hc,hd,hx,hy,hz,hi⟩
  dsimp only at ha hb hc hd hx hy hz hi
  subst a b c d x' y' z'
  rcases la with _ | (_ | _ | _)
  · exact linkAssocFromEnv.{e,t,s} R inv m₁ m₂ m₃ s₁ s₂ t₁ t₂ x y z j hr loop hi
  · exact linkAssocFromLeft.{e,t,s} R inv m₁ m₂ m₃ s₁ s₂ t₁ t₂ x y z j he hr loop hi
  · exact linkAssocFromMiddle.{e,t,s} R inv m₁ m₂ m₃ s₁ s₂ t₁ t₂ x y z j he hr loop hi
  · exact linkAssocFromRight.{e,t,s} R inv m₁ m₂ m₃ s₁ s₂ t₁ t₂ x y z j he hr loop hi

end Assoc

/-! ## I/O discipline (743–771) -/

private theorem link_io_step (R : LinkRel EV S) (m₁ : ModTrans.{s,e} (io_event EV))
    (m₂ : ModTrans.{v,e} (io_event EV))
    (σ : (link_trans R m₁ m₂).m_state) (k : Option (io_event EV)) (P)
    (hs : (link_trans R m₁ m₂).m_step σ k P) :
    (σ.1.1.1 = MLFRun none →
      ∃ a, k = ¿a ∧ ∀ y, P y → y.1.1.1 ≠ MLFRun none) ∧
    (σ.1.1.1 ≠ MLFRun none →
      (k = none ∧ ∀ y, P y → y.1.1.1 ≠ MLFRun none) ∨
      (∃ a, k = ¡a ∧ ∀ y, P y → y.1.1.1 = MLFRun none)) := by
  rcases σ with ⟨⟨⟨c,s⟩,x⟩,y⟩
  dsimp only
  cases hs with
  | @StateTransformStep z _ Q hs he =>
    change (product_trans (seq_product_trans m₁ m₂)
      (map_mod_trans (link_filter.{max s v,e,t} R))).m_state → Prop at Q
    cases hs with
    | FilterStep hs hr =>
      cases hs with
      | @ProductStepL k' z w W hs =>
        cases k' with
        | some _ => cases hr
        | none =>
          have hside := (Prod.mk.inj he).1
          have hne : c ≠ MLFRun none := by
            rintro rfl
            subst z
            cases hs
          refine ⟨fun h => False.elim (hne h),fun _ => .inl ⟨hr,?_⟩⟩
          rintro u ⟨v,hv,_,hw⟩ hu
          have hc := (Prod.mk.inj (Prod.mk.inj
            (((Prod.mk.inj he).2.symm.trans hw).trans (Prod.mk.inj hv).2)).1).1
          exact hne (hc.trans hu)
      | ProductStepR h =>
        cases h with
        | MapS _ => cases hr
        | MapUbS =>
          have hne : c ≠ MLFRun none := by
            rintro rfl
            cases (Prod.mk.inj (Prod.mk.inj he).2).2
          exact ⟨fun h => False.elim (hne h),
            fun _ => .inl ⟨hr,fun _ ⟨_,_,_,h⟩ => False.elim h⟩⟩
      | @ProductStepBoth a _ _ _ _ _ _ hf =>
        cases hf with
        | @MapS _ a' out r' ok hf =>
          change some (a',out) = some (a,k) at hr
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr)
          have hc := (Prod.mk.inj (Prod.mk.inj he).2).1
          have hnext : ∀ u v, v = link_state_trans R m₁ m₂ u → v.2 = (r',ok) →
              u.1.1.1 = r'.1 := by
            rintro u _ rfl hv
            exact congrArg Prod.fst (Prod.mk.inj hv).1
          cases hf with
          | @MLFNoneS _ _ p' _ a' ok _ =>
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj hc
            refine ⟨fun _ => ⟨a',rfl,?_⟩,fun hn => False.elim (hn rfl)⟩
            rintro u ⟨v,hv,_,hw⟩ hu
            have h := (hnext u v hv hw).symm.trans hu
            cases ok <;> cases h
          | MLFLeftRecvS | MLFRightRecvS =>
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj hc
            refine ⟨(by intro h; cases h),fun _ => .inl ⟨rfl,?_⟩⟩
            rintro u ⟨v,hv,_,hw⟩ hu
            cases (hnext u v hv hw).symm.trans hu
          | @MLFLeftS _ _ p' _ a' ok _ | @MLFRightS _ _ p' _ a' ok _ =>
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj hc
            refine ⟨(by intro h; cases h),fun _ => ?_⟩
            cases p' with
            | some p =>
              refine .inl ⟨rfl,?_⟩
              rintro u ⟨v,hv,_,hw⟩ hu
              have h := (hnext u v hv hw).symm.trans hu
              cases ok <;> cases h
            | none =>
              cases ok with
              | true =>
                refine .inr ⟨a',rfl,?_⟩
                rintro u ⟨v,hv,_,hw⟩
                exact hnext u v hv hw
              | false =>
                refine .inl ⟨rfl,?_⟩
                rintro u ⟨v,hv,_,hw⟩ hu
                cases (hnext u v hv hw).symm.trans hu

@[rocq_alias dimsum.core.link.link_mod_respectfulIO]
instance link_mod_respectfulIO (R : LinkRel EV S) (m₁ : Module.{s,e} (io_event EV))
    (m₂ : Module.{v,e} (io_event EV)) (s : S) :
    RespectfulIO.{max s t v,e} (link_mod R m₁ m₂ s) where
  respectfulIO := by
    apply tsim_implies_trefines
    intro n
    refine io_proof_recv.{max s t v,e} (link_trans R m₁.m_trans m₂.m_trans) _
      (fun σ => σ.1.1.1 = MLFRun none) n rfl ?_ ?_
    · exact fun x k P hx hs => (link_io_step R _ _ x k P hs).1 hx
    · exact fun x k P hx hs => (link_io_step R _ _ x k P hs).2 hx

-- A concrete module reduces its projections before instance search.
-- Register the same proof for that form of the initial state.
instance (priority := 990) link_init_respectfulIO (R : LinkRel EV S)
    (m₁ : ModTrans.{s,e} (io_event EV)) (m₂ : ModTrans.{v,e} (io_event EV))
    (s : S) (x : m₁.m_state) (y : m₂.m_state) :
    RespectfulIO.{max s t v,e} ⟨link_trans R m₁ m₂,(((MLFRun none,s),x),y)⟩ :=
  link_mod_respectfulIO R ⟨m₁,x⟩ ⟨m₂,y⟩ s

end DimSum
