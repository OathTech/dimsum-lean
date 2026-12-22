/-
DimSum, dimsum/iris/combinators.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Product
public import DimSum.SeqProduct
public import DimSum.StateTransform
public import DimSum.Prepost
public import DimSum.Link
public import DimSum.Iris.Sat
public import DimSum.Iris.Sim

/-! Hotpot rules for map, sequential product, state transformation, wrappers and linking. -/

@[expose] public section

noncomputable section
namespace DimSum

open Iris Iris.BI Iris.OFE Iris.ProofMode IrisAdapter
local stepindex Nat
universe q u b s t v e e₁ e₂

/-! ## Event mapping (48–110) -/

section mapping
variable {GF : BundledGFunctors.{u+1,u+1,u+1}} {EV₁ : Type e₁} {EV₂ : Type e₂}
  [DimsumGS GF]
local bi (IProp GF)
variable {S : Type s}

@[rocq_alias dimsum.core.iris.combinators.sim_mapP]
def sim_mapP {b : Bool} {m : ModTrans EV₁} {ts : TgtSrc}
    (f : map_mod_fn EV₁ EV₂ S) (_σ : m.m_state) (σf : S) (π : DSHandler GF b ts (map_trans m f)) :
    Option EV₁ → m.m_state → IProp GF :=
  fun κ x => iprop(∀/∃{ts} k y ok,
    ⌜match κ with
      | some e => f σf e k y ok
      | none => k = none ∧ y = σf ∧ ok = true⌝ -∗/∗{ts} π k (x,(y,ok)))

@[rocq_alias dimsum.core.iris.combinators.sim_tgt_map]
theorem sim_tgt_map (b : Bool) (m : ModTrans EV₁) (f : map_mod_fn EV₁ EV₂ S) (σ : m.m_state)
    (σf : S) (π : DSHandler GF b Tgt (map_trans m f)) :
    ⊢ σ ≈≈> ⇑{Tgt,m} sim_mapP f σ σf π -∗ (σ,(σf,true)) ≈≈> π := by
  iintro h
  iapply sim_gen_include (map_trans m f) (fun x => (x,(σf,true))) $$ h
  iintro !> %x %p h hc
  simp only [ds_handler_lift,sim_mapP,sim_gen_raw_pre,ts_step,ts_all_ex,ts_ex_all,ts_wand_star,
    ts_star_wand,ts_ord_later]
  imod h with (h|hs)
  · iapply sim_gen_stop
    iapply hc $$ %none %x h %none %σf %true
    ipureintro
    exact ⟨rfl,rfl,rfl⟩
  iapply sim_gen_step
  simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  iintro %k %Q %hs'
  change (product_trans m (map_mod_trans f)).m_state → Prop at Q
  cases hs' with
  | FilterStep step hr =>
    cases step with
    | @ProductStepL e _ _ R step =>
      cases e with
      | some a => cases hr
      | none =>
        change k = none at hr
        subst k
        imod hs $$ %none %R %step with ⟨%y,%hy,hl⟩
        imodintro
        iexists (y,(σf,true))
        isplit
        · ipureintro
          exact ⟨hy,rfl⟩
        imod hl with hl
        imod hl with hl
        imodintro
        iright
        isplit
        · ipureintro
          rfl
        iapply hl $$ hc
    | ProductStepR step =>
      cases step with
      | MapS _ => cases hr
    | @ProductStepBoth a _ _ _ R _ step hf =>
      cases hf with
      | @MapS _ a' out σf' ok hf =>
        change some (a',out) = some (a,k) at hr
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr)
        imod hs $$ %(some a') %R %step with ⟨%y,%hy,hl⟩
        imodintro
        iexists (y,(σf',ok))
        isplit
        · ipureintro
          exact ⟨hy,rfl⟩
        imod hl with hl
        imod hl with hl
        imodintro
        ileft
        iapply hc $$ %(some a') %y hl %out %σf' %ok %hf

@[rocq_alias dimsum.core.iris.combinators.sim_src_map]
theorem sim_src_map (b : Bool) (m : ModTrans EV₁) (f : map_mod_fn EV₁ EV₂ S) (σ : m.m_state)
    (σf : S) (π : DSHandler GF b Src (map_trans m f)) [VisNoAng m] :
    ⊢ σ ≈≈> ⇑{Src,m} sim_mapP f σ σf π -∗ (σ,(σf,true)) ≈≈> π := by
  iintro h
  iapply sim_gen_include (map_trans m f) (fun x => (x,(σf,true))) $$ h
  iintro !> %x %p h hc
  simp only [ds_handler_lift,sim_mapP,sim_gen_raw_pre,ts_step,ts_all_ex,ts_ex_all,ts_wand_star,
    ts_star_wand,ts_ord_later]
  imod h with (h|⟨%κ,%R,%step,hs⟩)
  · iapply sim_gen_stop
    icases hc $$ %none %x h with ⟨%k,%y,%ok,%he,h⟩
    obtain ⟨rfl,rfl,rfl⟩ := he
    iexact h
  cases κ with
  | some a =>
    obtain ⟨z,hz⟩ := vis_no_all (m := m) x a R step
    imod hs $$ %z %((hz z).mpr rfl) with hs
    imod hs with hs
    icases hc $$ %(some a) %z hs with ⟨%k,%y,%ok,%hf,h⟩
    iapply sim_gen_step_end
    simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
    iexists k, (fun w => R w.1 ∧ w.2 = (y,ok))
    isplit
    · ipureintro
      change f σf a k y ok at hf
      exact FilterStep (ProductStepBoth (m₂ := map_mod_trans f) step (MapS hf)) rfl
    iintro !> %⟨w,u⟩ %hw
    obtain ⟨hw,rfl⟩ := hw
    obtain rfl := (hz w).mp hw
    imodintro
    iexact h
  | none =>
    iapply sim_gen_step
    simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
    iexists none, (fun w => R w.1 ∧ (σf,true) = w.2)
    isplit
    · ipureintro
      exact FilterStep (ProductStepL step) rfl
    iintro !> %⟨w,u⟩ %hw
    obtain ⟨hw,rfl⟩ := hw
    imod hs $$ %w %hw with hs
    imod hs with hs
    imodintro
    iright
    isplit
    · ipureintro
      trivial
    iapply hs $$ hc

@[rocq_alias dimsum.core.iris.combinators.sim_gen_map]
theorem sim_gen_map {ts : TgtSrc} (b : Bool) (m : ModTrans EV₁) (f : map_mod_fn EV₁ EV₂ S) (σ : m.m_state)
    (σf : S) (π : DSHandler GF b ts (map_trans m f)) [VisNoAng m] :
    ⊢ σ ≈≈> ⇑{ts,m} sim_mapP f σ σf π -∗ (σ,(σf,true)) ≈≈> π := by
  cases ts
  · exact sim_tgt_map b m f σ σf π
  · exact sim_src_map b m f σ σf π

@[rocq_alias dimsum.core.iris.combinators.sim_src_map_ub]
theorem sim_src_map_ub (b : Bool) (m : ModTrans EV₁) (f : map_mod_fn EV₁ EV₂ S) (σ : m.m_state)
    (σf : S) (π : DSHandler GF b Src (map_trans m f)) [VisNoAng m] :
    ⊢ (σ,(σf,false)) ≈≈> π := by
  iapply sim_gen_step
  simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  iexists none, (fun w => σ = w.1 ∧ False)
  isplit
  · ipureintro
    exact FilterStep (ProductStepR (m₁ := m) (m₂ := map_mod_trans f) (e := none) MapUbS) rfl
  iintro !> %w %h
  exact False.elim h.2

end mapping

/-! ## Sequential products (115–244) -/

section sequential
variable {GF : BundledGFunctors.{u+1,u+1,u+1}} {EV₁ : Type e₁} {EV₂ : Type e₂}
  [DimsumGS GF]
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.combinators.sim_seq_product_left]
def sim_seq_product_left {b : Bool} {m₁ : ModTrans EV₁} {m₂ : ModTrans EV₂} {ts : TgtSrc}
    (σ₂ : m₂.m_state) (π : DSHandler GF b ts (seq_product_trans m₁ m₂)) :
    Option EV₁ → m₁.m_state → IProp GF :=
  fun κ z => iprop(∀/∃{ts} p, ⌜match κ with | none => p = some SPLeft | some _ => True⌝ -∗/∗{ts}
    π (κ.map fun e => SPELeft e p) ((p,z),σ₂))

@[rocq_alias dimsum.core.iris.combinators.sim_seq_product_right]
def sim_seq_product_right {b : Bool} {m₁ : ModTrans EV₁} {m₂ : ModTrans EV₂} {ts : TgtSrc}
    (σ₁ : m₁.m_state) (π : DSHandler GF b ts (seq_product_trans m₁ m₂)) :
    Option EV₂ → m₂.m_state → IProp GF :=
  fun κ z => iprop(∀/∃{ts} p, ⌜match κ with | none => p = some SPRight | some _ => True⌝ -∗/∗{ts}
    π (κ.map fun e => SPERight e p) ((p,σ₁),z))

@[rocq_alias dimsum.core.iris.combinators.sim_tgt_seq_product_left]
theorem sim_tgt_seq_product_left {b : Bool}
    (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state)
    (π : DSHandler GF b Tgt (seq_product_trans m₁ m₂)) :
    ⊢ σ₁ ≈≈> ⇑{Tgt,m₁} sim_seq_product_left σ₂ π -∗ ((some SPLeft,σ₁),σ₂) ≈≈> π := by
  iintro h
  iapply sim_gen_include (seq_product_trans m₁ m₂) (fun x => ((some SPLeft,x),σ₂)) $$ h
  iintro !> %x %p h hc
  simp only [ds_handler_lift,sim_seq_product_left,sim_gen_raw_pre,ts_step,ts_all_ex,
    ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  imod h with (h|hs)
  · ihave h := hc $$ %none %x h %(some SPLeft) %rfl
    iapply sim_gen_stop
    simp only [Option.map_none]
    iexact h
  iapply sim_gen_step
  simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  iintro %κ %Q %ht
  cases ht with
  | @SPLeftS k _ _ r R step hr =>
    imod hs $$ %k %R %step with ⟨%y,%hy,hl⟩
    imodintro
    iexists ((r,y),σ₂)
    isplit
    · ipureintro
      exact ⟨rfl,hy,rfl⟩
    imod hl with hl
    imod hl with hl
    imodintro
    cases k with
    | some e =>
      ileft
      iapply hc $$ %(some e) %y hl %r %hr
    | none =>
      obtain rfl := hr
      iright
      isplit
      · ipureintro
        rfl
      iapply hl $$ hc

@[rocq_alias dimsum.core.iris.combinators.sim_tgt_seq_product_right]
theorem sim_tgt_seq_product_right {b : Bool}
    (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state)
    (π : DSHandler GF b Tgt (seq_product_trans m₁ m₂)) :
    ⊢ σ₂ ≈≈> ⇑{Tgt,m₂} sim_seq_product_right σ₁ π -∗ ((some SPRight,σ₁),σ₂) ≈≈> π := by
  iintro h
  iapply sim_gen_include (seq_product_trans m₁ m₂) (fun x => ((some SPRight,σ₁),x)) $$ h
  iintro !> %x %p h hc
  simp only [ds_handler_lift,sim_seq_product_right,sim_gen_raw_pre,ts_step,ts_all_ex,
    ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  imod h with (h|hs)
  · ihave h := hc $$ %none %x h %(some SPRight) %rfl
    iapply sim_gen_stop
    simp only [Option.map_none]
    iexact h
  iapply sim_gen_step
  simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  iintro %κ %Q %ht
  cases ht with
  | @SPRightS k _ _ r R step hr =>
    imod hs $$ %k %R %step with ⟨%y,%hy,hl⟩
    imodintro
    iexists ((r,σ₁),y)
    isplit
    · ipureintro
      exact ⟨rfl,rfl,hy⟩
    imod hl with hl
    imod hl with hl
    imodintro
    cases k with
    | some e =>
      ileft
      iapply hc $$ %(some e) %y hl %r %hr
    | none =>
      obtain rfl := hr
      iright
      isplit
      · ipureintro
        rfl
      iapply hl $$ hc

@[rocq_alias dimsum.core.iris.combinators.sim_src_seq_product_left]
theorem sim_src_seq_product_left {b : Bool}
    (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state)
    (π : DSHandler GF b Src (seq_product_trans m₁ m₂)) [VisNoAng m₁] :
    ⊢ σ₁ ≈≈> ⇑{Src,m₁} sim_seq_product_left σ₂ π -∗ ((some SPLeft,σ₁),σ₂) ≈≈> π := by
  iintro h
  iapply sim_gen_include (seq_product_trans m₁ m₂) (fun x => ((some SPLeft,x),σ₂)) $$ h
  iintro !> %x %p h hc
  simp only [ds_handler_lift,sim_seq_product_left,sim_gen_raw_pre,ts_step,ts_all_ex,
    ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  imod h with (h|⟨%κ,%R,%step,hs⟩)
  · icases hc $$ %none %x h with ⟨%r,%hr,h⟩
    obtain rfl := hr
    iapply sim_gen_stop
    simp only [Option.map_none]
    iexact h
  cases κ with
  | some e =>
    obtain ⟨z,hz⟩ := vis_no_all (m := m₁) x e R step
    imod hs $$ %z %((hz z).mpr rfl) with hs
    imod hs with hs
    icases hc $$ %(some e) %z hs with ⟨%r,%_,h⟩
    iapply sim_gen_step
    simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
    iexists (some (SPELeft e r)), (fun w => r = w.1.1 ∧ R w.1.2 ∧ σ₂ = w.2)
    isplit
    · ipureintro
      exact SPLeftS (p := r) step trivial
    iintro !> %⟨⟨r',w⟩,w₂⟩ %hw
    obtain ⟨rfl,hw,rfl⟩ := hw
    obtain rfl := (hz w).mp hw
    imodintro
    ileft
    simp only [Option.map_some]
    iexact h
  | none =>
    iapply sim_gen_step
    simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
    iexists none, (fun w => some SPLeft = w.1.1 ∧ R w.1.2 ∧ σ₂ = w.2)
    isplit
    · ipureintro
      exact SPLeftS (p := some SPLeft) step rfl
    iintro !> %⟨⟨r',w⟩,w₂⟩ %hw
    obtain ⟨rfl,hw,rfl⟩ := hw
    imod hs $$ %w %hw with hs
    imod hs with hs
    imodintro
    iright
    isplit
    · ipureintro
      trivial
    iapply hs $$ hc

@[rocq_alias dimsum.core.iris.combinators.sim_src_seq_product_right]
theorem sim_src_seq_product_right {b : Bool}
    (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state)
    (π : DSHandler GF b Src (seq_product_trans m₁ m₂)) [VisNoAng m₂] :
    ⊢ σ₂ ≈≈> ⇑{Src,m₂} sim_seq_product_right σ₁ π -∗ ((some SPRight,σ₁),σ₂) ≈≈> π := by
  iintro h
  iapply sim_gen_include (seq_product_trans m₁ m₂) (fun x => ((some SPRight,σ₁),x)) $$ h
  iintro !> %x %p h hc
  simp only [ds_handler_lift,sim_seq_product_right,sim_gen_raw_pre,ts_step,ts_all_ex,
    ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  imod h with (h|⟨%κ,%R,%step,hs⟩)
  · icases hc $$ %none %x h with ⟨%r,%hr,h⟩
    obtain rfl := hr
    iapply sim_gen_stop
    simp only [Option.map_none]
    iexact h
  cases κ with
  | some e =>
    obtain ⟨z,hz⟩ := vis_no_all (m := m₂) x e R step
    imod hs $$ %z %((hz z).mpr rfl) with hs
    imod hs with hs
    icases hc $$ %(some e) %z hs with ⟨%r,%_,h⟩
    iapply sim_gen_step
    simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
    iexists (some (SPERight e r)), (fun w => r = w.1.1 ∧ σ₁ = w.1.2 ∧ R w.2)
    isplit
    · ipureintro
      exact SPRightS (p := r) step trivial
    iintro !> %⟨⟨r',w₁⟩,w⟩ %hw
    obtain ⟨rfl,rfl,hw⟩ := hw
    obtain rfl := (hz w).mp hw
    imodintro
    ileft
    simp only [Option.map_some]
    iexact h
  | none =>
    iapply sim_gen_step
    simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
    iexists none, (fun w => some SPRight = w.1.1 ∧ σ₁ = w.1.2 ∧ R w.2)
    isplit
    · ipureintro
      exact SPRightS (p := some SPRight) step rfl
    iintro !> %⟨⟨r',w₁⟩,w⟩ %hw
    obtain ⟨rfl,rfl,hw⟩ := hw
    imod hs $$ %w %hw with hs
    imod hs with hs
    imodintro
    iright
    isplit
    · ipureintro
      trivial
    iapply hs $$ hc

@[rocq_alias dimsum.core.iris.combinators.sim_gen_seq_product_left]
theorem sim_gen_seq_product_left {b : Bool} {ts : TgtSrc}
    (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state)
    (π : DSHandler GF b ts (seq_product_trans m₁ m₂)) [VisNoAng m₁] :
    ⊢ σ₁ ≈≈> ⇑{ts,m₁} sim_seq_product_left σ₂ π -∗ ((some SPLeft,σ₁),σ₂) ≈≈> π := by
  cases ts
  · exact sim_tgt_seq_product_left m₁ m₂ σ₁ σ₂ π
  · exact sim_src_seq_product_left m₁ m₂ σ₁ σ₂ π

@[rocq_alias dimsum.core.iris.combinators.sim_gen_seq_product_right]
theorem sim_gen_seq_product_right {b : Bool} {ts : TgtSrc}
    (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state)
    (π : DSHandler GF b ts (seq_product_trans m₁ m₂)) [VisNoAng m₂] :
    ⊢ σ₂ ≈≈> ⇑{ts,m₂} sim_seq_product_right σ₁ π -∗ ((some SPRight,σ₁),σ₂) ≈≈> π := by
  cases ts
  · exact sim_tgt_seq_product_right m₁ m₂ σ₁ σ₂ π
  · exact sim_src_seq_product_right m₁ m₂ σ₁ σ₂ π

@[rocq_alias dimsum.core.iris.combinators.sim_gen_seq_product_None]
theorem sim_gen_seq_product_None {b : Bool} {ts : TgtSrc}
    (m₁ : ModTrans EV₁) (m₂ : ModTrans EV₂) (σ₁ : m₁.m_state) (σ₂ : m₂.m_state)
    (π : DSHandler GF b ts (seq_product_trans m₁ m₂)) [VisNoAng m₁] :
    ⊢ (∀/∃{ts} p, ▷ₒ? ts (π (some (SPENone p)) ((p,σ₁),σ₂))) -∗
      ((none,σ₁),σ₂) ≈≈> π := by
  iintro h
  iapply sim_gen_step_end
  cases ts <;> simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  · iintro %κ %P %hs
    cases hs with
    | @SPNoneS _ _ p =>
      ihave h := h $$ %p
      imodintro
      iexists ((p,σ₁),σ₂)
      isplit
      · ipureintro
        rfl
      imod h with h
      imodintro
      iexact h
  · icases h with ⟨%p,h⟩
    iexists (some (SPENone p)), (fun w => w = ((p,σ₁),σ₂))
    isplit
    · ipureintro
      exact SPNoneS
    iintro !> %w %hw
    subst w
    imodintro
    iexact h

end sequential

/-! ## State transformations (246–319) -/

section transform
variable {GF : BundledGFunctors.{u+1,u+1,u+1}} {EV : Type e} {S : Type s} [DimsumGS GF]
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.combinators.sim_tgt_state_transform]
theorem sim_tgt_state_transform {b : Bool} (m : ModTrans EV) (σ' : m.m_state)
    (R : S → m.m_state → Prop) (σ : S) (π : DSHandler GF b Tgt (state_transform_trans m R))
    [wf : StateTransformWf m R] (hr : R σ σ') :
    ⊢ σ' ≈≈> ⇑{Tgt,m} (fun κ x => iprop(∀ y, ⌜R y x⌝ ==∗ π κ y)) -∗ σ ≈≈> π := by
  letI : OFE m.m_state := OFE.ofDiscrete _
  let F (p : Option EV → m.m_state → IProp GF) (x : m.m_state) :=
    iprop(∀ y, ⌜R y x⌝ -∗ (∀ k z, p k z -∗ ∀ w, ⌜R w z⌝ ==∗ π k w) -∗ y ≈≈> π)
  have hn : NonExpansive₂ F := by
    constructor
    intro n p q hp x y he
    obtain rfl := show x = y from he
    exact BI.forall_ne fun _ => BI.wand_ne.ne .rfl (BI.wand_ne.ne
      (BI.forall_ne fun k => BI.forall_ne fun z => BI.wand_ne.ne (hp k z) .rfl) .rfl)
  iintro h
  ihave hgen : (∀ p : DSHandler GF false Tgt m, σ' ≈≈> p -∗ F p.ds_handle σ') $$ []
  · iintro %p h
    iapply sim_gen_ind_weak false Tgt m F hn $$ [] %p %σ' h
    iintro !> %b %ψ %x h
    unfold F
    iintro %y %hy hc
    simp only [sim_gen_pre,ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
    imod h with (h|hs)
    · imod hc $$ %none %x h %y %hy with h
      iapply sim_gen_stop $$ h
    iapply sim_gen_step
    simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
    iintro %κ %Q %step
    cases step with
    | @StateTransformStep x' _ P step hr' =>
      obtain rfl := wf.stwf_fun _ _ _ hy hr'
      imod hs $$ %κ %P %step with ⟨%z,%hz,hl⟩
      imodintro
      obtain ⟨w,hw⟩ := wf.stwf_exist y _ z _ P step hz hy
      iexists w
      isplit
      · ipureintro
        exact ⟨z,hw,hz⟩
      imod hl with hl
      imod hl with hl
      cases κ with
      | some k =>
        imod hc $$ %(some k) %z hl %w %hw with h
        imodintro
        ileft
        iexact h
      | none =>
        imodintro
        iright
        isplit
        · ipureintro
          rfl
        iapply hl $$ %w %hw hc
  unfold F
  iapply hgen $$ %_ h %σ %hr
  iintro %k %z h
  simp only [ds_handler_lift]
  iexact h

@[rocq_alias dimsum.core.iris.combinators.sim_src_state_transform]
theorem sim_src_state_transform {b : Bool} (m : ModTrans EV) (σ' : m.m_state)
    (R : S → m.m_state → Prop) (σ : S) (π : DSHandler GF b Src (state_transform_trans m R))
    (hr : R σ σ') :
    ⊢ σ' ≈≈> ⇑{Src,m} (fun κ x => iprop(∀ y, ⌜R y x⌝ ==∗ π κ y)) -∗ σ ≈≈> π := by
  letI : OFE m.m_state := OFE.ofDiscrete _
  let F (p : Option EV → m.m_state → IProp GF) (x : m.m_state) :=
    iprop(∀ y, ⌜R y x⌝ -∗ (∀ k z, p k z -∗ ∀ w, ⌜R w z⌝ ==∗ π k w) -∗ y ≈≈> π)
  have hn : NonExpansive₂ F := by
    constructor
    intro n p q hp x y he
    obtain rfl := show x = y from he
    exact BI.forall_ne fun _ => BI.wand_ne.ne .rfl (BI.wand_ne.ne
      (BI.forall_ne fun k => BI.forall_ne fun z => BI.wand_ne.ne (hp k z) .rfl) .rfl)
  iintro h
  ihave hgen : (∀ p : DSHandler GF false Src m, σ' ≈≈> p -∗ F p.ds_handle σ') $$ []
  · iintro %p h
    iapply sim_gen_ind_weak false Src m F hn $$ [] %p %σ' h
    iintro !> %b %ψ %x h
    unfold F
    iintro %y %hy hc
    simp only [sim_gen_pre,ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
    imod h with (h|⟨%κ,%P,%step,hs⟩)
    · imod hc $$ %none %x h %y %hy with h
      iapply sim_gen_stop $$ h
    iapply sim_gen_step
    simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
    iexists κ, (fun w => ∃ z, R w z ∧ P z)
    isplit
    · ipureintro
      exact StateTransformStep step hy
    iintro !> %w %hw
    obtain ⟨z,hw,hz⟩ := hw
    imod hs $$ %z %hz with hl
    imod hl with hl
    cases κ with
    | some k =>
      imod hc $$ %(some k) %z hl %w %hw with h
      imodintro
      ileft
      iexact h
    | none =>
      imodintro
      iright
      isplit
      · ipureintro
        rfl
      iapply hl $$ %w %hw hc
  unfold F
  iapply hgen $$ %_ h %σ %hr
  iintro %k %z h
  simp only [ds_handler_lift]
  iexact h

@[rocq_alias dimsum.core.iris.combinators.sim_gen_state_transform]
theorem sim_gen_state_transform {ts : TgtSrc} {b : Bool} (m : ModTrans EV) (σ' : m.m_state)
    (R : S → m.m_state → Prop) (σ : S) (π : DSHandler GF b ts (state_transform_trans m R))
    [wf : StateTransformWf m R] (hr : R σ σ') :
    ⊢ σ' ≈≈> ⇑{ts,m} (fun κ x => iprop(∀ y, ⌜R y x⌝ ==∗ π κ y)) -∗ σ ≈≈> π := by
  cases ts
  · exact sim_tgt_state_transform m σ' R σ π hr
  · exact sim_src_state_transform m σ' R σ π hr

end transform

/-! ## Sequential maps (321–423) -/

section seqMap
variable {GF : BundledGFunctors.{u+1,u+1,u+1}} {EV₁ : Type e₁} {EV₂ : Type e₂}
  [DimsumGS GF]
local bi (IProp GF)
variable {b : Bool} {ts : TgtSrc} {m : ModTrans.{s,e₁} EV₁}
  {f : ModTrans.{t,max e₁ e₂} (SMEvent EV₁ EV₂)}

@[rocq_alias dimsum.core.iris.combinators.seq_map_prog_runP]
def seq_map_prog_runP (π : DSHandler GF b ts (seq_map_trans m f)) (σf : f.m_state) :
    DSHandler GF false ts m :=
  ⇑{ts,m} (fun κ σ => match κ with
    | some e => π none ((SMFilterRecv e,σ),σf)
    | none => π none ((SMProg,σ),σf))

@[rocq_alias dimsum.core.iris.combinators.seq_map_prog_recvP]
def seq_map_prog_recvP (π : DSHandler GF b ts (seq_map_trans m f)) (e : EV₁) (σf : f.m_state) :
    DSHandler GF false ts m :=
  ⇑{ts,m} (fun κ σ => match κ with
    | some e' => iprop(⌜e = e'⌝ -∗/∗{ts} π none ((SMProg,σ),σf))
    | none => π none ((SMProgRecv e,σ),σf))

private theorem seq_map_resume (π : DSHandler GF b ts (seq_map_trans m f)) (k : Option EV₂)
    (z : (seq_map_trans m f).m_state) :
    ⊢ π k z -∗ ∀ z', ⌜seq_map_state_trans m f z = seq_map_state_trans m f z'⌝ ==∗ π k z' := by
  iintro h %z' %hz
  have he := (seq_map_state_trans_inj m f).inj z z' hz
  subst z'
  imodintro
  iexact h

variable {π : DSHandler GF b ts (seq_map_trans m f)} [VisNoAng m] [VisNoAng f]

@[rocq_alias dimsum.core.iris.combinators.sim_gen_seq_map_filter]
theorem sim_gen_seq_map_filter (σ : m.m_state) (σf : f.m_state) :
    ⊢ σf ≈≈> ⇑{ts,f} (fun κ x => match κ with
        | none => π none ((SMFilter,σ),x)
        | some (SMEEmit e) => π (some e) ((SMFilter,σ),x)
        | some (SMEReturn e) => π none (((match e with
            | some e' => SMProgRecv e' | none => SMProg),σ),x)
        | some (SMERecv _) => iprop(⌜ts = Tgt⌝)) -∗
      ((SMFilter,σ),σf) ≈≈> π := by
  iintro h
  unfold seq_map_trans
  iapply sim_gen_state_transform (map_trans (seq_product_trans m f) seq_map_filter)
    (((some SPRight,σ),σf),(SMFilter,true)) (fun x y => y = seq_map_state_trans m f x) _ π rfl
  iapply sim_gen_map false (seq_product_trans m f) seq_map_filter.{max s t e₂,e₁,e₂} _ SMFilter
  iapply sim_gen_seq_product_right m f σ σf
  iapply sim_gen_wand $$ h
  iintro %κ %w h
  cases ts <;> simp only [ds_handler_lift,sim_seq_product_right,sim_mapP,ts_all_ex,ts_wand_star]
  · iintro %p %hp %k %y %ok %hy
    cases κ with
    | none =>
      obtain rfl := hp
      obtain ⟨rfl,rfl,rfl⟩ := hy
      iapply seq_map_resume π none ((SMFilter,σ),w) $$ h
    | some a =>
      simp only [Option.map_some] at hy
      cases hy with
      | SeqMapFilterOut =>
        iapply seq_map_resume π _ ((SMFilter,σ),w) $$ h
      | @SeqMapFilterToProg e =>
        cases e with
        | some e => iapply seq_map_resume π none ((SMProgRecv e,σ),w) $$ h
        | none => iapply seq_map_resume π none ((SMProg,σ),w) $$ h
  · cases κ with
    | none =>
      iexists (some SPRight)
      isplit
      · ipureintro
        rfl
      iexists none,SMFilter,true
      isplit
      · ipureintro
        exact ⟨rfl,rfl,rfl⟩
      iapply seq_map_resume π none ((SMFilter,σ),w) $$ h
    | some a =>
      cases a with
      | SMERecv e =>
        icases h with %he
        cases he
      | SMEEmit e =>
        iexists (some SPRight)
        isplit
        · ipureintro
          trivial
        iexists (some e),SMFilter,true
        isplit
        · ipureintro
          exact SeqMapFilterOut
        iapply seq_map_resume π (some e) ((SMFilter,σ),w) $$ h
      | SMEReturn oe =>
        iexists (some SPLeft)
        isplit
        · ipureintro
          trivial
        iexists none,(match oe with | some e => SMProgRecv e | none => SMProg),true
        isplit
        · ipureintro
          exact SeqMapFilterToProg
        cases oe with
        | some e => iapply seq_map_resume π none ((SMProgRecv e,σ),w) $$ h
        | none => iapply seq_map_resume π none ((SMProg,σ),w) $$ h

@[rocq_alias dimsum.core.iris.combinators.sim_gen_seq_map_filter_recv]
theorem sim_gen_seq_map_filter_recv (σ : m.m_state) (σf : f.m_state) (e : EV₁) :
    ⊢ σf ≈≈> ⇑{ts,f} (fun κ x => match κ with
        | some e' => iprop(⌜SMERecv e = e'⌝ -∗/∗{ts} π none ((SMFilter,σ),x))
        | none => π none ((SMFilterRecv e,σ),x)) -∗
      (((SMFilterRecv e),σ),σf) ≈≈> π := by
  iintro h
  unfold seq_map_trans
  iapply sim_gen_state_transform (map_trans (seq_product_trans m f) seq_map_filter)
    (((some SPRight,σ),σf),((SMFilterRecv e),true)) (fun x y => y = seq_map_state_trans m f x) _ π rfl
  iapply sim_gen_map false (seq_product_trans m f) seq_map_filter.{max s t e₂,e₁,e₂} _ (SMFilterRecv e)
  iapply sim_gen_seq_product_right m f σ σf
  iapply sim_gen_wand $$ h
  iintro %κ %w h
  cases ts <;> simp only [ds_handler_lift,sim_seq_product_right,sim_mapP,ts_all_ex,ts_wand_star]
  · iintro %p %hp %k %y %ok %hy
    cases κ with
    | none =>
      obtain rfl := hp
      obtain ⟨rfl,rfl,rfl⟩ := hy
      iapply seq_map_resume π none (((SMFilterRecv e),σ),w) $$ h
    | some a =>
      simp only [Option.map_some] at hy
      cases hy with
      | SeqMapFilterRecv =>
        ihave h := h $$ %rfl
        iapply seq_map_resume π none ((SMFilter,σ),w) $$ h
  · cases κ with
    | none =>
      iexists (some SPRight)
      isplit
      · ipureintro
        rfl
      iexists none,(SMFilterRecv e),true
      isplit
      · ipureintro
        exact ⟨rfl,rfl,rfl⟩
      iapply seq_map_resume π none (((SMFilterRecv e),σ),w) $$ h
    | some a =>
      icases h with ⟨%he,h⟩
      subst a
      iexists (some SPRight)
      isplit
      · ipureintro
        trivial
      iexists none,SMFilter,true
      isplit
      · ipureintro
        exact SeqMapFilterRecv
      iapply seq_map_resume π none ((SMFilter,σ),w) $$ h

@[rocq_alias dimsum.core.iris.combinators.sim_gen_seq_map_prog_run]
theorem sim_gen_seq_map_prog_run (σ : m.m_state) (σf : f.m_state) :
    ⊢ σ ≈≈> seq_map_prog_runP π σf -∗
      ((SMProg,σ),σf) ≈≈> π := by
  iintro h
  unfold seq_map_trans
  iapply sim_gen_state_transform (map_trans (seq_product_trans m f) seq_map_filter)
    (((some SPLeft,σ),σf),(SMProg,true)) (fun x y => y = seq_map_state_trans m f x) _ π rfl
  iapply sim_gen_map false (seq_product_trans m f) seq_map_filter.{max s t e₂,e₁,e₂} _ SMProg
  iapply sim_gen_seq_product_left m f σ σf
  iapply sim_gen_wand $$ h
  iintro %κ %w h
  cases ts <;> simp only [seq_map_prog_runP,ds_handler_lift,sim_seq_product_left,sim_mapP,ts_all_ex,ts_wand_star]
  · iintro %p %hp %k %y %ok %hy
    cases κ with
    | none =>
      obtain rfl := hp
      obtain ⟨rfl,rfl,rfl⟩ := hy
      iapply seq_map_resume π none ((SMProg,w),σf) $$ h
    | some a =>
      simp only [Option.map_some] at hy
      cases hy with
      | SeqMapToFilter =>
        iapply seq_map_resume π none (((SMFilterRecv a),w),σf) $$ h
  · cases κ with
    | none =>
      iexists (some SPLeft)
      isplit
      · ipureintro
        rfl
      iexists none,SMProg,true
      isplit
      · ipureintro
        exact ⟨rfl,rfl,rfl⟩
      iapply seq_map_resume π none ((SMProg,w),σf) $$ h
    | some a =>
      iexists (some SPRight)
      isplit
      · ipureintro
        trivial
      iexists none,(SMFilterRecv a),true
      isplit
      · ipureintro
        exact SeqMapToFilter
      iapply seq_map_resume π none (((SMFilterRecv a),w),σf) $$ h

@[rocq_alias dimsum.core.iris.combinators.sim_gen_seq_map_prog_recv]
theorem sim_gen_seq_map_prog_recv (σ : m.m_state) (σf : f.m_state) (e : EV₁) :
    ⊢ σ ≈≈> seq_map_prog_recvP π e σf -∗
      (((SMProgRecv e),σ),σf) ≈≈> π := by
  iintro h
  unfold seq_map_trans
  iapply sim_gen_state_transform (map_trans (seq_product_trans m f) seq_map_filter)
    (((some SPLeft,σ),σf),((SMProgRecv e),true)) (fun x y => y = seq_map_state_trans m f x) _ π rfl
  iapply sim_gen_map false (seq_product_trans m f) seq_map_filter.{max s t e₂,e₁,e₂} _ (SMProgRecv e)
  iapply sim_gen_seq_product_left m f σ σf
  iapply sim_gen_wand $$ h
  iintro %κ %w h
  cases ts <;> simp only [seq_map_prog_recvP,ds_handler_lift,sim_seq_product_left,sim_mapP,ts_all_ex,ts_wand_star]
  · iintro %p %hp %k %y %ok %hy
    cases κ with
    | none =>
      obtain rfl := hp
      obtain ⟨rfl,rfl,rfl⟩ := hy
      iapply seq_map_resume π none (((SMProgRecv e),w),σf) $$ h
    | some a =>
      simp only [Option.map_some] at hy
      cases hy with
      | SeqMapProgRecv =>
        ihave h := h $$ %rfl
        iapply seq_map_resume π none ((SMProg,w),σf) $$ h
  · cases κ with
    | none =>
      iexists (some SPLeft)
      isplit
      · ipureintro
        rfl
      iexists none,(SMProgRecv e),true
      isplit
      · ipureintro
        exact ⟨rfl,rfl,rfl⟩
      iapply seq_map_resume π none (((SMProgRecv e),w),σf) $$ h
    | some a =>
      icases h with ⟨%he,h⟩
      subst a
      iexists (some SPLeft)
      isplit
      · ipureintro
        trivial
      iexists none,SMProg,true
      isplit
      · ipureintro
        exact SeqMapProgRecv
      iapply seq_map_resume π none ((SMProg,w),σf) $$ h

end seqMap

end DimSum
