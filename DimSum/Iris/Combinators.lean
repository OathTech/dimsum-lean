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

/-! ## Prepost names and filter rules (425–562) -/

open Iris.ORA

@[rocq_alias dimsum.core.iris.combinators.prepost_mnames]
structure PrepostMNames {EV : Type e} (m : ModTrans (io_event EV)) where
  mnPPσ : MName m.m_state

attribute [rocq_alias dimsum.core.iris.combinators.PrepostMNames] PrepostMNames.mk
attribute [rocq_alias dimsum.core.iris.combinators.mnPPσ] PrepostMNames.mnPPσ
export PrepostMNames (mnPPσ)

section names
variable {GF : BundledGFunctors.{max s t b e₁ e₂+1,max s t b e₁ e₂+1,max s t b e₁ e₂+1}}
  [DimsumGS GF] {EV₁ : Type e₁} {EV₂ : Type e₂} {S : Type t} {M : Type u}
  [UCMRA M] [Shrink.{u,b} M]
  {i : EV₂ → S → Prepost.{q,_,u} (EV₁ × S) M} {o : EV₁ → S → Prepost.{q,_,u} (EV₂ × S) M}
  {m : ModTrans.{max s t b e₁ e₂,e₁} (io_event EV₁)} [inh : Inhabited m.m_state]
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.combinators.Γ_prepost_in]
def Γ_prepost_in {ts : TgtSrc} (π : DSHandler GF true ts (prepost_trans i o m))
    (a : S) (x : UPred M) : IProp GF :=
  π.ds_handler_name ⤳ ((SMProg,default),((PPInside,a),uPred_shrink x))

end names

@[rocq_alias dimsum.core.iris.combinators.sim_gen_prepost_alloc_state]
theorem sim_gen_prepost_alloc_state {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF]
    {EV : Type e} (m : ModTrans.{s,e} (io_event EV)) [Inhabited m.m_state] :
    ⊢@{IProp GF} |==> ∃ γ : PrepostMNames m, γ.mnPPσ ⤳ - := by
  imod mstate_var_alloc m.m_state with ⟨%γ,h⟩
  imodintro
  iexists PrepostMNames.mk (m := m) γ
  iexact h

section outside
variable {GF : BundledGFunctors.{max s t b e₁ e₂+1,max s t b e₁ e₂+1,max s t b e₁ e₂+1}}
  [DimsumGS GF] {EV₁ : Type e₁} {EV₂ : Type e₂} {S : Type t} {M : Type u}
  [UCMRA M] [Shrink.{u,b} M]
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.combinators.sim_gen_prepost_Outside]
theorem sim_gen_prepost_Outside [SatG GF M] [ORA.Discrete M] [∀ x : M, CoreCancelable x]
    {i : EV₂ → S → Prepost.{q,_,u} (EV₁ × S) M} {o : EV₁ → S → Prepost.{q,_,u} (EV₂ × S) M}
    {m : ModTrans.{max s t b e₁ e₂,e₁} (io_event EV₁)} [VisNoAng m] [Inhabited m.m_state]
    {ts : TgtSrc} {hb : Bool}
    {π : DSHandler GF hb ts (prepost_trans i o m)} (a : S) (σ : m.m_state) (x : uPred_small M) :
    ⊢ (∀/∃{ts} e, ▷ₒ? ts (|==> π (¿e) ((SMFilter,σ),((PPRecv1 e,a),x)))) -∗
      ((SMFilter,σ),((PPOutside,a),x)) ≈≈> π := by
  iintro h
  iapply sim_gen_seq_map_filter
  iapply sim_gen_step_end
  cases ts <;> simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  · iintro %κ %P %step
    cases step with
    | @PPOutsideS _ _ e =>
      ihave h := h $$ %e
      imodintro
      iexists ((PPRecv1 e,a),x)
      isplit
      · ipureintro
        rfl
      imod h with h
      imod h with h
      imodintro
      simp only [ds_handler_lift]
      iexact h
  · icases h with ⟨%e,h⟩
    iexists (some (SMEEmit (Incoming,e))), (fun w => w = ((PPRecv1 e,a),x))
    isplit
    · ipureintro
      exact PPOutsideS
    iintro !> %w %hw
    subst w
    imod h with h
    imodintro
    simp only [ds_handler_lift]
    iexact h

@[rocq_alias dimsum.core.iris.combinators.sim_tgt_prepost_Recv1]
theorem sim_tgt_prepost_Recv1 [SatG GF M] [ORA.Discrete M] [∀ x : M, CoreCancelable x]
    {i : EV₂ → S → Prepost.{q,_,u} (EV₁ × S) M} {o : EV₁ → S → Prepost.{q,_,u} (EV₂ × S) M}
    {m : ModTrans.{max s t b e₁ e₂,e₁} (io_event EV₁)} [VisNoAng m] [Inhabited m.m_state]
    {hb : Bool} (a : S) (σ : m.m_state) (x : UPred M)
    (π : DSHandler GF hb Tgt (prepost_trans i o m)) (e : EV₂)
    (γ : SatName M) :
    ⊢ (∃ r y, ⌜pp_to_ex (i e a) (fun r' y' => r = r' ∧ y = y')⌝ ∗
        |==> (⌈{sat (GF := GF) γ}⌉ ∗ ⌈x ∗ y @ᵂ sat (GF := GF) γ⌉ ∗
          ∀ x', sat_closed γ false x' ==∗
            π none ((SMProgRecv (Incoming,r.1),σ),((PPInside,r.2),uPred_shrink x')))) -∗
      ((SMFilter,σ),((PPRecv1 e,a),uPred_shrink x)) ≈≈> π := by
  iintro h
  iapply sim_gen_seq_map_filter
  iapply sim_gen_step
  simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  iintro %κ %P %step
  cases step
  icases h with ⟨%r,%y,%he,h⟩
  imod h with ⟨ht,hp,h⟩
  ihave ⟨%x',hs,hc⟩ := sat_close (GF := GF) γ iprop(x ∗ y) $$ hp ht
  icases hs with %hs
  imodintro
  iexists ((PPRecv2 r.1,r.2),uPred_shrink x')
  isplit
  · ipureintro
    refine pp_to_ex_mono _ _ _ he ?_
    rintro _ _ ⟨rfl,rfl⟩
    rw [uPred_expand_shrink]
    exact ⟨x',satisfiable_mono _ _ hs sep_assoc.mp,rfl⟩
  iapply ord_later_intro
  imodintro
  iright
  isplit
  · ipureintro
    rfl
  iapply sim_tgt_step_end
  iintro %k %Q %step
  cases step
  imodintro
  iexists ((PPInside,r.2),uPred_shrink x')
  isplit
  · ipureintro
    rfl
  iapply ord_later_intro
  imod h $$ %x' hc with h
  imodintro
  simp only [ds_handler_lift]
  iexact h

end outside

section reopen
variable {GF : BundledGFunctors.{v,v,v}} {M : Type u} [UCMRA M]
local bi (IProp GF)

-- Reorder the reopened resource in the two universal filter rules (508, 530).
private theorem prepost_reopen_split [SatG GF M] [ORA.Discrete M] (γ : SatName M)
    (c : Bool) (x y x' : UPred M) :
    ⊢ ⌈bif c then iprop((x' ∗ y) ∗ x) else iprop(x' ∗ y) @ᵂ sat (GF := GF) γ⌉ -∗
      ⌈bif c then iprop(x ∗ y) else y @ᵂ sat (GF := GF) γ⌉ ∗ ⌈x' @ᵂ sat (GF := GF) γ⌉ := by
  cases c <;> simp only [Bool.cond_true,Bool.cond_false]
  · iintro ⟨hx',hy⟩
    iframe
  · iintro ⟨⟨hx',hy⟩,hx⟩
    rw [(weak_embed_sep (sat (GF := GF) γ) x y).to_eq]
    iframe

end reopen

section wrapper
variable {GF : BundledGFunctors.{max s t b e₁ e₂+1,max s t b e₁ e₂+1,max s t b e₁ e₂+1}}
  [DimsumGS GF] {EV₁ : Type e₁} {EV₂ : Type e₂} {S : Type t} {M : Type u}
  [UCMRA M] [Shrink.{u,b} M]
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.combinators.sim_tgt_prepost_Inside]
theorem sim_tgt_prepost_Inside [SatG GF M] [ORA.Discrete M] [∀ x : M, CoreCancelable x]
    {i : EV₂ → S → Prepost.{q,_,u} (EV₁ × S) M} {o : EV₁ → S → Prepost.{q,_,u} (EV₂ × S) M}
    {m : ModTrans.{max s t b e₁ e₂,e₁} (io_event EV₁)} [VisNoAng m] [Inhabited m.m_state]
    {hb : Bool} (a : S) (σ : m.m_state) (x : UPred M)
    (π : DSHandler GF hb Tgt (prepost_trans i o m)) (e : io_event EV₁)
    (γ : SatName M) (c : Bool) :
    ⊢ (sat_closed γ c x ∗ ∀ r y x', ⌜pp_to_ex (o e.2 a) (fun r' y' => r' = r ∧ y' = y)⌝ -∗
        ⌈{sat (GF := GF) γ}⌉ -∗ ⌈bif c then iprop(x ∗ y) else y @ᵂ sat (GF := GF) γ⌉ -∗
        ⌈x' @ᵂ sat (GF := GF) γ⌉ -∗ ▷ₒ (|==>
          π (¡r.1) ((SMFilter,σ),((PPOutside,r.2),uPred_shrink x')))) -∗
      ((SMFilterRecv e,σ),((PPInside,a),uPred_shrink x)) ≈≈> π := by
  iintro ⟨hc,h⟩
  iapply sim_gen_bind
  iapply sim_gen_seq_map_filter_recv
  iapply sim_tgt_step_end
  iintro %κ %P %step
  cases step with
  | @PPInsideS _ _ k =>
    imodintro
    iexists ((PPSend1 k,a),uPred_shrink x)
    isplit
    · ipureintro
      rfl
    iapply ord_later_intro
    imodintro
    simp only [ds_handler_lift,ts_wand_star]
    iintro %he
    obtain rfl := SMEvent.SMERecv.inj he
    iright
    isplit
    · ipureintro
      trivial
    iapply sim_gen_seq_map_filter
    iapply sim_gen_step
    simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
    iintro %κ %P %step
    cases step with
    | @PPSend1S _ _ _ r y x' hs he =>
      rw [uPred_expand_shrink] at hs
      have hs' := satisfiable_mono _ _ hs sep_assoc.mpr
      imod hc $$ %(iprop(x' ∗ y)) %hs' with ⟨ht,hp⟩
      ihave ⟨hy,hx'⟩ := prepost_reopen_split γ c x y x' $$ hp
      ihave h := h $$ %r %y %x' %he ht hy hx'
      imodintro
      iexists ((PPSend2 r.1,r.2),uPred_shrink x')
      isplit
      · ipureintro
        rfl
      iapply ord_later_intro
      imodintro
      iright
      isplit
      · ipureintro
        rfl
      iapply sim_gen_step
      simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
      iintro %κ %P %step
      cases step
      imodintro
      iexists ((PPOutside,r.2),uPred_shrink x')
      isplit
      · ipureintro
        rfl
      imod h with h
      imod h with h
      imodintro
      ileft
      simp only [ds_handler_lift]
      iexact h

@[rocq_alias dimsum.core.iris.combinators.sim_src_prepost_Recv1]
theorem sim_src_prepost_Recv1 [SatG GF M] [ORA.Discrete M] [∀ x : M, CoreCancelable x]
    {i : EV₂ → S → Prepost.{q,_,u} (EV₁ × S) M} {o : EV₁ → S → Prepost.{q,_,u} (EV₂ × S) M}
    {m : ModTrans.{max s t b e₁ e₂,e₁} (io_event EV₁)} [VisNoAng m] [Inhabited m.m_state]
    {hb : Bool} (a : S) (σ : m.m_state) (x : UPred M)
    (π : DSHandler GF hb Src (prepost_trans i o m)) (e : EV₂)
    (γ : SatName M) (c : Bool) :
    ⊢ (sat_closed γ c x ∗ ∀ r y x', ⌜pp_to_ex (i e a) (fun r' y' => r' = r ∧ y' = y)⌝ -∗
        ⌈{sat (GF := GF) γ}⌉ -∗ ⌈bif c then iprop(x ∗ y) else y @ᵂ sat (GF := GF) γ⌉ -∗
        ⌈x' @ᵂ sat (GF := GF) γ⌉ ==∗
          π none ((SMProgRecv (Incoming,r.1),σ),((PPInside,r.2),uPred_shrink x'))) -∗
      ((SMFilter,σ),((PPRecv1 e,a),uPred_shrink x)) ≈≈> π := by
  iintro ⟨hc,h⟩
  iapply sim_gen_seq_map_filter
  iapply sim_gen_step
  simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  iexists none,(fun w => pp_to_ex (i e a) (fun r y =>
    ∃ x', satisfiable iprop(uPred_expand (uPred_shrink x) ∗ y ∗ x') ∧
      w = ((PPRecv2 r.1,r.2),uPred_shrink x')))
  isplit
  · ipureintro
    exact PPRecv1S
  iintro !> %w %hw
  obtain ⟨r,y,⟨x',hs,rfl⟩,he⟩ := (pp_to_ex_exists _ _).mp hw
  rw [uPred_expand_shrink] at hs
  have hs' := satisfiable_mono _ _ hs (sep_symm.trans (sep_mono sep_symm .rfl))
  imod hc $$ %(iprop(x' ∗ y)) %hs' with ⟨ht,hp⟩
  ihave ⟨hy,hx'⟩ := prepost_reopen_split γ c x y x' $$ hp
  imodintro
  iright
  isplit
  · ipureintro
    rfl
  iapply sim_gen_step
  simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  iexists (some (SMEReturn (¿r.1))),(fun w => w = ((PPInside,r.2),uPred_shrink x'))
  isplit
  · ipureintro
    exact PPRecv2S
  iintro !> %w %hw
  subst w
  imod h $$ %r %y %x' %he ht hy hx' with h
  imodintro
  ileft
  simp only [ds_handler_lift]
  iexact h

@[rocq_alias dimsum.core.iris.combinators.sim_src_prepost_Inside]
theorem sim_src_prepost_Inside [SatG GF M] [ORA.Discrete M] [∀ x : M, CoreCancelable x]
    {i : EV₂ → S → Prepost.{q,_,u} (EV₁ × S) M} {o : EV₁ → S → Prepost.{q,_,u} (EV₂ × S) M}
    {m : ModTrans.{max s t b e₁ e₂,e₁} (io_event EV₁)} [VisNoAng m] [Inhabited m.m_state]
    {hb : Bool} (a : S) (σ : m.m_state) (x : UPred M)
    (π : DSHandler GF hb Src (prepost_trans i o m)) (e : EV₁)
    (γ : SatName M) :
    ⊢ (∃ r y, ⌜pp_to_ex (o e a) (fun r' y' => r' = r ∧ y' = y)⌝ ∗
        |==> (⌈{sat (GF := GF) γ}⌉ ∗ ⌈x ∗ y @ᵂ sat (GF := GF) γ⌉ ∗
          ∀ x', sat_closed γ false x' ==∗
            π (¡r.1) ((SMFilter,σ),((PPOutside,r.2),uPred_shrink x')))) -∗
      ((SMFilterRecv (Outgoing,e),σ),((PPInside,a),uPred_shrink x)) ≈≈> π := by
  iintro h
  iapply sim_gen_bind
  iapply sim_gen_seq_map_filter_recv
  iapply sim_gen_step_end
  simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  iexists (some (SMERecv (Outgoing,e))),(fun w => w = ((PPSend1 e,a),uPred_shrink x))
  isplit
  · ipureintro
    exact PPInsideS
  iintro !> %w %hw
  subst w
  icases h with ⟨%r,%y,%he,h⟩
  imod h with ⟨ht,hp,h⟩
  ihave ⟨%x',hs,hc⟩ := sat_close (GF := GF) γ iprop(x ∗ y) $$ hp ht
  icases hs with %hs
  imodintro
  simp only [ds_handler_lift]
  isplit
  · ipureintro
    trivial
  iright
  isplit
  · ipureintro
    trivial
  iapply sim_gen_seq_map_filter
  iapply sim_gen_step
  simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  iexists none,(fun w => w = ((PPSend2 r.1,r.2),uPred_shrink x'))
  isplit
  · ipureintro
    apply PPSend1S _ he
    rw [uPred_expand_shrink]
    exact satisfiable_mono _ _ hs (sep_symm.trans (sep_mono .rfl sep_symm))
  iintro !> %w %hw
  subst w
  imodintro
  iright
  isplit
  · ipureintro
    rfl
  iapply sim_gen_step
  simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  iexists (some (SMEEmit (Outgoing,r.1))),(fun w => w = ((PPOutside,r.2),uPred_shrink x'))
  isplit
  · ipureintro
    exact PPSend2S
  iintro !> %w %hw
  subst w
  imod h $$ %x' hc with h
  imodintro
  ileft
  simp only [ds_handler_lift]
  iexact h

end wrapper

section prepostHandlers
variable {GF : BundledGFunctors.{max s t b e₁ e₂+1,max s t b e₁ e₂+1,max s t b e₁ e₂+1}}
  [DimsumGS GF] {EV₁ : Type e₁} {EV₂ : Type e₂} {S : Type t} {M : Type u}
  [UCMRA M] [Shrink.{u,b} M] [sg : SatG GF M] [dis : ORA.Discrete M] [cc : ∀ x : M, CoreCancelable x]
  {i : EV₂ → S → Prepost.{q,_,u} (EV₁ × S) M} {o : EV₁ → S → Prepost.{q,_,u} (EV₂ × S) M}
  {m : ModTrans.{max s t b e₁ e₂,e₁} (io_event EV₁)} [vis : VisNoAng m] [inh : Inhabited m.m_state]
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.combinators.prepost_runP]
def prepost_runP {hb : Bool} {ts : TgtSrc} (γ : SatName M)
    (π : DSHandler GF hb ts (prepost_trans i o m)) (a : S) (x : UPred M) : DSHandler GF false ts m :=
  ⇑{ts,m} (fun κ σ => match κ with
    | some e => match ts with
      | Tgt => iprop(∃ c, sat_closed γ c x ∗ ∀ r y x',
          ⌜pp_to_ex (o e.2 a) (fun r' y' => r' = r ∧ y' = y)⌝ -∗
          ⌈{sat (GF := GF) γ}⌉ -∗ ⌈bif c then iprop(x ∗ y) else y @ᵂ sat (GF := GF) γ⌉ -∗
          ⌈x' @ᵂ sat (GF := GF) γ⌉ -∗ ▷ₒ (|==>
            π (¡r.1) ((SMFilter,σ),((PPOutside,r.2),uPred_shrink x'))))
      | Src => iprop(⌜e.1 = Outgoing⌝ ∗
          ∃ r y, ⌜pp_to_ex (o e.2 a) (fun r' y' => r' = r ∧ y' = y)⌝ ∗
          |==> (⌈{sat (GF := GF) γ}⌉ ∗ ⌈x ∗ y @ᵂ sat (GF := GF) γ⌉ ∗
            ∀ x', sat_closed γ false x' ==∗
              π (¡r.1) ((SMFilter,σ),((PPOutside,r.2),uPred_shrink x'))))
    | none => π none ((SMProg,σ),((PPInside,a),uPred_shrink x)))

@[rocq_alias dimsum.core.iris.combinators.prepost_recvP]
def prepost_recvP {hb : Bool} {ts : TgtSrc}
    (π : DSHandler GF hb ts (prepost_trans i o m)) (a : S) (x : UPred M) (e : io_event EV₁) :
    DSHandler GF false ts m :=
  ⇑{ts,m} (fun κ σ => match κ with
    | some e' => iprop(⌜e = e'⌝ -∗/∗{ts} π none ((SMProg,σ),((PPInside,a),uPred_shrink x)))
    | none => π none ((SMProgRecv e,σ),((PPInside,a),uPred_shrink x)))

-- The shared last case of the handler obligation and the running rule (604–609, 630–636).
private theorem prepost_runP_elim {ts : TgtSrc} (γ : SatName M)
    (π : DSHandler GF true ts (prepost_trans i o m)) (a : S) (x : UPred M)
    (κ : Option (io_event EV₁)) (σ : m.m_state) :
    ⊢ prepost_runP.{q,u,b,s,t,e₁,e₂} γ π a x κ σ -∗
      seq_map_prog_runP π ((PPInside,a),uPred_shrink x) κ σ := by
  iintro h
  simp only [prepost_runP,seq_map_prog_runP,ds_handler_lift]
  cases κ with
  | none => iexact h
  | some e =>
    obtain ⟨dir,e⟩ := e
    iapply ds_handler_continue
    cases ts
    · icases h with ⟨%c,h⟩
      iapply sim_tgt_prepost_Inside.{q,u,b,s,t,e₁,e₂} a σ x π (dir,e) γ c $$ h
    · icases h with ⟨%hdir,h⟩
      change dir = Outgoing at hdir
      subst dir
      iapply sim_src_prepost_Inside.{q,u,b,s,t,e₁,e₂} a σ x π e γ $$ h

@[rocq_alias dimsum.core.iris.combinators.prepost_handler]
def prepost_handler {ts : TgtSrc} (π : DSHandler GF true ts (prepost_trans i o m))
    (γ : PrepostMNames m) (γsat : SatName M) : DSHandler GF true ts m :=
  DsHandler true ts γ.mnPPσ (fun κ σ =>
    iprop(∀ oe a x, π.ds_handler_name ⤳
      (((match oe with | some e => SMProgRecv e | none => SMProg),default),
        ((PPInside,a),uPred_shrink x)) -∗
      match oe with
      | some e => prepost_recvP.{q,u,b,s,t,e₁,e₂} π a x e κ σ
      | none => prepost_runP.{q,u,b,s,t,e₁,e₂} γsat π a x κ σ)) (by
    simp only [ite_true]
    intro σ
    iintro h %oe %a %x hp
    cases oe with
    | some e =>
      ieval (simp only [prepost_recvP,ds_handler_lift])
      iapply ds_handler_continue
      iapply sim_gen_seq_map_prog_recv
      iapply sim_gen_wand $$ h
      iintro %k %z h
      simp only [ds_handler_lift]
      ihave h := h $$ %(some e) %a %x hp
      cases k <;> simp only [prepost_recvP,seq_map_prog_recvP,ds_handler_lift] <;> iexact h
    | none =>
      ieval (simp only [prepost_runP,ds_handler_lift])
      iapply ds_handler_continue
      iapply sim_gen_seq_map_prog_run
      iapply sim_gen_wand $$ h
      iintro %k %z h
      iapply prepost_runP_elim.{q,u,b,s,t,e₁,e₂} γsat π a x
      simp only [ds_handler_lift]
      ihave h := h $$ %none %a %x hp
      simp only
      iexact h)

private theorem prepost_name {ts : TgtSrc} (π : DSHandler GF true ts (prepost_trans i o m))
    (γ : PrepostMNames m) (γsat : SatName M) :
    (prepost_handler.{q,u,b,s,t,e₁,e₂} π γ γsat).ds_handler_name = γ.mnPPσ := rfl

private theorem prepost_handle {ts : TgtSrc} (π : DSHandler GF true ts (prepost_trans i o m))
    (γ : PrepostMNames m) (γsat : SatName M) (κ : Option (io_event EV₁)) (σ : m.m_state) :
    prepost_handler.{q,u,b,s,t,e₁,e₂} π γ γsat κ σ =
    iprop(∀ oe a x, π.ds_handler_name ⤳
      (((match oe with | some e => SMProgRecv e | none => SMProg),default),
        ((PPInside,a),uPred_shrink x)) -∗
      match oe with
      | some e => prepost_recvP.{q,u,b,s,t,e₁,e₂} π a x e κ σ
      | none => prepost_runP.{q,u,b,s,t,e₁,e₂} γsat π a x κ σ) := by
  simp only [prepost_handler,DsHandler]

@[rocq_alias dimsum.core.iris.combinators.sim_gen_prepost_handler_recv]
theorem sim_gen_prepost_handler_recv {ts : TgtSrc}
    (π : DSHandler GF true ts (prepost_trans i o m))
    (γ : PrepostMNames m) (e : io_event EV₁) (a : S) (x : UPred M) (σ : m.m_state) (γs : SatName M) :
    ⊢ π.ds_handler_name ⤳ - -∗
      (π.ds_handler_name ⤳ ((SMProgRecv e,default),((PPInside,a),uPred_shrink x)) -∗
        σ ≈≈> prepost_handler.{q,u,b,s,t,e₁,e₂} π γ γs) -∗
      ((SMProgRecv e,σ),((PPInside,a),uPred_shrink x)) ≈≈> π := by
  iintro hp h
  iapply sim_gen_seq_map_prog_recv
  imod mstate_var_split π.ds_handler_name
    ((SMProgRecv e,default),((PPInside,a),uPred_shrink x)) $$ hp with ⟨hp,hp'⟩
  ihave h := h $$ hp
  iapply sim_gen_wand $$ h
  iintro %κ %z h
  simp only [prepost_handle]
  ihave h := h $$ %(some e) %a %x hp'
  cases κ <;> simp only [prepost_recvP,seq_map_prog_recvP,ds_handler_lift] <;> iexact h

@[rocq_alias dimsum.core.iris.combinators.sim_gen_prepost_handler_run]
theorem sim_gen_prepost_handler_run {ts : TgtSrc}
    (π : DSHandler GF true ts (prepost_trans i o m))
    (γ : PrepostMNames m) (a : S) (x : UPred M) (σ : m.m_state) (γs : SatName M) :
    ⊢ π.ds_handler_name ⤳ - -∗
      (Γ_prepost_in.{q,u,b,s,t,e₁,e₂} π a x -∗
        σ ≈≈> prepost_handler.{q,u,b,s,t,e₁,e₂} π γ γs) -∗
      ((SMProg,σ),((PPInside,a),uPred_shrink x)) ≈≈> π := by
  iintro hp h
  iapply sim_gen_seq_map_prog_run
  imod mstate_var_split π.ds_handler_name
    ((SMProg,default),((PPInside,a),uPred_shrink x)) $$ hp with ⟨hp,hp'⟩
  unfold Γ_prepost_in
  ihave h := h $$ hp
  iapply sim_gen_wand $$ h
  iintro %κ %z h
  simp only [prepost_handle]
  ihave h := h $$ %none %a %x hp'
  simp only
  iapply prepost_runP_elim.{q,u,b,s,t,e₁,e₂} γs π a x $$ h

@[rocq_alias dimsum.core.iris.combinators.prepost_recv_switch]
def prepost_recv_switch {ts : TgtSrc} (π : DSHandler GF true ts (prepost_trans i o m))
    (γ : PrepostMNames m) (γs : SatName M) (a : S) (x : UPred M) (e : EV₁) : IProp GF :=
  iprop(∃ P, prepost_handler.{q,u,b,s,t,e₁,e₂} π γ γs ⤆ P ∗
    ((¿[e @ prepost_handler.{q,u,b,s,t,e₁,e₂} π γ γs]~> Γ_prepost_in.{q,u,b,s,t,e₁,e₂} π a x) -∗ P))

@[rocq_alias dimsum.core.iris.combinators.prepost_waiting]
def prepost_waiting {ts : TgtSrc} (π : DSHandler GF true ts (prepost_trans i o m))
    (γ : PrepostMNames m) (a : S) (x : UPred M) : IProp GF :=
  iprop(∀ σ, γ.mnPPσ ⤳ σ -∗ π.ds_handler_name ⤳ - -∗
    ((SMFilter,σ),((PPOutside,a),uPred_shrink x)) ≈≈> π)

end prepostHandlers

section prepostInit
variable {GF : BundledGFunctors.{max s t b e₁ e₂+1,max s t b e₁ e₂+1,max s t b e₁ e₂+1}}
  [DimsumGS GF] {EV₁ : Type e₁} {EV₂ : Type e₂} {S : Type t} {M : Type u}
  [UCMRA M] [Shrink.{u,b} M]
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.combinators.sim_prepost_init]
theorem sim_prepost_init [SatG GF M] [ORA.Discrete M] [∀ x : M, CoreCancelable x]
    {i : EV₂ → S → Prepost.{q,_,u} (EV₁ × S) M} {o : EV₁ → S → Prepost.{q,_,u} (EV₂ × S) M}
    {m : ModTrans.{max s t b e₁ e₂,e₁} (io_event EV₁)} [VisNoAng m] [Inhabited m.m_state]
    {ts : TgtSrc} {γ : PrepostMNames m}
    {π : DSHandler GF true ts (prepost_trans i o m)} (a : S) (x : UPred M) (σ : m.m_state) :
    ⊢ γ.mnPPσ ⤳ σ -∗ π.ds_handler_name ⤳ - -∗ prepost_waiting.{q,u,b,s,t,e₁,e₂} π γ a x -∗
      ((SMFilter,σ),((PPOutside,a),uPred_shrink x)) ≈≈> π := by
  unfold prepost_waiting
  iintro hv hp h
  iapply h $$ %σ hv hp

end prepostInit

section waiting
variable {GF : BundledGFunctors.{max s t b e₁ e₂+1,max s t b e₁ e₂+1,max s t b e₁ e₂+1}}
  [DimsumGS GF] {EV₁ : Type e₁} {EV₂ : Type e₂} {S : Type t} {M : Type u}
  [UCMRA M] [Shrink.{u,b} M] [sg : SatG GF M] [dis : ORA.Discrete M] [cc : ∀ x : M, CoreCancelable x]
  {i : EV₂ → S → Prepost.{q,_,u} (EV₁ × S) M} {o : EV₁ → S → Prepost.{q,_,u} (EV₂ × S) M}
  {m : ModTrans.{max s t b e₁ e₂,e₁} (io_event EV₁)} [vis : VisNoAng m] [inh : Inhabited m.m_state]
local bi (IProp GF)
variable {γ : PrepostMNames m} {γs : SatName M}

@[rocq_alias dimsum.core.iris.combinators.prepost_waiting_tgt_intro]
theorem prepost_waiting_tgt_intro {π : DSHandler GF true Tgt (prepost_trans i o m)} (a : S) (x : UPred M) :
    ⊢ (▷ₒ (∀ e, |~[(¿e) @ π]~>
        ∃ r y, ⌜pp_to_ex (i e a) (fun r' y' => r = r' ∧ y = y')⌝ ∗
          |==> (⌈{sat (GF := GF) γs}⌉ ∗ ⌈x ∗ y @ᵂ sat (GF := GF) γs⌉ ∗
            ∀ x', sat_closed γs false x' -∗
              |~[- @ π]~> prepost_recv_switch.{q,u,b,s,t,e₁,e₂} π γ γs r.2 x' r.1))) -∗
      prepost_waiting.{q,u,b,s,t,e₁,e₂} π γ a x := by
  unfold prepost_waiting
  iintro h %σ hv hp
  iapply sim_gen_prepost_Outside.{q,u,b,s,t,e₁,e₂} a σ (uPred_shrink x)
  simp only [ts_all_ex,ts_ord_later]
  iintro %e
  imod h with h
  ihave h := h $$ %e
  imod mstate_var_split π.ds_handler_name ((SMFilter,σ),((PPRecv1 e,a),uPred_shrink x))
    $$ hp with ⟨hp,hp'⟩
  imodintro
  iapply switch_mod_elim $$ hp h
  iintro %w hw ⟨%r,%y,%he,h⟩
  imod h with ⟨ht,hy,h⟩
  icases mstate_var_merge _ $$ hw hp' with ⟨%hw,hp⟩
  subst w
  iapply sim_tgt_prepost_Recv1.{q,u,b,s,t,e₁,e₂} a σ x π e γs
  iexists r,y
  isplit
  · ipureintro
    exact he
  imodintro
  iframe ht hy
  iintro %x' hc
  ihave h := h $$ %x' hc
  imod mstate_var_split π.ds_handler_name ((SMProgRecv (Incoming,r.1),σ),((PPInside,r.2),uPred_shrink x'))
    $$ hp with ⟨hp,hp'⟩
  imodintro
  iapply switch_mod_elim $$ hp h
  unfold prepost_recv_switch
  iintro %w hw ⟨%P,hs,h⟩
  icases mstate_var_merge _ $$ hw hp' with ⟨%hw,hp⟩
  subst w
  iapply sim_gen_prepost_handler_recv.{q,u,b,s,t,e₁,e₂} π γ (Incoming,r.1) r.2 x' σ γs $$ hp
  iintro hp
  iapply sim_suspended_elim _ _ σ $$ [hv] hs
  · simp only [prepost_name]
    iexact hv
  iapply h
  iapply switch_recv_intro_tgt
  iintro %k
  iapply switch_mod_intro
  iintro %z hv hs
  simp only [prepost_handle,prepost_name]
  iintro %oe %a' %y' hp'
  icases mstate_var_merge _ $$ hp hp' with ⟨%hσ,hp⟩
  cases oe with
  | none => cases hσ
  | some e' =>
    obtain ⟨hd,hp⟩ := Prod.mk.inj hσ
    have he := SeqMapCase.SMProgRecv.inj (Prod.mk.inj hd).1
    subst e'
    obtain ⟨ha,heq⟩ := Prod.mk.inj hp
    have ha' := (Prod.mk.inj ha).2
    subst a'
    have heq' := (uPred_shrink_inj M).inj _ _ heq
    subst y'
    simp only [prepost_recvP,ds_handler_lift,ts_wand_star]
    iintro %hk
    obtain rfl := (Prod.mk.inj hk).2
    iapply ds_handler_continue
    iapply sim_gen_prepost_handler_run.{q,u,b,s,t,e₁,e₂} π γ r.2 x' z γs $$ hp
    iintro hp
    iapply sim_suspended_elim _ _ z $$ [hv] hs
    · simp only [prepost_name]
      iexact hv
    isplit
    · ipureintro
      rfl
    iexact hp

@[rocq_alias dimsum.core.iris.combinators.sim_tgt_prepost_out]
theorem sim_tgt_prepost_out (π : DSHandler GF true Tgt (prepost_trans i o m))
    (e : EV₁) (x : UPred M) (a : S) :
    ⊢ Γ_prepost_in.{q,u,b,s,t,e₁,e₂} π a x -∗ sat_closed γs false x -∗
      (∀ r y x', ⌜pp_to_ex (o e a) (fun r' y' => r' = r ∧ y' = y)⌝ -∗
        ⌈{sat (GF := GF) γs}⌉ -∗ ⌈y @ᵂ sat (GF := GF) γs⌉ -∗ ⌈x' @ᵂ sat (GF := GF) γs⌉ ==∗
        |~[(¡r.1) @ π]~> prepost_waiting.{q,u,b,s,t,e₁,e₂} π γ r.2 x') -∗
      |~[(¡e) @ prepost_handler.{q,u,b,s,t,e₁,e₂} π γ γs] := by
  iintro hp hc h
  iapply switch_end_intro
  iintro %σ hv
  simp only [prepost_handle,prepost_name]
  iintro %oe %a' %y' hp'
  unfold Γ_prepost_in
  icases mstate_var_merge _ $$ hp hp' with ⟨%hσ,hp⟩
  cases oe with
  | some _ => cases hσ
  | none =>
    obtain ⟨ha,heq⟩ := Prod.mk.inj (Prod.mk.inj hσ).2
    have ha' := (Prod.mk.inj ha).2
    subst a'
    have heq' := (uPred_shrink_inj M).inj _ _ heq
    subst y'
    simp only [prepost_runP,ds_handler_lift]
    iexists false
    simp only [Bool.cond_false]
    isplitl [hc]
    · iexact hc
    iintro %r %y %x' %he ht hy hx
    iapply ord_later_intro
    imod mstate_var_split π.ds_handler_name ((SMFilter,σ),((PPOutside,r.2),uPred_shrink x'))
      $$ hp with ⟨hp,hp'⟩
    ihave hs : (π ⤆ prepost_waiting.{q,u,b,s,t,e₁,e₂} π γ r.2 x') $$ [hv hp]
    · iapply sim_suspended_intro
      iintro %w hw hwait
      icases mstate_var_merge _ $$ hw hp with ⟨%hw,hp⟩
      subst w
      unfold prepost_waiting
      iapply hwait $$ %σ hv hp
    imod h $$ %r %y %x' %he ht hy hx with h
    ihave he := h $$ hs
    imodintro
    iapply switch_end_elim $$ hp' he

@[rocq_alias dimsum.core.iris.combinators.sim_prepost_None]
theorem sim_prepost_None {ts : TgtSrc} (π : DSHandler GF true ts (prepost_trans i o m))
    (a : S) (x : UPred M) (P : IProp GF) :
    ⊢ Γ_prepost_in.{q,u,b,s,t,e₁,e₂} π a x -∗ (|~[- @ π]~> (Γ_prepost_in.{q,u,b,s,t,e₁,e₂} π a x -∗ P)) -∗
      |~[- @ prepost_handler.{q,u,b,s,t,e₁,e₂} π γ γs]~> P := by
  iintro hp h
  iapply switch_mod_intro
  iintro %σ hv hs
  simp only [prepost_handle,prepost_name]
  iintro %oe %a' %y' hp'
  unfold Γ_prepost_in
  icases mstate_var_merge _ $$ hp hp' with ⟨%hσ,hp⟩
  cases oe with
  | some _ => cases hσ
  | none =>
    obtain ⟨ha,heq⟩ := Prod.mk.inj (Prod.mk.inj hσ).2
    have ha' := (Prod.mk.inj ha).2
    subst a'
    have heq' := (uPred_shrink_inj M).inj _ _ heq
    subst y'
    simp only [prepost_runP,ds_handler_lift]
    iapply ds_handler_continue
    iapply bupd_sim_gen
    imod mstate_var_split π.ds_handler_name ((SMProg,σ),((PPInside,a),uPred_shrink x))
      $$ hp with ⟨hp,hp'⟩
    imodintro
    iapply sim_gen_stop
    iapply switch_mod_elim $$ hp h
    iintro %w hw h
    icases mstate_var_merge _ $$ hw hp' with ⟨%hw,hp⟩
    subst w
    iapply sim_gen_prepost_handler_run.{q,u,b,s,t,e₁,e₂} π γ a x σ γs $$ hp
    iintro hp
    iapply sim_suspended_elim _ _ σ $$ [hv] hs
    · simp only [prepost_name]
      iexact hv
    unfold Γ_prepost_in
    iapply h $$ hp

@[rocq_alias dimsum.core.iris.combinators.prepost_recv_switch_intro]
theorem prepost_recv_switch_intro {ts : TgtSrc} {π : DSHandler GF true ts (prepost_trans i o m)}
    (a : S) (x : UPred M) (P : IProp GF) (e : EV₁) :
    ⊢ prepost_handler.{q,u,b,s,t,e₁,e₂} π γ γs ⤆ P -∗
      ((¿[e @ prepost_handler.{q,u,b,s,t,e₁,e₂} π γ γs]~> Γ_prepost_in.{q,u,b,s,t,e₁,e₂} π a x) -∗ P) -∗
      prepost_recv_switch.{q,u,b,s,t,e₁,e₂} π γ γs a x e := by
  unfold prepost_recv_switch
  iintro hs h
  iexists P
  iframe

@[rocq_alias dimsum.core.iris.combinators.prepost_waiting_src_intro]
theorem prepost_waiting_src_intro (π : DSHandler GF true Src (prepost_trans i o m))
    (a : S) (x : UPred M) :
    ⊢ (∃ e, |~[(¿e) @ π]~>
        ∃ c, sat_closed γs c x ∗
          ∀ r y x', ⌜pp_to_ex (i e a) (fun r' y' => r' = r ∧ y' = y)⌝ -∗
            ⌈{sat (GF := GF) γs}⌉ -∗ ⌈bif c then iprop(x ∗ y) else y @ᵂ sat (GF := GF) γs⌉ -∗
            ⌈x' @ᵂ sat (GF := GF) γs⌉ -∗
            |~[- @ π]~> prepost_recv_switch.{q,u,b,s,t,e₁,e₂} π γ γs r.2 x' r.1) -∗
      prepost_waiting.{q,u,b,s,t,e₁,e₂} π γ a x := by
  unfold prepost_waiting
  iintro ⟨%e,h⟩ %σ hv hp
  iapply sim_gen_prepost_Outside.{q,u,b,s,t,e₁,e₂} a σ (uPred_shrink x)
  simp only [ts_all_ex,ts_ord_later]
  iexists e
  imod mstate_var_split π.ds_handler_name ((SMFilter,σ),((PPRecv1 e,a),uPred_shrink x))
    $$ hp with ⟨hp,hp'⟩
  imodintro
  iapply switch_mod_elim $$ hp h
  iintro %w hw ⟨%c,hc,h⟩
  icases mstate_var_merge _ $$ hw hp' with ⟨%hw,hp⟩
  subst w
  iapply sim_src_prepost_Recv1.{q,u,b,s,t,e₁,e₂} a σ x π e γs c
  isplitl [hc]
  · iexact hc
  iintro %r %y %x' %he ht hy hx
  ihave h := h $$ %r %y %x' %he ht hy hx
  imod mstate_var_split π.ds_handler_name ((SMProgRecv (Incoming,r.1),σ),((PPInside,r.2),uPred_shrink x'))
    $$ hp with ⟨hp,hp'⟩
  imodintro
  iapply switch_mod_elim $$ hp h
  unfold prepost_recv_switch
  iintro %w hw ⟨%P,hs,h⟩
  icases mstate_var_merge _ $$ hw hp' with ⟨%hw,hp⟩
  subst w
  iapply sim_gen_prepost_handler_recv.{q,u,b,s,t,e₁,e₂} π γ (Incoming,r.1) r.2 x' σ γs $$ hp
  iintro hp
  iapply sim_suspended_elim _ _ σ $$ [hv] hs
  · simp only [prepost_name]
    iexact hv
  iapply h
  iapply switch_recv_intro_src
  iapply switch_mod_intro
  iintro %z hv hs
  simp only [prepost_handle,prepost_name]
  iintro %oe %a' %y' hp'
  icases mstate_var_merge _ $$ hp hp' with ⟨%hσ,hp⟩
  cases oe with
  | none => cases hσ
  | some e' =>
    obtain ⟨hd,hp⟩ := Prod.mk.inj hσ
    have he := SeqMapCase.SMProgRecv.inj (Prod.mk.inj hd).1
    subst e'
    obtain ⟨ha,heq⟩ := Prod.mk.inj hp
    have ha' := (Prod.mk.inj ha).2
    subst a'
    have heq' := (uPred_shrink_inj M).inj _ _ heq
    subst y'
    simp only [prepost_recvP,ds_handler_lift,ts_wand_star]
    isplit
    · ipureintro
      trivial
    iapply ds_handler_continue
    iapply sim_gen_prepost_handler_run.{q,u,b,s,t,e₁,e₂} π γ r.2 x' z γs $$ hp
    iintro hp
    iapply sim_suspended_elim _ _ z $$ [hv] hs hp
    simp only [prepost_name]
    iexact hv

@[rocq_alias dimsum.core.iris.combinators.sim_src_prepost_out]
theorem sim_src_prepost_out (e : EV₁) (π : DSHandler GF true Src (prepost_trans i o m))
    (x : UPred M) (a : S) :
    ⊢ Γ_prepost_in.{q,u,b,s,t,e₁,e₂} π a x -∗
      (∃ r y, ⌜pp_to_ex (o e a) (fun r' y' => r' = r ∧ y' = y)⌝ ∗
        |==> (⌈{sat (GF := GF) γs}⌉ ∗ ⌈x ∗ y @ᵂ sat (GF := GF) γs⌉ ∗
          ∀ x', sat_closed γs false x' -∗
            |~[(¡r.1) @ π]~> prepost_waiting.{q,u,b,s,t,e₁,e₂} π γ r.2 x')) -∗
      |~[(¡e) @ prepost_handler.{q,u,b,s,t,e₁,e₂} π γ γs] := by
  iintro hp ⟨%r,%y,%he,h⟩
  iapply switch_end_intro
  iintro %σ hv
  simp only [prepost_handle,prepost_name]
  iintro %oe %a' %y' hp'
  unfold Γ_prepost_in
  icases mstate_var_merge _ $$ hp hp' with ⟨%hσ,hp⟩
  cases oe with
  | some _ => cases hσ
  | none =>
    obtain ⟨ha,heq⟩ := Prod.mk.inj (Prod.mk.inj hσ).2
    have ha' := (Prod.mk.inj ha).2
    subst a'
    have heq' := (uPred_shrink_inj M).inj _ _ heq
    subst y'
    simp only [prepost_runP,ds_handler_lift]
    isplit
    · ipureintro
      trivial
    iexists r,y
    isplit
    · ipureintro
      exact he
    imod h with ⟨ht,hy,h⟩
    imodintro
    iframe ht hy
    iintro %x' hc
    ihave h := h $$ %x' hc
    imod mstate_var_split π.ds_handler_name ((SMFilter,σ),((PPOutside,r.2),uPred_shrink x'))
      $$ hp with ⟨hp,hp'⟩
    imodintro
    iapply switch_mod_elim $$ hp h
    iintro %w hw h
    icases mstate_var_merge _ $$ hw hp' with ⟨%hw,hp⟩
    subst w
    unfold prepost_waiting
    iapply h $$ %σ hv hp

end waiting

end DimSum
