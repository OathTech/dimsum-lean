/-
DimSum, dimsum_examples/rec_heap_bij_vertical2.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Examples.RecHeapBij2
import DimSum.Iris.WeakEmbed
import DimSum.Iris.Sat
public import DimSum.Stdpp.Difference
import DimSum.Iris.Adapter.BigOp

/-! Composing Rec heap wrappers through an intermediate heap. -/

@[expose] public section

noncomputable section
namespace DimSum.Examples

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS
local stepindex Nat
attribute [local instance] default_rec_label_params
universe v s

local notation "F" => (fun (inj : GMap Prov Loc) (X : GSet Prov) =>
  (fresh_map (FiniteMap.dom_set inj : GSet Prov) X : GMap Prov Prov))

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_combine]
def rhbv_combine (inja injb : GMap Prov Loc) : GMap Prov Loc :=
  PartialMap.filterMap (fun l => (inja !! l.1).map (fun li => li +ₗ l.2)) injb

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_core_b]
def rhbv_core_b (inja injb : GMap Prov Loc) : GMap Prov Loc :=
  PartialMap.filter (fun _ l => (inja !! l.1).isSome) injb

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_core_a]
def rhbv_core_a (inja injb : GMap Prov Loc) : GMap Prov Loc :=
  PartialMap.filter (fun p _ =>
    decide (p ∈ (FiniteSet.map Prod.fst (map_img injb : GSet Loc) : GSet Prov))) inja

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_proj_b]
def rhbv_proj_b (inj _inja injb : GMap Prov Loc) (X : GSet Prov) : GMap Prov Loc :=
  injb ∪ₘ PartialMap.map (fun p => (p,0)) (F inj X)

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_proj_a]
def rhbv_proj_a (inj inja injb : GMap Prov Loc) (X : GSet Prov) : GMap Prov Loc :=
  inja ∪ₘ FiniteMap.kmap (fun p => (F inj X) !!! p) (PartialMap.difference inj injb)

section Residual
variable {GF : BundledGFunctors.{v,v,v}} [SatG GF heap_bijUR]
local bi (IProp GF)

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_residual]
def rhbv_residual (γa γb : SatName heap_bijUR) (l : Loc) : IProp GF :=
  iprop(∃ b, ⌜l.2 = 0⌝ ∗ ⌈l.1 ↦∗hi b @ᵂ sat γb⌉ ∗ ⌈l.1 ↦∗hs b @ᵂ sat γa⌉)

end Residual

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_combine_lookup_Some]
theorem rhbv_combine_lookup_Some (inja injb : GMap Prov Loc) (ps : Prov) (li₀ : Loc) :
    rhbv_combine inja injb !! ps = some li₀ ↔
      ∃ l li', injb !! ps = some l ∧ inja !! l.1 = some li' ∧ li₀ = li' +ₗ l.2 := by
  rw [rhbv_combine,get?_filterMap,Option.bind_eq_some_iff]
  simp only [Option.map_eq_some_iff]
  grind

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_core_b_lookup_Some]
theorem rhbv_core_b_lookup_Some (inja injb : GMap Prov Loc) (p : Prov) (l : Loc) :
    rhbv_core_b inja injb !! p = some l ↔ injb !! p = some l ∧ (inja !! l.1).isSome :=
  map_lookup_filter_Some _ _ _ _

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_core_b_lookup_None]
theorem rhbv_core_b_lookup_None (inja injb : GMap Prov Loc) (p : Prov) :
    rhbv_core_b inja injb !! p = none ↔ ∀ l, injb !! p = some l → inja !! l.1 = none := by
  constructor
  · intro h l hl
    apply Classical.byContradiction
    intro hn
    have h' := (rhbv_core_b_lookup_Some inja injb p l).mpr ⟨hl,Option.ne_none_iff_isSome.mp hn⟩
    rw [h] at h'
    cases h'
  intro h
  cases he : rhbv_core_b inja injb !! p with
  | none => rfl
  | some l =>
    obtain ⟨hl,hh⟩ := (rhbv_core_b_lookup_Some _ _ _ _).mp he
    rw [h l hl] at hh
    cases hh

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_core_a_lookup_Some]
theorem rhbv_core_a_lookup_Some (inja injb : GMap Prov Loc) (p : Prov) (l : Loc) :
    rhbv_core_a inja injb !! p = some l ↔
      inja !! p = some l ∧ ∃ ps lm, injb !! ps = some lm ∧ lm.1 = p := by
  simp only [rhbv_core_a,map_lookup_filter_Some,decide_eq_true_eq,FiniteSet.mem_map,elem_of_map_img]
  grind

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_proj_b_lookup_Some]
theorem rhbv_proj_b_lookup_Some (inj inja injb : GMap Prov Loc) (X : GSet Prov) (p : Prov) (l : Loc) :
    rhbv_proj_b inj inja injb X !! p = some l ↔
      injb !! p = some l ∨ injb !! p = none ∧ F inj X !! p = some l.1 ∧ l.2 = 0 := by
  rw [rhbv_proj_b,lookup_union_Some_raw,get?_map,Option.map_eq_some_iff]
  cases l
  simp only [Prod.mk.injEq]
  grind

private theorem freshMiddleDefined (inj : GMap Prov Loc) (X : GSet Prov) (p : Prov)
    (hp : (inj !! p).isSome) : F inj X !! p = some ((F inj X) !!! p) :=
  lookup_lookup_total _ _ ((fresh_map_lookup_is_Some _ _ _).mpr (mem_dom_set.mpr hp))

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_proj_a_lookup_Some]
theorem rhbv_proj_a_lookup_Some (inj inja injb : GMap Prov Loc) (X : GSet Prov) (p : Prov) (l : Loc) :
    rhbv_proj_a inj inja injb X !! p = some l ↔
      inja !! p = some l ∨ inja !! p = none ∧
      ∃ ps, inj !! ps = some l ∧ injb !! ps = none ∧ F inj X !! ps = some p := by
  have hf (i : Prov) (hi : (PartialMap.difference inj injb !! i).isSome) :
      F inj X !! i = some ((F inj X) !!! i) := by
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hi
    cases he : F inj X !! i with
    | some x => rw [lookup_total_correct _ _ _ he]
    | none =>
      have hn := (fresh_map_lookup_None _ _ _).mp he
      exact (hn (mem_dom_set.mpr (Option.isSome_of_eq_some ((lookup_difference_Some _ _ _ _).mp hv).1))).elim
  rw [rhbv_proj_a,lookup_union_Some_raw,lookup_kmap_Some_strong]
  · simp only [lookup_difference_Some]
    refine _root_.or_congr Iff.rfl (_root_.and_congr Iff.rfl ?_)
    constructor
    · rintro ⟨i,rfl,hi,hb⟩
      exact ⟨i,hi,hb,freshMiddleDefined _ _ _ (Option.isSome_of_eq_some hi)⟩
    rintro ⟨i,hi,hb,h⟩
    exact ⟨i,(lookup_total_correct _ _ _ h).symm,hi,hb⟩
  intro i j hi hj he
  apply fresh_map_bij _ _ i j _ (hf i hi)
  rw [he]
  exact hf j hj

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_combine_subseteq]
theorem rhbv_combine_subseteq (inja injb inja' injb' : GMap Prov Loc)
    (ha : submap inja inja') (hb : submap injb injb') :
    submap (rhbv_combine inja injb) (rhbv_combine inja' injb') := by
  intro p li h
  obtain ⟨l,l',h₁,h₂,rfl⟩ := (rhbv_combine_lookup_Some _ _ _ _).mp h
  exact (rhbv_combine_lookup_Some _ _ _ _).mpr ⟨l,l',hb _ _ h₁,ha _ _ h₂,rfl⟩

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_core_a_subseteq]
theorem rhbv_core_a_subseteq (inja injb : GMap Prov Loc) : submap (rhbv_core_a inja injb) inja :=
  fun _ _ h => ((rhbv_core_a_lookup_Some _ _ _ _).mp h).1

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_core_b_subseteq]
theorem rhbv_core_b_subseteq (inja injb : GMap Prov Loc) : submap (rhbv_core_b inja injb) injb :=
  fun _ _ h => ((rhbv_core_b_lookup_Some _ _ _ _).mp h).1

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_proj_a_subseteq]
theorem rhbv_proj_a_subseteq (inj inja injb : GMap Prov Loc) (X : GSet Prov) :
    submap inja (rhbv_proj_a inj inja injb X) :=
  map_union_subseteq_l _ _

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_proj_b_subseteq]
theorem rhbv_proj_b_subseteq (inj inja injb : GMap Prov Loc) (X : GSet Prov) :
    submap injb (rhbv_proj_b inj inja injb X) :=
  map_union_subseteq_l _ _

private theorem freshMiddleOutside (inj inja : GMap Prov Loc) (X : GSet Prov) (p q : Prov)
    (ha : (FiniteMap.dom_set inja : GSet Prov) ⊆ X)
    (hf : F inj X !! p = some q) : inja !! q = none := by
  exploit @fresh_map_lookup_Some
  · exact hf
  rintro ⟨_,hq⟩
  cases he : inja !! q with
  | none => rfl
  | some l => exact (hq (ha _ (mem_dom_set.mpr (Option.isSome_of_eq_some he)))).elim

private theorem usedMiddle (injb : GMap Prov Loc) (X : GSet Prov) (p : Prov) (l : Loc)
    (hb : (map_img (PartialMap.map Prod.fst injb) : GSet Prov) ⊆ X)
    (h : injb !! p = some l) : l.1 ∈ X := by
  apply hb
  rw [elem_of_map_img]
  exact ⟨p,by rw [get?_map,h]; rfl⟩

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_combine_proj]
theorem rhbv_combine_proj (inj inja injb : GMap Prov Loc) (X : GSet Prov)
    (hsub : submap (rhbv_combine inja injb) inj)
    (hd : inj ##ₘ PartialMap.difference injb (rhbv_core_b inja injb))
    (ha : (FiniteMap.dom_set inja : GSet Prov) ⊆ X)
    (hb : (map_img (PartialMap.map Prod.fst injb) : GSet Prov) ⊆ X) :
    inj = rhbv_combine (rhbv_proj_a inj inja injb X) (rhbv_proj_b inj inja injb X) := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro p
  apply Option.ext
  intro li
  rw [rhbv_combine_lookup_Some]
  simp only [rhbv_proj_a_lookup_Some,rhbv_proj_b_lookup_Some]
  constructor
  · intro h
    have hp := Option.isSome_of_eq_some h
    have he : PartialMap.difference injb (rhbv_core_b inja injb) !! p = none := by
      cases he : PartialMap.difference injb (rhbv_core_b inja injb) !! p with
      | none => rfl
      | some _ => exact (hd p ⟨hp,Option.isSome_of_eq_some he⟩).elim
    rcases (lookup_difference_None _ _ _).mp he with hn|hc
    · have hf := freshMiddleDefined inj X p hp
      exact ⟨(_,0),li,.inr ⟨hn,hf,rfl⟩,
        .inr ⟨freshMiddleOutside _ _ _ _ _ ha hf,p,h,hn,hf⟩,(offset_loc_0 li).symm⟩
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp hc
    obtain ⟨hb',hl'⟩ := (rhbv_core_b_lookup_Some _ _ _ _).mp hl
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hl'
    have hu := hsub p _ ((rhbv_combine_lookup_Some _ _ _ (v +ₗ l.2)).mpr ⟨l,v,hb',hv,rfl⟩)
    exact ⟨l,v,.inl hb',.inl hv,Option.some.inj (h.symm.trans hu)⟩
  rintro ⟨l,v,hb',ha',rfl⟩
  rcases hb' with h|⟨_,hf,hz⟩ <;> rcases ha' with h'|⟨_,ps,hv,_,hf'⟩
  · exact hsub p _ ((rhbv_combine_lookup_Some _ _ _ _).mpr ⟨l,v,h,h',rfl⟩)
  · exact ((fresh_map_lookup_Some _ _ _ _ hf').2 (usedMiddle _ _ _ _ hb h)).elim
  · rw [freshMiddleOutside _ _ _ _ _ ha hf] at h'
    cases h'
  have he := fresh_map_bij _ _ _ _ _ hf hf'
  rw [he,hz,offset_loc_0]
  exact hv

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_core_a_proj_subseteq]
theorem rhbv_core_a_proj_subseteq (inja injb inj : GMap Prov Loc) (X : GSet Prov) :
    submap (rhbv_core_a inja injb)
      (rhbv_core_a (rhbv_proj_a inj inja injb X) (rhbv_proj_b inj inja injb X)) := by
  intro p l h
  obtain ⟨ha,ps,lm,hb,he⟩ := (rhbv_core_a_lookup_Some _ _ _ _).mp h
  exact (rhbv_core_a_lookup_Some _ _ _ _).mpr
    ⟨(rhbv_proj_a_lookup_Some _ _ _ _ _ _).mpr (.inl ha),ps,lm,
     (rhbv_proj_b_lookup_Some _ _ _ _ _ _).mpr (.inl hb),he⟩

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_core_b_proj_subseteq]
theorem rhbv_core_b_proj_subseteq (inja injb inj : GMap Prov Loc) (X : GSet Prov) :
    submap (rhbv_core_b inja injb)
      (rhbv_core_b (rhbv_proj_a inj inja injb X) (rhbv_proj_b inj inja injb X)) := by
  intro p l h
  obtain ⟨hb,ha⟩ := (rhbv_core_b_lookup_Some _ _ _ _).mp h
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ha
  exact (rhbv_core_b_lookup_Some _ _ _ _).mpr
    ⟨(rhbv_proj_b_lookup_Some _ _ _ _ _ _).mpr (.inl hb),
     Option.isSome_of_eq_some ((rhbv_proj_a_lookup_Some _ _ _ _ _ _).mpr (.inl hv))⟩

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_recombine_a]
theorem rhbv_recombine_a (inja injb inja' injb' inj' : GMap Prov Loc) (X : GSet Prov)
    (ha : inja' = rhbv_proj_a inj' inja injb X) (hb : injb' = rhbv_proj_b inj' inja injb X) :
    PartialMap.difference inja (rhbv_core_a inja injb) ∪ₘ rhbv_core_a inja' injb' = inja' := by
  subst inja' injb'
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro pm
  apply Option.ext
  intro li
  rw [lookup_union_Some_raw,lookup_difference_Some,lookup_difference_None]
  constructor
  · rintro (⟨h,_⟩|⟨_,h⟩)
    · exact rhbv_proj_a_subseteq _ _ _ _ _ _ h
    exact rhbv_core_a_subseteq _ _ _ _ h
  intro h
  rcases (rhbv_proj_a_lookup_Some _ _ _ _ _ _).mp h with hi|⟨hn,ps,_,hb,hf⟩
  · cases hc : rhbv_core_a inja injb !! pm with
    | none => exact .inl ⟨hi,rfl⟩
    | some l =>
      have he := Option.some.inj (hi.symm.trans (rhbv_core_a_subseteq _ _ _ _ hc))
      subst l
      exact .inr ⟨.inr rfl,rhbv_core_a_proj_subseteq _ _ _ _ _ _ hc⟩
  exact .inr ⟨.inl hn,(rhbv_core_a_lookup_Some _ _ _ _).mpr
    ⟨h,ps,(pm,0),(rhbv_proj_b_lookup_Some _ _ _ _ _ _).mpr (.inr ⟨hb,hf,rfl⟩),rfl⟩⟩

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_recombine_b]
theorem rhbv_recombine_b (inja injb inja' injb' inj' : GMap Prov Loc) (X : GSet Prov)
    (ha : inja' = rhbv_proj_a inj' inja injb X) (hb : injb' = rhbv_proj_b inj' inja injb X)
    (hx : (FiniteMap.dom_set inja : GSet Prov) ⊆ X) :
    PartialMap.difference injb (rhbv_core_b inja injb) ∪ₘ rhbv_core_b inja' injb' = injb' := by
  subst inja' injb'
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro ps
  apply Option.ext
  intro lm
  rw [lookup_union_Some_raw,lookup_difference_Some,lookup_difference_None,
    rhbv_core_b_lookup_None,rhbv_core_b_lookup_Some]
  constructor
  · rintro (⟨h,_⟩|⟨_,h,_⟩)
    · exact rhbv_proj_b_subseteq _ _ _ _ _ _ h
    exact h
  intro h
  rcases (rhbv_proj_b_lookup_Some _ _ _ _ _ _).mp h with hi|⟨hn,hf,_⟩
  · cases he : inja !! lm.1 with
    | some l =>
      have hc := (rhbv_core_b_lookup_Some _ _ _ _).mpr ⟨hi,Option.isSome_of_eq_some he⟩
      exact .inr ⟨.inr (Option.isSome_of_eq_some hc),h,
        Option.isSome_of_eq_some (rhbv_proj_a_subseteq _ _ _ _ _ _ he)⟩
    | none =>
      refine .inl ⟨hi,?_⟩
      intro v hv
      obtain rfl := Option.some.inj (hi.symm.trans hv)
      exact he
  exploit @fresh_map_lookup_Some
  · exact hf
  rintro ⟨hps,_⟩
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (mem_dom_set.mp hps)
  exact .inr ⟨.inl hn,h,Option.isSome_of_eq_some
    ((rhbv_proj_a_lookup_Some _ _ _ _ _ _).mpr
      (.inr ⟨freshMiddleOutside _ _ _ _ _ hx hf,ps,hv,hn,hf⟩))⟩

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_combine_to_b]
theorem rhbv_combine_to_b (inja injb : GMap Prov Loc) :
    rhbv_combine inja injb = PartialMap.map (fun l => (inja !!! l.1) +ₗ l.2) (rhbv_core_b inja injb) := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro p
  apply Option.ext
  intro li
  rw [rhbv_combine_lookup_Some,get?_map,Option.map_eq_some_iff]
  simp only [rhbv_core_b_lookup_Some]
  constructor
  · rintro ⟨l,v,hb,ha,rfl⟩
    exact ⟨l,⟨hb,Option.isSome_of_eq_some ha⟩,by rw [lookup_total_correct _ _ _ ha]⟩
  rintro ⟨l,⟨hb,ha⟩,rfl⟩
  exact ⟨l,_,hb,lookup_lookup_total _ _ ha,rfl⟩

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_core_b_proj_fresh]
theorem rhbv_core_b_proj_fresh (inj inja injb : GMap Prov Loc) (X : GSet Prov) (p : Prov) (l : Loc)
    (hx : (map_img (PartialMap.map Prod.fst injb) : GSet Prov) ⊆ X)
    (h : PartialMap.difference
      (rhbv_core_b (rhbv_proj_a inj inja injb X) (rhbv_proj_b inj inja injb X))
      (rhbv_core_b inja injb) !! p = some l) :
    F inj X !! p = some l.1 ∧ l.2 = 0 := by
  rw [lookup_difference_Some,rhbv_core_b_lookup_Some,rhbv_proj_b_lookup_Some,
    rhbv_core_b_lookup_None] at h
  obtain ⟨⟨hb,ha⟩,hn⟩ := h
  rcases hb with hb|⟨_,hf,hz⟩
  · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ha
    rcases (rhbv_proj_a_lookup_Some _ _ _ _ _ _).mp hv with hi|⟨_,_,_,_,hf⟩
    · rw [hn _ hb] at hi
      cases hi
    exact ((fresh_map_lookup_Some _ _ _ _ hf).2 (usedMiddle _ _ _ _ hx hb)).elim
  exact ⟨hf,hz⟩

section Vertical

variable {GF : BundledGFunctors.{v,v,v}} [SatG GF heap_bijUR]
local bi (IProp GF)

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_combine_val]
theorem rhbv_combine_val (inja injb : GMap Prov Loc) (γa γb γ : SatName heap_bijUR)
    (vi vm vs : RecVal) :
    ⊢ ⌈heap_bij_shared_auth inja @ᵂ sat γa⌉ -∗
      ⌈heap_bij_shared_auth injb @ᵂ sat γb⌉ -∗
      ⌈[∗map] p ↦ li ∈ rhbv_combine inja injb, heap_bij_shared p li @ᵂ sat γ⌉ -∗
      ⌈val_in_bij vi vm @ᵂ sat γa⌉ -∗ ⌈val_in_bij vm vs @ᵂ sat γb⌉ -∗
      ⌈val_in_bij vi vs @ᵂ sat γ⌉ := by
  iintro ha hb hc hu hv
  cases vi <;> cases vm <;> simp only [val_in_bij,(weak_embed_pure _ _).to_eq]
  all_goals try (icases hu with %he; contradiction)
  all_goals cases vs <;> simp only [(weak_embed_pure _ _).to_eq]
  all_goals try (icases hv with %he; contradiction)
  case ValNum.ValNum.ValNum | ValBool.ValBool.ValBool | ValFn.ValFn.ValFn =>
    icases hu with %hi
    icases hv with %hs
    ipureintro
    exact hi.trans hs
  rename_i li ti lm tm ls ts
  unfold loc_in_bij
  icases hu with ⟨%a,%hi,hu⟩
  icases hv with ⟨%b,%hm,hv⟩
  subst li lm
  ihave %he := heap_bij_shared_lookup _ _ _ $$ ha hu
  ihave %hf := heap_bij_shared_lookup _ _ _ $$ hb hv
  have hg := (rhbv_combine_lookup_Some inja injb ls.1 (a +ₗ b.2)).mpr ⟨b,a,hf,he,rfl⟩
  ihave hg := bigSepM_lookup (PROP := UPred heap_bijUR) (Φ := heap_bij_shared) hg $$ hc
  rw [(weak_embed_exist (sat γ) _ _).to_eq]
  iexists (a +ₗ b.2)
  iframe hg
  ipureintro
  rw [offset_loc_assoc]
  rfl

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_combine_val_list]
theorem rhbv_combine_val_list (inja injb : GMap Prov Loc) (γa γb γ : SatName heap_bijUR)
    (vi vm vs : List RecVal) :
    ⊢ ⌈heap_bij_shared_auth inja @ᵂ sat γa⌉ -∗
      ⌈heap_bij_shared_auth injb @ᵂ sat γb⌉ -∗
      ⌈[∗map] p ↦ li ∈ rhbv_combine inja injb, heap_bij_shared p li @ᵂ sat γ⌉ -∗
      ⌈[∗list] _k ↦ x;y ∈ vi;vm, val_in_bij x y @ᵂ sat γa⌉ -∗
      ⌈[∗list] _k ↦ x;y ∈ vm;vs, val_in_bij x y @ᵂ sat γb⌉ -∗
      ⌈[∗list] _k ↦ x;y ∈ vi;vs, val_in_bij x y @ᵂ sat γ⌉ := by
  iintro ha hb hc hi hs
  iinduction vm generalizing %vi %vs ha hb hc hi hs with
  | nil =>
    ihave %hi := weak_embed_mono (sat γa) bigSepL2_nil_inv_right $$ hi
    ihave %hs := weak_embed_mono (sat γb) bigSepL2_nil_inv_left $$ hs
    subst vi vs
    rw [bigSepL2_nil.to_eq]
    itrivial
  | cons m ms ih =>
    icases weak_embed_mono (sat γb) bigSepL2_cons_inv_left.mp $$ hs with ⟨%w,%ws,%hw,hv,hs⟩
    icases weak_embed_mono (sat γa) bigSepL2_cons_inv_right.mp $$ hi with ⟨%u,%us,%hu,hu',hi⟩
    subst vi vs
    ihave #h := rhbv_combine_val _ _ _ _ _ u m w $$ ha hb hc hu' hv
    rw [bigSepL2_cons.to_eq]
    isplit
    · iexact h
    iapply ih $$ %us %ws ha hb hc hi hs

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_combine_val_map]
theorem rhbv_combine_val_map {K M} [LawfulFiniteMap M K]
    (inja injb : GMap Prov Loc) (γa γb γ : SatName heap_bijUR)
    (vi vm vs : M RecVal) :
    ⊢ ⌈heap_bij_shared_auth inja @ᵂ sat γa⌉ -∗
      ⌈heap_bij_shared_auth injb @ᵂ sat γb⌉ -∗
      ⌈[∗map] p ↦ li ∈ rhbv_combine inja injb, heap_bij_shared p li @ᵂ sat γ⌉ -∗
      ⌈[∗map] _k ↦ x;y ∈ vi;vm, val_in_bij x y @ᵂ sat γa⌉ -∗
      ⌈[∗map] _k ↦ x;y ∈ vm;vs, val_in_bij x y @ᵂ sat γb⌉ -∗
      ⌈[∗map] _k ↦ x;y ∈ vi;vs, val_in_bij x y @ᵂ sat γ⌉ := by
  classical
  iintro ha hb hc hi hs
  iinduction vm using LawfulFiniteMap.induction_on generalizing %vi %vs ha hb hc hi hs with
  | hemp =>
    ihave %hi := weak_embed_mono (sat γa) (bigSepM2_empty_left _ _) $$ hi
    ihave %hs := weak_embed_mono (sat γb) (bigSepM2_empty_right _ _) $$ hs
    subst vi vs
    rw [(bigSepM2_empty _).to_eq]
    itrivial
  | hins k m ms hk ih =>
    have hm : (<[k := m]>ms) !! k = some m := get?_insert_eq rfl
    icases weak_embed_mono (sat γb) (bigSepM2_delete_left hm).mp $$ hs with ⟨%w,%hw,hv,hs⟩
    icases weak_embed_mono (sat γa) (bigSepM2_delete_right hm).mp $$ hi with ⟨%u,%hu,hu',hi⟩
    simp only [delete_insert_cancel hk]
    ihave #h := rhbv_combine_val _ _ _ _ _ u m w $$ ha hb hc hu' hv
    rw [(bigSepM2_delete hu hw).to_eq]
    isplit
    · iexact h
    iapply ih $$ %(delete vi k) %(delete vs k) ha hb hc hi hs

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_split_val]
theorem rhbv_split_val (inja injb : GMap Prov Loc) (γa γb γ : SatName heap_bijUR)
    (vi vs : RecVal) :
    ⊢ ⌈[∗map] p ↦ li ∈ inja, heap_bij_shared p li @ᵂ sat γa⌉ -∗
      ⌈[∗map] p ↦ li ∈ injb, heap_bij_shared p li @ᵂ sat γb⌉ -∗
      ⌈heap_bij_shared_auth (rhbv_combine inja injb) @ᵂ sat γ⌉ -∗
      ⌈val_in_bij vi vs @ᵂ sat γ⌉ -∗
      ∃ vm, ⌈val_in_bij vi vm @ᵂ sat γa⌉ ∗ ⌈val_in_bij vm vs @ᵂ sat γb⌉ := by
  iintro ha hb hc hv
  cases vi <;> cases vs <;> simp only [val_in_bij,(weak_embed_pure _ _).to_eq]
  all_goals try (icases hv with %he; contradiction)
  case ValNum.ValNum i j =>
    icases hv with %he
    iexists (ValNum j)
    simp only
    isplit <;> ipureintro <;> first | exact he | trivial
  case ValBool.ValBool i j =>
    icases hv with %he
    iexists (ValBool j)
    simp only
    isplit <;> ipureintro <;> first | exact he | trivial
  case ValFn.ValFn i j =>
    icases hv with %he
    iexists (ValFn j)
    simp only
    isplit <;> ipureintro <;> first | exact he | trivial
  rename_i li ti ls ts
  unfold loc_in_bij
  icases hv with ⟨%l,%he,hv⟩
  ihave %hl := heap_bij_shared_lookup _ _ _ $$ hc hv
  obtain ⟨lm,a,hb',ha',rfl⟩ := (rhbv_combine_lookup_Some _ _ _ _).mp hl
  subst li
  ihave hu := bigSepM_lookup (PROP := UPred heap_bijUR) (Φ := heap_bij_shared) ha' $$ ha
  ihave hw := bigSepM_lookup (PROP := UPred heap_bijUR) (Φ := heap_bij_shared) hb' $$ hb
  iexists (ValLoc (lm +ₗ ls.2) ())
  isplitl [hu]
  · iexists a
    rw [show (lm +ₗ ls.2).1 = lm.1 from rfl]
    iframe hu
    ipureintro
    rw [offset_loc_assoc]
    rfl
  iexists lm
  iframe hw
  ipureintro
  rfl

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_split_val_list]
theorem rhbv_split_val_list (inja injb : GMap Prov Loc) (γa γb γ : SatName heap_bijUR)
    (vi vs : List RecVal) :
    ⊢ ⌈[∗map] p ↦ li ∈ inja, heap_bij_shared p li @ᵂ sat γa⌉ -∗
      ⌈[∗map] p ↦ li ∈ injb, heap_bij_shared p li @ᵂ sat γb⌉ -∗
      ⌈heap_bij_shared_auth (rhbv_combine inja injb) @ᵂ sat γ⌉ -∗
      ⌈[∗list] _k ↦ x;y ∈ vi;vs, val_in_bij x y @ᵂ sat γ⌉ -∗
      ∃ vm : List RecVal, ⌈[∗list] _k ↦ x;y ∈ vi;vm, val_in_bij x y @ᵂ sat γa⌉ ∗
        ⌈[∗list] _k ↦ x;y ∈ vm;vs, val_in_bij x y @ᵂ sat γb⌉ := by
  iintro ha hb hc hv
  iinduction vi generalizing %vs ha hb hc hv with
  | nil =>
    ihave %hs := weak_embed_mono (sat γ) bigSepL2_nil_inv_left $$ hv
    subst vs
    iexists ([] : List RecVal)
    simp only [bigSepL2_nil.to_eq]
    isplit <;> itrivial
  | cons i is' ih =>
    icases weak_embed_mono (sat γ) bigSepL2_cons_inv_left.mp $$ hv with ⟨%w,%ws,%hw,hv,hs⟩
    subst vs
    ihave ⟨%m,#hu,#hw⟩ := rhbv_split_val _ _ _ _ _ i w $$ ha hb hc hv
    ihave ⟨%ms,#hi,#hs⟩ := ih $$ %ws ha hb hc hs
    iexists (m::ms)
    simp only [bigSepL2_cons.to_eq]
    isplit
    · isplit
      · iexact hu
      iexact hi
    isplit
    · iexact hw
    iexact hs

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_split_val_map]
theorem rhbv_split_val_map {K M} [LawfulFiniteMap M K]
    (inja injb : GMap Prov Loc) (γa γb γ : SatName heap_bijUR)
    (vi vs : M RecVal) :
    ⊢ ⌈[∗map] p ↦ li ∈ inja, heap_bij_shared p li @ᵂ sat γa⌉ -∗
      ⌈[∗map] p ↦ li ∈ injb, heap_bij_shared p li @ᵂ sat γb⌉ -∗
      ⌈heap_bij_shared_auth (rhbv_combine inja injb) @ᵂ sat γ⌉ -∗
      ⌈[∗map] _k ↦ x;y ∈ vi;vs, val_in_bij x y @ᵂ sat γ⌉ -∗
      ∃ vm : M RecVal, ⌈[∗map] _k ↦ x;y ∈ vi;vm, val_in_bij x y @ᵂ sat γa⌉ ∗
        ⌈[∗map] _k ↦ x;y ∈ vm;vs, val_in_bij x y @ᵂ sat γb⌉ := by
  classical
  iintro ha hb hc hv
  iinduction vi using LawfulFiniteMap.induction_on generalizing %vs ha hb hc hv with
  | hemp =>
    ihave %hs := weak_embed_mono (sat γ) (bigSepM2_empty_right _ _) $$ hv
    subst vs
    iexists (∅ : M RecVal)
    simp only [(bigSepM2_empty _).to_eq]
    isplit <;> itrivial
  | hins k i is' hk ih =>
    have hi : (<[k := i]>is') !! k = some i := get?_insert_eq rfl
    icases weak_embed_mono (sat γ) (bigSepM2_delete_left hi).mp $$ hv with ⟨%w,%hw,hv,hs⟩
    simp only [delete_insert_cancel hk]
    ihave ⟨%m,#hu,#hw'⟩ := rhbv_split_val _ _ _ _ _ i w $$ ha hb hc hv
    ihave ⟨%ms,hi,hs⟩ := ih $$ %(delete vs k) ha hb hc hs
    iexists (<[k := m]>ms)
    isplitl [hi]
    · iapply weak_embed_emp_valid_2 (sat γa) _ (bigSepM2_insert_elim (Φ := fun _ => val_in_bij) (i := k)) $$ hu hi
    ihave hres := weak_embed_emp_valid_2 (sat γb) _
      (bigSepM2_insert_elim (Φ := fun _ => val_in_bij) (i := k)) $$ hw' hs
    rw [insert_delete_cancel hw]
    iexact hres

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_alloc_residual]
theorem rhbv_alloc_residual (m : GMap Prov Loc) (hm : HeapState) (γa γb : SatName heap_bijUR)
    (hd : (map_img (PartialMap.map Prod.fst m) : GSet Prov) ## hm.h_provs)
    (hinj : ∀ i j k, PartialMap.map Prod.fst m !! i = some k →
      PartialMap.map Prod.fst m !! j = some k → i = j)
    (hz : ∀ i k, m !! i = some k → k.2 = 0) :
    ⊢ ⌈{sat γa}⌉ -∗ ⌈{sat γb}⌉ -∗
      ⌈heap_bij_inv_s hm @ᵂ sat γa⌉ -∗ ⌈heap_bij_inv_i hm @ᵂ sat γb⌉ ==∗
      ∃ hm', ([∗map] _k ↦ l ∈ m, rhbv_residual γa γb l) ∗
        ⌈{sat γa}⌉ ∗ ⌈{sat γb}⌉ ∗
        ⌈heap_bij_inv_s hm' @ᵂ sat γa⌉ ∗ ⌈heap_bij_inv_i hm' @ᵂ sat γb⌉ := by
  let S := (map_img (PartialMap.map Prod.fst m) : GSet Prov)
  let bs : GMap Prov (GMap Int RecVal) := FiniteMap.ofSet ∅ S
  have hdom : (FiniteMap.dom_set bs : GSet Prov) = S := by
    apply LawfulSet.ext
    intro p
    rw [mem_dom_set]
    unfold bs
    by_cases hp : p ∈ S
    · rw [get?_ofSet_of_mem hp]
      exact iff_of_true rfl hp
    rw [get?_ofSet_of_not_mem hp]
    simp [hp]
  have hdis : (FiniteMap.dom_set bs : GSet Prov) ## hm.h_provs := hdom.symm ▸ hd
  have reindex (O : BiOwn (UPred heap_bijUR) heapUR) (γ : SatName heap_bijUR) :
      ⌈[∗map] p ↦ b ∈ bs, p ↦∗[O] b @ᵂ sat γ⌉ ⊢
        [∗map] _i ↦ l ∈ m, ⌈l.1 ↦∗[O] ∅ @ᵂ sat γ⌉ := by
    unfold bs S
    rw [(bigSepM_ofSet _ _ _).to_eq]
    have h := big_sepS_map_img_1 (S := GSet Prov) (fun p => iprop(p ↦∗[O] ∅))
      (PartialMap.map Prod.fst m) hinj
    rw [IrisAdapter.bigSepM_fmap] at h
    exact (weak_embed_mono (sat γ) h).trans (weak_embed_big_sepM _ _ _).mp
  iintro hta htb ha hb
  iapply weak_embed_bupd_elim (sat γa) $$ hta
  imod heapUR_alloc_blocks own_heap_s bs hm hdis $$ ha with ⟨ha,ha'⟩
  imodintro
  iintro hta
  iapply weak_embed_bupd_elim (sat γb) $$ htb
  imod heapUR_alloc_blocks own_heap_i bs hm hdis $$ hb with ⟨hb,hb'⟩
  imodintro
  iintro htb
  imodintro
  iexists (heap_merge (heap_from_blocks bs) hm)
  iframe hta htb ha hb
  ihave ha := reindex own_heap_s γa $$ ha'
  ihave hb := reindex own_heap_i γb $$ hb'
  ihave hp := (BiEntails.of_eq bigSepM_sep_eq_symm).mp $$ [$ha $hb]
  iapply bigSepM_impl $$ hp
  imodintro
  iintro %k %l %hl ⟨ha,hb⟩
  unfold rhbv_residual
  iexists (∅ : GMap Int RecVal)
  iframe
  ipureintro
  exact hz _ _ hl

end Vertical

section Reindex

variable {PROP : Type _} [BI PROP]
local bi PROP

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.big_sepM_rhbv_core_a_b_1]
theorem big_sepM_rhbv_core_a_b_1 (inja injb : GMap Prov Loc) (Φa Φb : Prov → Loc → PROP) [BIAffine PROP] :
    ⊢ (∀ p₁ p₂ l₁ l₂, ⌜l₁.1 = l₂.1⌝ -∗ Φb p₁ l₁ -∗ Φb p₂ l₂ -∗ False) -∗
      ([∗map] p ↦ l ∈ rhbv_core_a inja injb, Φa p l) -∗
      ([∗map] p ↦ l ∈ rhbv_core_b inja injb, Φb p l) -∗
      ([∗map] p ↦ l ∈ rhbv_core_b inja injb,
        Φb p l ∗ ∃ li, ⌜rhbv_core_a inja injb !! l.1 = some li⌝ ∗ Φa l.1 li) := by
  iintro hf ha hb
  ihave %hinj : ⌜∀ p q (l t : Loc), l.1 = t.1 →
      rhbv_core_b inja injb !! p = some l → rhbv_core_b inja injb !! q = some t → p = q⌝ $$ [hf hb]
  · iintro %p %q %l %t %he %hp %hq
    by_cases hpq : p = q
    · ipureintro
      exact hpq
    icases (bigSepM_delete hp).mp $$ hb with ⟨hl,hb⟩
    ihave ht := bigSepM_lookup (get?_delete_some_iff.mpr ⟨hpq,hq⟩) $$ hb
    ihave %hfalse := hf $$ %p %q %l %t %he hl ht
    exact hfalse.elim
  rw [bigSepM_sep_eq]
  iframe hb
  iapply big_sepM_impl_rel (fun pa _ _ lb => pa = lb.1) Φa _ _ _ ?_ $$ ha
  intro pb lb h
  obtain ⟨hb',ha'⟩ := (rhbv_core_b_lookup_Some _ _ _ _).mp h
  obtain ⟨la,hla⟩ := Option.isSome_iff_exists.mp ha'
  have hc := (rhbv_core_a_lookup_Some inja injb _ _).mpr ⟨hla,pb,lb,hb',rfl⟩
  refine ⟨_,la,rfl,hc,?_,fun q t hq he => hinj pb q lb t he h hq⟩
  iintro h
  iexists la
  iframe
  ipureintro
  exact hc

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.big_sepM_rhbv_core_a_b_2]
theorem big_sepM_rhbv_core_a_b_2 (inja injb : GMap Prov Loc) (Φa Φb : Prov → Loc → PROP) [BIAffine PROP] :
    ([∗map] p ↦ l ∈ rhbv_core_b inja injb,
        Φb p l ∗ ∃ li, ⌜rhbv_core_a inja injb !! l.1 = some li⌝ ∗ Φa l.1 li) ⊢
      ([∗map] p ↦ l ∈ rhbv_core_a inja injb, Φa p l) ∗
      ([∗map] p ↦ l ∈ rhbv_core_b inja injb, Φb p l) := by
  rw [bigSepM_sep_eq]
  iintro ⟨hb,ha⟩
  iframe hb
  iapply big_sepM_impl_rel (fun _ lb pa _ => pa = lb.1) _ Φa _ _ ?_ $$ ha
  intro pa la h
  obtain ⟨ha',pb,lb,hb',rfl⟩ := (rhbv_core_a_lookup_Some _ _ _ _).mp h
  have hc := (rhbv_core_b_lookup_Some inja injb pb lb).mpr ⟨hb',Option.isSome_of_eq_some ha'⟩
  refine ⟨_,_,rfl,hc,?_,fun _ _ _ he => he.symm⟩
  iintro ⟨%l,%hl,ha⟩
  obtain rfl := Option.some.inj (h.symm.trans hl)
  iexact ha

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.big_sepM_rhbv_core_a_b]
theorem big_sepM_rhbv_core_a_b (inja injb : GMap Prov Loc) (Φa Φb : Prov → Loc → PROP) [BIAffine PROP]
    (hf : ∀ p₁ p₂ (l₁ l₂ : Loc), l₁.1 = l₂.1 → ⊢ Φb p₁ l₁ -∗ Φb p₂ l₂ -∗ False) :
    ([∗map] p ↦ l ∈ rhbv_core_a inja injb, Φa p l) ∗
      ([∗map] p ↦ l ∈ rhbv_core_b inja injb, Φb p l) ⊣⊢
      ([∗map] p ↦ l ∈ rhbv_core_b inja injb,
        Φb p l ∗ ∃ li, ⌜rhbv_core_a inja injb !! l.1 = some li⌝ ∗ Φa l.1 li) := by
  refine ⟨?_,big_sepM_rhbv_core_a_b_2 _ _ _ _⟩
  iintro ⟨ha,hb⟩
  iapply big_sepM_rhbv_core_a_b_1 inja injb Φa Φb $$ [] ha hb
  iintro %p %q %l %t %he
  iapply hf p q l t he

end Reindex

section Shared
variable {GF : BundledGFunctors.{v,v,v}} [SatG GF heap_bijUR]
local bi (IProp GF)

private def blockPair (p : Prov) (a : Loc) : UPred heap_bijUR :=
  iprop(∃ (bi bs : GMap Int RecVal), ⌜a.2 = 0⌝ ∗ a.1 ↦∗hi bi ∗ p ↦∗hs bs ∗
    [∗map] _o ↦ vi;vs ∈ bi;bs, val_in_bij vi vs)

private theorem blockPairs (inj : GMap Prov Loc) (γ : SatName heap_bijUR) :
    ⌈heap_in_bij_inv inj [] @ᵂ sat (GF := GF) γ⌉ =
      [∗map] p ↦ a ∈ inj, ⌈blockPair p a @ᵂ sat (GF := GF) γ⌉ := by
  simp only [heap_in_bij_inv,blockPair,List.not_mem_nil,BI.false_or.to_eq,
    (weak_embed_big_sepM _ _ _).to_eq]

private theorem blockPairExcl (γ : SatName heap_bijUR) (p q : Prov) (l t : Loc) (he : l.1 = t.1) :
    ⊢ ⌈blockPair p l @ᵂ sat γ⌉ -∗ ⌈blockPair q t @ᵂ sat γ⌉ -∗ False := by
  unfold blockPair
  iintro ⟨%b,%_,-,hx,-⟩ ⟨%b',%_,-,hy,-⟩
  rw [he]
  ihave %hf := heapUR_block_excl own_heap_i _ _ _ $$ hx hy
  exact hf.elim

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_shared_from_ab]
theorem rhbv_shared_from_ab (inja injb : GMap Prov Loc) (γa γb γ : SatName heap_bijUR) (ha hb hm : HeapState) :
    ⊢ heapUR_trader (sat γ) (sat γa) own_heap_i own_heap_i -∗
      heapUR_trader (sat γ) (sat γb) own_heap_s own_heap_s -∗
      ⌈heap_bij_inv_i ha @ᵂ sat γa⌉ -∗
      ⌈heap_bij_inv_s hm @ᵂ sat γa⌉ -∗
      ⌈heap_bij_inv_i hm @ᵂ sat γb⌉ -∗
      ⌈heap_bij_inv_s hb @ᵂ sat γb⌉ -∗
      ⌈heap_bij_shared_auth inja @ᵂ sat γa⌉ -∗
      ⌈heap_bij_shared_auth injb @ᵂ sat γb⌉ -∗
      ⌈[∗map] p ↦ li ∈ rhbv_combine inja injb, heap_bij_shared p li @ᵂ sat γ⌉ -∗
      ⌈heap_in_bij_inv (rhbv_core_a inja injb) [] @ᵂ sat γa⌉ -∗
      ⌈heap_in_bij_inv (rhbv_core_b inja injb) [] @ᵂ sat γb⌉ ==∗⌈sat γ⌉
      (⌈heap_in_bij_inv (rhbv_combine inja injb) [] @ᵂ sat γ⌉ ∗
      ([∗map] _p ↦ l ∈ rhbv_core_b inja injb, rhbv_residual γa γb l)) ∗
    heapUR_trader (sat γ) (sat γa) own_heap_i own_heap_i ∗
      heapUR_trader (sat γ) (sat γb) own_heap_s own_heap_s ∗
      ⌈heap_bij_inv_i ha @ᵂ sat γa⌉ ∗
      ⌈heap_bij_inv_s hm @ᵂ sat γa⌉ ∗
      ⌈heap_bij_inv_i hm @ᵂ sat γb⌉ ∗
      ⌈heap_bij_inv_s hb @ᵂ sat γb⌉ ∗
      ⌈heap_bij_shared_auth inja @ᵂ sat γa⌉ ∗
      ⌈heap_bij_shared_auth injb @ᵂ sat γb⌉ := by
  iintro hta htb hia hma hmb hsb ha hb #hc hi hs
  simp only [blockPairs]
  ihave hp := big_sepM_rhbv_core_a_b_1 inja injb
    (fun p l => iprop(⌈blockPair p l @ᵂ sat γa⌉))
    (fun p l => iprop(⌈blockPair p l @ᵂ sat γb⌉)) $$ [] hi hs
  · iintro %p %q %l %t %he
    iapply blockPairExcl γb p q l t he
  ieval (simp only [rhbv_combine_to_b,IrisAdapter.bigSepM_fmap,bigSepM_sep_eq_symm])
  iapply big_sepM_impl_weak_bupd_frame (sat γ) _ _ (rhbv_core_b inja injb)
    iprop(heapUR_trader (sat γ) (sat γa) own_heap_i own_heap_i ∗
      heapUR_trader (sat γ) (sat γb) own_heap_s own_heap_s ∗
      ⌈heap_bij_inv_i ha @ᵂ sat γa⌉ ∗
      ⌈heap_bij_inv_s hm @ᵂ sat γa⌉ ∗
      ⌈heap_bij_inv_i hm @ᵂ sat γb⌉ ∗
      ⌈heap_bij_inv_s hb @ᵂ sat γb⌉ ∗
      ⌈heap_bij_shared_auth inja @ᵂ sat γa⌉ ∗
      ⌈heap_bij_shared_auth injb @ᵂ sat γb⌉)
    $$ hp [] [$hta $htb $hia $hma $hmb $hsb $ha $hb]
  iintro !> %p %l %hl ⟨hta,htb,hia,hma,hmb,hsb,ha,hb⟩ ⟨hu,%a,%ha',hv⟩
  obtain ⟨ha',_⟩ := (rhbv_core_a_lookup_Some _ _ _ _).mp ha'
  unfold blockPair
  icases hu with ⟨%bm,%bs,%hz,hbi,hbs,hvb⟩
  icases hv with ⟨%bi,%bn,%hz',hai,has,hva⟩
  imod heapUR_trade_block _ _ _ _ _ _ _ $$ hta hia hai with ⟨hta,hia,hi⟩
  imod heapUR_trade_block _ _ _ _ _ _ _ $$ htb hsb hbs with ⟨htb,hsb,hs⟩
  ihave %h₁ := heapUR_lookup_block own_heap_s _ _ _ _ $$ hma has
  ihave %h₂ := heapUR_lookup_block own_heap_i _ _ _ _ $$ hmb hbi
  subst bm bn
  ihave #hvs := rhbv_combine_val_map _ _ _ _ _ _ _ _ $$ ha hb hc hva hvb
  imodintro
  iframe hta htb hia hma hmb hsb ha hb
  rw [lookup_total_correct _ _ _ ha',hz,offset_loc_0]
  isplitl [hi hs]
  · iexists bi,bs
    iframe hi hs hvs
    ipureintro
    exact hz'
  unfold rhbv_residual
  iexists (h_block hm l.1)
  iframe
  ipureintro
  exact hz

private theorem combinedPairs (inja injb : GMap Prov Loc) (γ : SatName heap_bijUR) :
    ⌈heap_in_bij_inv (rhbv_combine inja injb) [] @ᵂ sat (GF := GF) γ⌉ =
      [∗map] p ↦ l ∈ rhbv_core_b inja injb,
        ⌈blockPair p ((inja !!! l.1) +ₗ l.2) @ᵂ sat (GF := GF) γ⌉ := by
  rw [blockPairs,rhbv_combine_to_b,IrisAdapter.bigSepM_fmap]

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rhbv_shared_to_ab]
theorem rhbv_shared_to_ab (inja injb : GMap Prov Loc) (γa γb γ : SatName heap_bijUR) (ha hb hm : HeapState) :
    ⊢ ⌈{sat γa}⌉ -∗ ⌈{sat γb}⌉ -∗
      heapUR_trader (sat γa) (sat γ) own_heap_i own_heap_i -∗
      heapUR_trader (sat γb) (sat γ) own_heap_s own_heap_s -∗
      ⌈heap_bij_inv_i ha @ᵂ sat γ⌉ -∗
      ⌈heap_bij_inv_s hm @ᵂ sat γa⌉ -∗
      ⌈heap_bij_inv_i hm @ᵂ sat γb⌉ -∗
      ⌈heap_bij_inv_s hb @ᵂ sat γ⌉ -∗
      ⌈[∗map] p ↦ li ∈ inja, heap_bij_shared p li @ᵂ sat γa⌉ -∗
      ⌈[∗map] p ↦ li ∈ injb, heap_bij_shared p li @ᵂ sat γb⌉ -∗
      ⌈heap_bij_shared_auth (rhbv_combine inja injb) @ᵂ sat γ⌉ -∗
      ⌈heap_in_bij_inv (rhbv_combine inja injb) [] @ᵂ sat γ⌉ -∗
      ([∗map] _p ↦ l ∈ rhbv_core_b inja injb, rhbv_residual γa γb l) ==∗
      ∃ hm', (⌈heap_in_bij_inv (rhbv_core_a inja injb) [] @ᵂ sat γa⌉ ∗
      ⌈heap_in_bij_inv (rhbv_core_b inja injb) [] @ᵂ sat γb⌉) ∗
        ⌈{sat γa}⌉ ∗ ⌈{sat γb}⌉ ∗
        heapUR_trader (sat γa) (sat γ) own_heap_i own_heap_i ∗
        heapUR_trader (sat γb) (sat γ) own_heap_s own_heap_s ∗
        ⌈heap_bij_inv_i ha @ᵂ sat γ⌉ ∗
        ⌈heap_bij_inv_s hm' @ᵂ sat γa⌉ ∗
        ⌈heap_bij_inv_i hm' @ᵂ sat γb⌉ ∗
        ⌈heap_bij_inv_s hb @ᵂ sat γ⌉ ∗
        ⌈heap_bij_shared_auth (rhbv_combine inja injb) @ᵂ sat γ⌉ := by
  iintro hγa hγb hta htb hia hma hmb hsb #hsa #hsb' hs hi hr
  rw [combinedPairs,blockPairs,blockPairs]
  rw [(big_sepM_rhbv_core_a_b inja injb
    (fun p l => iprop(⌈blockPair p l @ᵂ sat (GF := GF) γa⌉))
    (fun p l => iprop(⌈blockPair p l @ᵂ sat (GF := GF) γb⌉))
    (blockPairExcl γb)).to_eq]
  ihave hp := (BiEntails.of_eq bigSepM_sep_eq_symm).mp $$ [$hr $hi]
  iapply big_sepM_impl_bupd_ex_frame
    (fun hm => iprop(⌈{sat γa}⌉ ∗ ⌈{sat γb}⌉ ∗
      heapUR_trader (sat γa) (sat γ) own_heap_i own_heap_i ∗
      heapUR_trader (sat γb) (sat γ) own_heap_s own_heap_s ∗
      ⌈heap_bij_inv_i ha @ᵂ sat γ⌉ ∗
      ⌈heap_bij_inv_s hm @ᵂ sat γa⌉ ∗
      ⌈heap_bij_inv_i hm @ᵂ sat γb⌉ ∗
      ⌈heap_bij_inv_s hb @ᵂ sat γ⌉ ∗
      ⌈heap_bij_shared_auth (rhbv_combine inja injb) @ᵂ sat γ⌉))
    _ _ _ hm $$ hp [] [$hγa $hγb $hta $htb $hia $hma $hmb $hsb $hs]
  iintro !> %p %l %h %hl ⟨hγa,hγb,hta,htb,hia,hma,hmb,hsb,hs⟩ ⟨hr,hi⟩
  obtain ⟨hb',ha'⟩ := (rhbv_core_b_lookup_Some _ _ _ _).mp hl
  obtain ⟨a,ha'⟩ := Option.isSome_iff_exists.mp ha'
  unfold blockPair rhbv_residual
  icases hr with ⟨%b,%hz,hbi,has⟩
  rw [lookup_total_correct _ _ _ ha',hz,offset_loc_0]
  icases hi with ⟨%bi,%bs,%hz',hi,hs',hv⟩
  ihave ⟨%bm,#hva,#hvb⟩ := rhbv_split_val_map _ _ _ _ _ _ _ $$ hsa hsb' hs hv
  iapply weak_embed_bupd_elim (sat γa) $$ hγa
  ihave %hm := heapUR_lookup_block_prov own_heap_s _ _ _ _ $$ hma has
  imod heapUR_update_block own_heap_s bm _ _ _ $$ hma has with ⟨hma,has⟩
  imod heapUR_trade_block _ _ _ _ _ _ _ $$ hta hia hi with ⟨hta,hia,hai⟩
  imodintro
  iintro hγa
  iapply weak_embed_bupd_elim (sat γb) $$ hγb
  imod heapUR_update_block own_heap_i bm _ _ _ $$ hmb hbi with ⟨hmb,hbi⟩
  imod heapUR_trade_block _ _ _ _ _ _ _ $$ htb hsb hs' with ⟨htb,hsb,hbs⟩
  imodintro
  iintro hγb
  imodintro
  iexists (heap_update_block h l.1 bm)
  iframe hγa hγb hta htb hia hma hmb hsb hs
  isplitl [hbi hbs]
  · iexists bm,bs
    iframe hbi hbs
    isplit
    · ipureintro; rfl
    iexact hvb
  iexists a
  isplit
  · ipureintro
    exact (rhbv_core_a_lookup_Some _ _ _ _).mpr ⟨ha',p,l,hb',rfl⟩
  iexists bi,bm
  iframe hai has
  isplit
  · ipureintro; exact hz'
  iexact hva

end Shared

section Composition
variable {GF : BundledGFunctors.{v,v,v}} [SatG GF heap_bijUR]
local bi (IProp GF)

private def verticalInv (γa γb γ : SatName heap_bijUR) (pl : Player) (_ _ _ : Unit) : IProp GF :=
  iprop(∃ (inja injb inj : GMap Prov Loc), (match pl with
    | Env => iprop(⌜submap (rhbv_combine inja injb) inj⌝ ∗ ∃ hm,
        ⌈[∗map] p ↦ li ∈ inj, heap_bij_shared p li @ᵂ sat γ⌉ ∗
        ⌈heap_bij_shared_auth inja @ᵂ sat γa⌉ ∗
        ⌈heap_bij_shared_auth injb @ᵂ sat γb⌉ ∗
        ⌈heap_in_bij_inv (PartialMap.difference inja (rhbv_core_a inja injb)) [] @ᵂ sat γa⌉ ∗
        ⌈heap_in_bij_inv (PartialMap.difference injb (rhbv_core_b inja injb)) [] @ᵂ sat γb⌉ ∗
        ([∗map] _p ↦ l ∈ rhbv_core_b inja injb, rhbv_residual γa γb l) ∗
        ⌈heapUR_inv own_heap_s hm @ᵂ sat γa⌉ ∗
        ⌈heapUR_inv own_heap_i hm @ᵂ sat γb⌉ ∗
        heapUR_trader (sat γa) (sat γ) own_heap_i own_heap_i ∗
        heapUR_trader (sat γb) (sat γ) own_heap_s own_heap_s)
    | Prog => iprop(⌜inj = rhbv_combine inja injb⌝ ∗
        ⌈[∗map] p ↦ li ∈ inja, heap_bij_shared p li @ᵂ sat γa⌉ ∗
        ⌈[∗map] p ↦ li ∈ injb, heap_bij_shared p li @ᵂ sat γb⌉ ∗
        ⌈heap_bij_shared_auth inj @ᵂ sat γ⌉ ∗
        heapUR_trader (sat γ) (sat γa) own_heap_i own_heap_i ∗
        heapUR_trader (sat γ) (sat γb) own_heap_s own_heap_s)))

private theorem verticalInit (γa γb γ : SatName heap_bijUR) (hinit : GMap Prov (GMap Int RecVal)) :
    ∀ e, pp_to_all (rec_heap_bij_pre e ()) fun _ y =>
      ⊢ ⌈rec_heap_bij_init hinit ∗ y @ᵂ sat γ⌉ -∗
        ∃ xa xb : UPred heap_bijUR,
          ⌜satisfiable iprop(xa ∗ rec_heap_bij_init hinit)⌝ ∗
          ⌜satisfiable iprop(xb ∗ rec_heap_bij_init hinit)⌝ ∗
          (⌈{sat γa}⌉ -∗ ⌈{sat γb}⌉ -∗ ⌈{sat γ}⌉ -∗ ⌈xa @ᵂ sat γa⌉ -∗ ⌈xb @ᵂ sat γb⌉ ==∗
            verticalInv γa γb γ Env () () () ∗ ⌈y @ᵂ sat γ⌉ ∗ ⌈{sat γa}⌉ ∗ ⌈{sat γb}⌉ ∗ ⌈{sat γ}⌉) := by
  intro e
  simp only [rec_heap_bij_pre,pp_to_all,rec_heap_bij_init,heap_bij_inv,heap_in_bij]
  intro vs h
  iintro ⟨⟨hi,hs⟩,⟨⟨hvi,hvs,%inj,ha,hb⟩,hv⟩,-⟩
  ihave %hblocks := heapUR_lookup_block_big own_heap_s _ _ _ $$ hvs hs
  let h₀ := heap_from_blocks hinit
  let x := iprop(heap_bij_shared_auth ∅ ∗ heap_bij_inv_i h₀ ∗ heap_bij_inv_s h₀)
  have hs₀ : satisfiable iprop(x ∗ rec_heap_bij_init hinit) := by
    refine satisfiable_bmono _ _ heap_bij_init ?_
    iintro ⟨ha,hi,hs⟩
    imod heapUR_alloc_blocks own_heap_i hinit ∅ LawfulSet.disjoint_empty_right $$ hi with ⟨hi,hbi⟩
    imod heapUR_alloc_blocks own_heap_s hinit ∅ LawfulSet.disjoint_empty_right $$ hs with ⟨hs,hbs⟩
    rw [Std.LawfulRightIdentity.right_id (op := heap_merge)]
    unfold x h₀ rec_heap_bij_init
    imodintro
    iframe
  iexists x,x
  isplitr
  · ipureintro
    exact hs₀
  isplitr
  · ipureintro
    exact hs₀
  unfold x
  iintro hγa hγb hγ ⟨ha',hia,hsa⟩ ⟨hb',hib,hsb⟩
  imodintro
  iframe hγa hγb hγ hvi hvs hv
  isplitr [ha hb]
  rotate_left
  · iexists inj
    iframe
  have hc : rhbv_combine ∅ ∅ = ∅ := by
    apply LawfulPartialMap.eq_empty_iff.mpr
    intro p
    rw [rhbv_combine,get?_filterMap,get?_empty]
    rfl
  have hd (m : GMap Prov Loc) : PartialMap.difference ∅ m = ∅ := by
    apply LawfulPartialMap.eq_empty_iff.mpr
    intro p
    erw [get?_difference (m₁ := (∅ : GMap Prov Loc)),get?_empty]
    split <;> rfl
  have he : rhbv_core_b ∅ ∅ = ∅ := by
    apply LawfulPartialMap.eq_empty_iff.mpr
    intro p
    rw [rhbv_core_b_lookup_None,get?_empty]
    simp
  unfold verticalInv
  iexists (∅ : GMap Prov Loc),(∅ : GMap Prov Loc),(∅ : GMap Prov Loc)
  isplit
  · ipureintro
    rw [hc]
    exact fun _ _ h => h
  iexists h₀
  simp only [hd,he,heap_in_bij_inv,bigSepM_empty.to_eq,(weak_embed_emp _).to_eq]
  iframe ha' hb' hsa hib
  isplitl [hia hi]
  · iapply heapUR_trader_init_blocks _ _ _ _ hinit $$ hia hi
  iapply heapUR_trader_init_blocks _ _ _ _ hinit $$ hsb hs

private theorem verticalDisjoint (γb γ : SatName heap_bijUR) (h : HeapState) (inj rest : GMap Prov Loc) :
    ⊢ ⌈{sat γb}⌉ -∗ heapUR_trader (sat γb) (sat γ) own_heap_s own_heap_s -∗
      ⌈heap_bij_inv_s h @ᵂ sat γ⌉ -∗ ⌈heap_in_bij_inv inj [] @ᵂ sat γ⌉ -∗
      ⌈heap_in_bij_inv rest [] @ᵂ sat γb⌉ -∗ ⌜inj ##ₘ rest⌝ := by
  iintro ht htb hh hi hr
  ihave %hno : ⌜∀ p a b, inj !! p = some a → rest !! p = some b → False⌝ $$ [ht htb hh hi hr]
  · iintro %p %a %b %ha %hb
    ihave ⟨%_,%u,%_,-,-,hu,-⟩ := heap_in_bij_inv_borrow p a [] inj (by simp) ha $$ hi
    ihave ⟨%_,%w,%_,-,-,hw,-⟩ := heap_in_bij_inv_borrow p b [] rest (by simp) hb $$ hr
    iapply bupd_elim
    iapply weak_embed_bupd_elim (sat γb) $$ ht
    imod heapUR_trade_block _ _ _ _ _ _ _ $$ htb hh hu with ⟨-,-,hu⟩
    ihave %he := heapUR_block_excl own_heap_s p u w $$ hu hw
    exact he.elim
  ipureintro
  rintro p ⟨ha,hb⟩
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hb
  exact hno p a b ha hb

private theorem growResidual (γa γb : SatName heap_bijUR) (hm : HeapState) (inj inja injb : GMap Prov Loc)
    (X : GSet Prov) (hx : (map_img (PartialMap.map Prod.fst injb) : GSet Prov) ⊆ X)
    (hh : hm.h_provs ⊆ X) :
    let newCore := rhbv_core_b (rhbv_proj_a inj inja injb X) (rhbv_proj_b inj inja injb X);
    ⊢ ⌈{sat γa}⌉ -∗ ⌈{sat γb}⌉ -∗ ⌈heap_bij_inv_s hm @ᵂ sat γa⌉ -∗
      ⌈heap_bij_inv_i hm @ᵂ sat γb⌉ -∗
      ([∗map] _p ↦ l ∈ rhbv_core_b inja injb, rhbv_residual γa γb l) ==∗
      ∃ hm', ([∗map] _p ↦ l ∈ newCore, rhbv_residual γa γb l) ∗ ⌈{sat γa}⌉ ∗ ⌈{sat γb}⌉ ∗
        ⌈heap_bij_inv_s hm' @ᵂ sat γa⌉ ∗ ⌈heap_bij_inv_i hm' @ᵂ sat γb⌉ := by
  intro newCore
  let old := rhbv_core_b inja injb
  let m := PartialMap.difference newCore old
  have hf (i k : Prov) (hi : PartialMap.map Prod.fst m !! i = some k) : F inj X !! i = some k := by
    rw [get?_map,Option.map_eq_some_iff] at hi
    obtain ⟨l,hl,rfl⟩ := hi
    exact (rhbv_core_b_proj_fresh _ _ _ _ _ _ hx hl).1
  have hd : (map_img (PartialMap.map Prod.fst m) : GSet Prov) ## hm.h_provs := by
    rintro p ⟨hp,h⟩
    obtain ⟨i,hi⟩ := elem_of_map_img.mp hp
    exact (fresh_map_lookup_Some _ _ _ _ (hf i p hi)).2 (hh p h)
  iintro hγa hγb ha hb hs
  imod rhbv_alloc_residual m hm γa γb hd
    (fun i j k hi hj => fresh_map_bij _ _ _ _ _ (hf i k hi) (hf j k hj))
    (fun i l hl => (rhbv_core_b_proj_fresh _ _ _ _ _ _ hx hl).2)
    $$ hγa hγb ha hb with ⟨%hm',hs',hγa,hγb,ha,hb⟩
  imodintro
  iexists hm'
  iframe hγa hγb ha hb
  ihave hp := big_sepM_union_2 _ old m (fun _ _ => inferInstance) $$ hs hs'
  have he : old ∪ₘ m = newCore := union_difference_cancel (rhbv_core_b_proj_subseteq _ _ _ _)
  rw [← he]
  iexact hp

private theorem verticalPre (γa γb γ : SatName heap_bijUR) :
    ∀ (sa sb sc : Unit) e, pp_to_all (rec_heap_bij_pre e sc) (fun r y =>
      ⊢ ⌈{sat γa}⌉ -∗ ⌈{sat γb}⌉ -∗ ⌈{sat γ}⌉ -∗ ⌈y @ᵂ sat γ⌉ -∗
        verticalInv γa γb γ Env sa sb sc ==∗
        pp_to_ex_bi (sat γa) (rec_heap_bij_pre e sa) (fun ra =>
        pp_to_ex_bi (sat γb) (rec_heap_bij_pre ra.1 sb) (fun rb =>
        iprop(⌜r.1 = rb.1⌝ ∗ verticalInv γa γb γ Prog ra.2 rb.2 r.2 ∗
          ⌈{sat γa}⌉ ∗ ⌈{sat γb}⌉ ∗ ⌈{sat γ}⌉)))) := by
  intro sa sb sc e
  simp only [rec_heap_bij_pre,pp_to_all,pp_to_ex_bi,verticalInv]
  intro vs h
  iintro hγa hγb hγ ⟨⟨hi,hv⟩,-⟩ ⟨%a,%b,%c,%hle,%hm,hc,ha,hb,hrest⟩
  ihave %hlen := weak_embed_mono (sat γ) bigSepL2_length $$ hv
  icases hrest with ⟨hra,hrb,hr,hma,hmb,hta,htb⟩
  unfold heap_bij_inv heap_in_bij
  icases hi with ⟨hi,hs,%inj,hsh,hij⟩
  ihave %hsub := heap_bij_shared_lookup_big _ _ $$ hsh hc
  ihave %hd := verticalDisjoint _ _ _ _ _ $$ hγb htb hs hij hrb
  let X := (FiniteMap.dom_set a : GSet Prov) ∪
    (map_img (PartialMap.map Prod.fst b) : GSet Prov) ∪ hm.h_provs
  let a' := rhbv_proj_a inj a b X
  let b' := rhbv_proj_b inj a b X
  have hx : (FiniteMap.dom_set a : GSet Prov) ⊆ X :=
    fun _ hp => mem_union.mpr (.inl (mem_union.mpr (.inl hp)))
  have hy : (map_img (PartialMap.map Prod.fst b) : GSet Prov) ⊆ X :=
    fun _ hp => mem_union.mpr (.inl (mem_union.mpr (.inr hp)))
  have hh : hm.h_provs ⊆ X := fun _ hp => mem_union.mpr (.inr hp)
  have he : inj = rhbv_combine a' b' := rhbv_combine_proj inj a b X
    (fun p l h => hsub _ _ (hle p l h)) hd hx hy
  rw [he]
  iapply weak_embed_bupd_elim (sat γb) $$ hγb
  imod heap_bij_shared_alloc_big b b' (rhbv_proj_b_subseteq _ _ _ _) $$ hb with ⟨hb,#hbs⟩
  imodintro
  iintro hγb
  iapply weak_embed_bupd_elim (sat γa) $$ hγa
  imod heap_bij_shared_alloc_big a a' (rhbv_proj_a_subseteq _ _ _ _) $$ ha with ⟨ha,#has⟩
  imodintro
  iintro hγa
  imod growResidual γa γb hm inj a b X hy hh $$ hγa hγb hma hmb hr with ⟨%hm',hr,hγa,hγb,hma,hmb⟩
  imod rhbv_shared_to_ab a' b' γa γb γ _ _ hm' $$ hγa hγb hta htb hi hma hmb hs has hbs hsh hij hr
    with ⟨%hm'',⟨hca,hcb⟩,hγa,hγb,hta,htb,hi,hma,hmb,hs,hsh⟩
  ihave hra := heap_in_bij_inv_combine _ _ $$ hra hca
  ihave hrb := heap_in_bij_inv_combine _ _ $$ hrb hcb
  rw [rhbv_recombine_a a b a' b' inj X rfl rfl,rhbv_recombine_b a b a' b' inj X rfl rfl hx]
  ihave ⟨%vm,#hva,#hvb⟩ := rhbv_split_val_list _ _ _ _ _ _ _ $$ has hbs hsh hv
  ihave %hmv := weak_embed_mono (sat γa) bigSepL2_length $$ hva
  iapply weak_embed_bupd_elim (sat γb) $$ hγb
  imod heapUR_trader_switch _ _ _ _ _ $$ htb hs with ⟨htb,hs⟩
  imodintro
  iintro hγb
  iapply weak_embed_bupd_elim (sat γa) $$ hγa
  imod heapUR_trader_switch _ _ _ _ _ $$ hta hi with ⟨hta,hi⟩
  imodintro
  iintro hγa
  imodintro
  iexists vm,hm''
  simp only [event_set_vals_heap_idemp,heap_of_event_event_set_vals_heap,
    vals_of_event_event_set_vals_heap e vm hm'' hmv.symm,heap_bij_inv_i,heap_bij_inv_s]
  isplitl [hi hma ha hra]
  · iframe hi hma hva
    iexists a'
    iframe
  iexists vs,h
  isplitl [hs hmb hb hrb]
  · iframe hs hmb hvb
    iexists b'
    iframe
  iframe hγa hγb hγ
  isplit
  · ipureintro
    rfl
  iexists a',b',(rhbv_combine a' b')
  iframe has hbs hsh hta htb
  ipureintro
  rfl

private theorem verticalPost (γa γb γ : SatName heap_bijUR) :
    ∀ (sa sb sc : Unit) e, pp_to_all (rec_heap_bij_post e sb) (fun rb yb =>
      pp_to_all (rec_heap_bij_post rb.1 sa) (fun ra ya =>
        ⊢ ⌈{sat γa}⌉ -∗ ⌈{sat γb}⌉ -∗ ⌈{sat γ}⌉ -∗ ⌈ya @ᵂ sat γa⌉ -∗ ⌈yb @ᵂ sat γb⌉ -∗
          verticalInv γa γb γ Prog sa sb sc ==∗
          pp_to_ex_bi (sat γ) (rec_heap_bij_post e sc) (fun r =>
          iprop(⌜r.1 = ra.1⌝ ∗ verticalInv γa γb γ Env ra.2 rb.2 r.2 ∗
            ⌈{sat γa}⌉ ∗ ⌈{sat γb}⌉ ∗ ⌈{sat γ}⌉)))) := by
  intro sa sb sc e
  simp only [rec_heap_bij_post,pp_to_all,pp_to_ex_bi,verticalInv]
  intro vm hm vi hi
  iintro hγa hγb hγ ⟨⟨hia,hva⟩,-⟩ ⟨⟨hib,hvb⟩,-⟩ ⟨%a,%b,%inj,%he,hsa,hsb,hs,hta,htb⟩
  ihave %hlen := weak_embed_mono (sat γb) bigSepL2_length $$ hvb
  rw [heap_of_event_event_set_vals_heap,event_set_vals_heap_idemp,vals_of_event_event_set_vals_heap _ _ _ hlen]
  unfold heap_bij_inv heap_in_bij
  icases hia with ⟨hi,hma,%a',ha,hij⟩
  icases hib with ⟨hhb,hh,%b',hb,hij'⟩
  ihave %ha' := heap_bij_shared_lookup_big _ _ $$ ha hsa
  ihave %hb' := heap_bij_shared_lookup_big _ _ $$ hb hsb
  subst inj
  iapply weak_embed_bupd_elim (sat γ) $$ hγ
  imod heap_bij_shared_alloc_big _ (rhbv_combine a' b') (rhbv_combine_subseteq _ _ _ _ ha' hb') $$
    hs with ⟨hs,#hsh⟩
  imodintro
  iintro hγ
  icases weak_embed_mono (sat γa) (heap_in_bij_inv_split _ _ (rhbv_core_a_subseteq a' b')).mp $$ hij
    with ⟨hca,hra⟩
  icases weak_embed_mono (sat γb) (heap_in_bij_inv_split _ _ (rhbv_core_b_subseteq a' b')).mp $$ hij'
    with ⟨hcb,hrb⟩
  iapply weak_embed_bupd_elim (sat γ) $$ hγ
  imod rhbv_shared_from_ab a' b' γa γb γ _ _ hm $$ hta htb hi hma hhb hh ha hb hsh hca hcb
    with ⟨⟨hij,hr⟩,hta,htb,hi,hma,hhb,hh,ha,hb⟩
  ihave #hv := rhbv_combine_val_list _ _ _ _ _ _ _ _ $$ ha hb hsh hva hvb
  imod heapUR_trader_switch _ _ _ _ _ $$ hta hi with ⟨hta,hi⟩
  imod heapUR_trader_switch _ _ _ _ _ $$ htb hh with ⟨htb,hh⟩
  imodintro
  iintro hγ
  imodintro
  iexists vi,hi
  simp only [heap_bij_inv_i,heap_bij_inv_s]
  iframe hγa hγb hγ hi hh hv
  isplitl [hs hij]
  · iexists (rhbv_combine a' b')
    iframe
  iexists a',b',(rhbv_combine a' b')
  isplit
  · ipureintro
    exact fun _ _ h => h
  iexists hm
  iframe hsh ha hb hra hrb hr hma hhb hta htb

end Composition

@[rocq_alias dimsum.examples.rec_heap_bij_vertical2.rec_heap_bij_vertical]
theorem rec_heap_bij_vertical (m : Module.{s,0} rec_event) (hinit : GMap Prov (GMap Int RecVal))
    [VisNoAng m.m_trans] :
    trefines (rec_heap_bij hinit (rec_heap_bij hinit m)) (rec_heap_bij hinit m) := by
  letI : ∀ x : heap_bijUR, CoreCancelable x :=
    fun x => prod_total_core_cancelable x (h₂ := prod_total_core_cancelable _)
  apply mod_prepost_combine_bi m rec_heap_bij_pre rec_heap_bij_post rec_heap_bij_pre rec_heap_bij_post
    rec_heap_bij_pre rec_heap_bij_post () () () (rec_heap_bij_init hinit) (rec_heap_bij_init hinit)
    (rec_heap_bij_init hinit)
  let sig := IrisAdapter.toBundled («satΣ» heap_bijUR)
  haveI : SatG sig heap_bijUR := inferInstanceAs (SatG (IrisAdapter.toBundled («satΣ» heap_bijUR)) heap_bijUR)
  refine ⟨sig,inferInstance,inferInstance,inferInstance,?_⟩
  intro γa γb γ
  exact ⟨verticalInv γa γb γ,verticalInit γa γb γ hinit,verticalPre γa γb γ,verticalPost γa γb γ⟩

end DimSum.Examples
