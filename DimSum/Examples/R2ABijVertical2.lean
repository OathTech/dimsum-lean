/-
DimSum, dimsum_examples/r2a_bij_vertical2.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Examples.RecToAsm2
public import DimSum.Examples.RecHeapBij2
public import DimSum.Iris.WeakEmbed
public import DimSum.Iris.Sat
public import DimSum.Stdpp.Difference
import DimSum.Iris.Adapter.BigOp

/-! Composing the Rec-to-Asm wrapper with a Rec heap wrapper. -/

@[expose] public section

noncomputable section
namespace DimSum.Examples

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS
local stepindex Nat
attribute [local instance] default_rec_label_params
universe v s

local notation "F" => (fun (inj : GMap Prov Int) (X : GSet Prov) =>
  (fresh_map (FiniteMap.dom_set inj : GSet Prov) X : GMap Prov Prov))

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_combine]
def r2av_combine (inja : GMap Prov Int) (injb : GMap Prov Loc) : GMap Prov Int :=
  PartialMap.bindAlter (fun _ l => (inja !! l.1).map (fun li => li + l.2)) injb

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_core_b]
def r2av_core_b (inja : GMap Prov Int) (injb : GMap Prov Loc) : GMap Prov Loc :=
  PartialMap.filter (fun _ l => (inja !! l.1).isSome) injb

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_core_a]
def r2av_core_a (inja : GMap Prov Int) (injb : GMap Prov Loc) : GMap Prov Int :=
  PartialMap.filter (fun p _ =>
    decide (p ∈ (FiniteSet.map Prod.fst (map_img injb : GSet Loc) : GSet Prov))) inja

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_proj_b]
def r2av_proj_b (inj _inja : GMap Prov Int) (injb : GMap Prov Loc) (X : GSet Prov) : GMap Prov Loc :=
  injb ∪ₘ PartialMap.map (fun p => (p,0)) (F inj X)

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_proj_a]
def r2av_proj_a (inj inja : GMap Prov Int) (injb : GMap Prov Loc) (X : GSet Prov) : GMap Prov Int :=
  inja ∪ₘ FiniteMap.kmap (fun p => (F inj X) !!! p)
    (PartialMap.difference inj (FiniteMap.ofSet 0 (FiniteMap.dom_set injb : GSet Prov)))

section Residual
variable {GF : BundledGFunctors.{v,v,v}} [SatG GF heap_bijUR] [SatG GF rec_to_asmUR]
local bi (IProp GF)

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_residual]
def r2av_residual (γa : SatName rec_to_asmUR) (γb : SatName heap_bijUR) (l : Loc) : IProp GF :=
  iprop(∃ b, ⌜l.2 = 0⌝ ∗ ⌈l.1 ↦∗hi b @ᵂ sat γb⌉ ∗ ⌈l.1 ↦∗h b @ᵂ sat γa⌉)

end Residual

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_combine_lookup_Some]
theorem r2av_combine_lookup_Some (inja : GMap Prov Int) (injb : GMap Prov Loc) (ps : Prov) (li₀ : Int) :
    r2av_combine inja injb !! ps = some li₀ ↔
      ∃ l li', injb !! ps = some l ∧ inja !! l.1 = some li' ∧ li₀ = li' + l.2 := by
  rw [r2av_combine,get?_bindAlter,Option.bind_eq_some_iff]
  simp only [Option.map_eq_some_iff]
  grind

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_core_b_lookup_Some]
theorem r2av_core_b_lookup_Some (inja : GMap Prov Int) (injb : GMap Prov Loc) (p : Prov) (l : Loc) :
    r2av_core_b inja injb !! p = some l ↔ injb !! p = some l ∧ (inja !! l.1).isSome :=
  map_lookup_filter_Some _ _ _ _

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_core_b_lookup_None]
theorem r2av_core_b_lookup_None (inja : GMap Prov Int) (injb : GMap Prov Loc) (p : Prov) :
    r2av_core_b inja injb !! p = none ↔ ∀ l, injb !! p = some l → inja !! l.1 = none := by
  constructor
  · intro h l hl
    apply Classical.byContradiction
    intro hn
    have h' := (r2av_core_b_lookup_Some inja injb p l).mpr ⟨hl,Option.ne_none_iff_isSome.mp hn⟩
    rw [h] at h'
    cases h'
  intro h
  cases he : r2av_core_b inja injb !! p with
  | none => rfl
  | some l =>
    obtain ⟨hl,hh⟩ := (r2av_core_b_lookup_Some _ _ _ _).mp he
    rw [h l hl] at hh
    cases hh

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_core_a_lookup_Some]
theorem r2av_core_a_lookup_Some (inja : GMap Prov Int) (injb : GMap Prov Loc) (p : Prov) (l : Int) :
    r2av_core_a inja injb !! p = some l ↔
      inja !! p = some l ∧ ∃ ps lm, injb !! ps = some lm ∧ lm.1 = p := by
  simp only [r2av_core_a,map_lookup_filter_Some,decide_eq_true_eq,FiniteSet.mem_map,elem_of_map_img]
  grind

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_proj_b_lookup_Some]
theorem r2av_proj_b_lookup_Some (inj inja : GMap Prov Int) (injb : GMap Prov Loc) (X : GSet Prov) (p : Prov) (l : Loc) :
    r2av_proj_b inj inja injb X !! p = some l ↔
      injb !! p = some l ∨ injb !! p = none ∧ F inj X !! p = some l.1 ∧ l.2 = 0 := by
  rw [r2av_proj_b,lookup_union_Some_raw,get?_map,Option.map_eq_some_iff]
  cases l
  simp only [Prod.mk.injEq]
  grind

private theorem freshMiddleDefined (inj : GMap Prov Int) (X : GSet Prov) (p : Prov)
    (hp : (inj !! p).isSome) : F inj X !! p = some ((F inj X) !!! p) :=
  lookup_lookup_total _ _ ((fresh_map_lookup_is_Some _ _ _).mpr (mem_dom_set.mpr hp))

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_proj_a_lookup_Some]
theorem r2av_proj_a_lookup_Some (inj inja : GMap Prov Int) (injb : GMap Prov Loc) (X : GSet Prov) (p : Prov) (l : Int) :
    r2av_proj_a inj inja injb X !! p = some l ↔
      inja !! p = some l ∨ inja !! p = none ∧
      ∃ ps, inj !! ps = some l ∧ injb !! ps = none ∧ F inj X !! ps = some p := by
  have hf (i : Prov) (hi : (PartialMap.difference inj (FiniteMap.ofSet 0 (FiniteMap.dom_set injb : GSet Prov)) !! i).isSome) :
      F inj X !! i = some ((F inj X) !!! i) := by
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hi
    exact freshMiddleDefined _ _ _ (Option.isSome_of_eq_some ((lookup_difference_Some _ _ _ _).mp hv).1)
  rw [r2av_proj_a,lookup_union_Some_raw,lookup_kmap_Some_strong]
  · have hdom (i : Prov) :
        (FiniteMap.ofSet 0 (FiniteMap.dom_set injb : GSet Prov) : GMap Prov Int) !! i = none ↔
          injb !! i = none := by
      by_cases hi : i ∈ (FiniteMap.dom_set injb : GSet Prov)
      · rw [get?_ofSet_of_mem hi]
        simp [Option.ne_none_iff_isSome.mpr (mem_dom_set.mp hi)]
      rw [get?_ofSet_of_not_mem hi]
      simp [mem_dom_set,← Option.ne_none_iff_isSome] at hi
      simp [hi]
    simp only [lookup_difference_Some,hdom]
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

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_combine_subseteq]
theorem r2av_combine_subseteq (inja : GMap Prov Int) (injb : GMap Prov Loc)
    (inja' : GMap Prov Int) (injb' : GMap Prov Loc)
    (ha : submap inja inja') (hb : submap injb injb') :
    submap (r2av_combine inja injb) (r2av_combine inja' injb') := by
  intro p li h
  obtain ⟨l,l',h₁,h₂,rfl⟩ := (r2av_combine_lookup_Some _ _ _ _).mp h
  exact (r2av_combine_lookup_Some _ _ _ _).mpr ⟨l,l',hb _ _ h₁,ha _ _ h₂,rfl⟩

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_core_a_subseteq]
theorem r2av_core_a_subseteq (inja : GMap Prov Int) (injb : GMap Prov Loc) : submap (r2av_core_a inja injb) inja :=
  fun _ _ h => ((r2av_core_a_lookup_Some _ _ _ _).mp h).1

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_core_b_subseteq]
theorem r2av_core_b_subseteq (inja : GMap Prov Int) (injb : GMap Prov Loc) : submap (r2av_core_b inja injb) injb :=
  fun _ _ h => ((r2av_core_b_lookup_Some _ _ _ _).mp h).1

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_proj_a_subseteq]
theorem r2av_proj_a_subseteq (inj inja : GMap Prov Int) (injb : GMap Prov Loc) (X : GSet Prov) :
    submap inja (r2av_proj_a inj inja injb X) :=
  map_union_subseteq_l _ _

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_proj_b_subseteq]
theorem r2av_proj_b_subseteq (inj inja : GMap Prov Int) (injb : GMap Prov Loc) (X : GSet Prov) :
    submap injb (r2av_proj_b inj inja injb X) :=
  map_union_subseteq_l _ _

private theorem freshMiddleOutside (inj inja : GMap Prov Int) (X : GSet Prov) (p q : Prov)
    (ha : (FiniteMap.dom_set inja : GSet Prov) ⊆ X)
    (hf : F inj X !! p = some q) : inja !! q = none := by
  have hq := (fresh_map_lookup_Some _ _ _ _ hf).2
  cases he : inja !! q with
  | none => rfl
  | some l => exact (hq (ha _ (mem_dom_set.mpr (Option.isSome_of_eq_some he)))).elim

private theorem usedMiddle (injb : GMap Prov Loc) (X : GSet Prov) (p : Prov) (l : Loc)
    (hb : (map_img (PartialMap.map Prod.fst injb) : GSet Prov) ⊆ X)
    (h : injb !! p = some l) : l.1 ∈ X := by
  apply hb
  rw [elem_of_map_img]
  exact ⟨p,by rw [get?_map,h]; rfl⟩

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_combine_proj]
theorem r2av_combine_proj (inj inja : GMap Prov Int) (injb : GMap Prov Loc) (X : GSet Prov)
    (hsub : submap (r2av_combine inja injb) inj)
    (hd : (FiniteMap.dom_set inj : GSet Prov) ##
      (FiniteMap.dom_set (PartialMap.difference injb (r2av_core_b inja injb)) : GSet Prov))
    (ha : (FiniteMap.dom_set inja : GSet Prov) ⊆ X)
    (hb : (map_img (PartialMap.map Prod.fst injb) : GSet Prov) ⊆ X) :
    inj = r2av_combine (r2av_proj_a inj inja injb X) (r2av_proj_b inj inja injb X) := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro p
  apply Option.ext
  intro li
  rw [r2av_combine_lookup_Some]
  simp only [r2av_proj_a_lookup_Some,r2av_proj_b_lookup_Some]
  constructor
  · intro h
    have hp := Option.isSome_of_eq_some h
    have he : PartialMap.difference injb (r2av_core_b inja injb) !! p = none := by
      cases he : PartialMap.difference injb (r2av_core_b inja injb) !! p with
      | none => rfl
      | some _ => exact (hd p ⟨mem_dom_set.mpr hp,mem_dom_set.mpr (Option.isSome_of_eq_some he)⟩).elim
    rcases (lookup_difference_None _ _ _).mp he with hn|hc
    · have hf := freshMiddleDefined inj X p hp
      exact ⟨(_,0),li,.inr ⟨hn,hf,rfl⟩,
        .inr ⟨freshMiddleOutside _ _ _ _ _ ha hf,p,h,hn,hf⟩,(Int.add_zero li).symm⟩
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp hc
    obtain ⟨hb',hl'⟩ := (r2av_core_b_lookup_Some _ _ _ _).mp hl
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hl'
    have hu := hsub p _ ((r2av_combine_lookup_Some _ _ _ (v + l.2)).mpr ⟨l,v,hb',hv,rfl⟩)
    exact ⟨l,v,.inl hb',.inl hv,Option.some.inj (h.symm.trans hu)⟩
  rintro ⟨l,v,hb',ha',rfl⟩
  rcases hb' with h|⟨_,hf,hz⟩ <;> rcases ha' with h'|⟨_,ps,hv,_,hf'⟩
  · exact hsub p _ ((r2av_combine_lookup_Some _ _ _ _).mpr ⟨l,v,h,h',rfl⟩)
  · exact ((fresh_map_lookup_Some _ _ _ _ hf').2 (usedMiddle _ _ _ _ hb h)).elim
  · rw [freshMiddleOutside _ _ _ _ _ ha hf] at h'
    cases h'
  have he := fresh_map_bij _ _ _ _ _ hf hf'
  rw [he,hz,Int.add_zero]
  exact hv

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_core_a_proj_subseteq]
theorem r2av_core_a_proj_subseteq (inja : GMap Prov Int) (injb : GMap Prov Loc) (inj : GMap Prov Int) (X : GSet Prov) :
    submap (r2av_core_a inja injb)
      (r2av_core_a (r2av_proj_a inj inja injb X) (r2av_proj_b inj inja injb X)) := by
  intro p l h
  obtain ⟨ha,ps,lm,hb,he⟩ := (r2av_core_a_lookup_Some _ _ _ _).mp h
  exact (r2av_core_a_lookup_Some _ _ _ _).mpr
    ⟨(r2av_proj_a_lookup_Some _ _ _ _ _ _).mpr (.inl ha),ps,lm,
     (r2av_proj_b_lookup_Some _ _ _ _ _ _).mpr (.inl hb),he⟩

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_core_b_proj_subseteq]
theorem r2av_core_b_proj_subseteq (inja : GMap Prov Int) (injb : GMap Prov Loc) (inj : GMap Prov Int) (X : GSet Prov) :
    submap (r2av_core_b inja injb)
      (r2av_core_b (r2av_proj_a inj inja injb X) (r2av_proj_b inj inja injb X)) := by
  intro p l h
  obtain ⟨hb,ha⟩ := (r2av_core_b_lookup_Some _ _ _ _).mp h
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ha
  exact (r2av_core_b_lookup_Some _ _ _ _).mpr
    ⟨(r2av_proj_b_lookup_Some _ _ _ _ _ _).mpr (.inl hb),
     Option.isSome_of_eq_some ((r2av_proj_a_lookup_Some _ _ _ _ _ _).mpr (.inl hv))⟩

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_recombine_a]
theorem r2av_recombine_a (inja : GMap Prov Int) (injb : GMap Prov Loc)
    (inja' : GMap Prov Int) (injb' : GMap Prov Loc) (inj' : GMap Prov Int) (X : GSet Prov)
    (ha : inja' = r2av_proj_a inj' inja injb X) (hb : injb' = r2av_proj_b inj' inja injb X) :
    PartialMap.difference inja (r2av_core_a inja injb) ∪ₘ r2av_core_a inja' injb' = inja' := by
  subst inja' injb'
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro pm
  apply Option.ext
  intro li
  rw [lookup_union_Some_raw,lookup_difference_Some,lookup_difference_None]
  constructor
  · rintro (⟨h,_⟩|⟨_,h⟩)
    · exact r2av_proj_a_subseteq _ _ _ _ _ _ h
    exact r2av_core_a_subseteq _ _ _ _ h
  intro h
  rcases (r2av_proj_a_lookup_Some _ _ _ _ _ _).mp h with hi|⟨hn,ps,_,hb,hf⟩
  · cases hc : r2av_core_a inja injb !! pm with
    | none => exact .inl ⟨hi,rfl⟩
    | some l =>
      have he := Option.some.inj (hi.symm.trans (r2av_core_a_subseteq _ _ _ _ hc))
      subst l
      exact .inr ⟨.inr rfl,r2av_core_a_proj_subseteq _ _ _ _ _ _ hc⟩
  exact .inr ⟨.inl hn,(r2av_core_a_lookup_Some _ _ _ _).mpr
    ⟨h,ps,(pm,0),(r2av_proj_b_lookup_Some _ _ _ _ _ _).mpr (.inr ⟨hb,hf,rfl⟩),rfl⟩⟩

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_recombine_b]
theorem r2av_recombine_b (inja : GMap Prov Int) (injb : GMap Prov Loc)
    (inja' : GMap Prov Int) (injb' : GMap Prov Loc) (inj' : GMap Prov Int) (X : GSet Prov)
    (ha : inja' = r2av_proj_a inj' inja injb X) (hb : injb' = r2av_proj_b inj' inja injb X)
    (hx : (FiniteMap.dom_set inja : GSet Prov) ⊆ X) :
    PartialMap.difference injb (r2av_core_b inja injb) ∪ₘ r2av_core_b inja' injb' = injb' := by
  subst inja' injb'
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro ps
  apply Option.ext
  intro lm
  rw [lookup_union_Some_raw,lookup_difference_Some,lookup_difference_None,
    r2av_core_b_lookup_None,r2av_core_b_lookup_Some]
  constructor
  · rintro (⟨h,_⟩|⟨_,h,_⟩)
    · exact r2av_proj_b_subseteq _ _ _ _ _ _ h
    exact h
  intro h
  rcases (r2av_proj_b_lookup_Some _ _ _ _ _ _).mp h with hi|⟨hn,hf,_⟩
  · cases he : inja !! lm.1 with
    | some l =>
      have hc := (r2av_core_b_lookup_Some _ _ _ _).mpr ⟨hi,Option.isSome_of_eq_some he⟩
      exact .inr ⟨.inr (Option.isSome_of_eq_some hc),h,
        Option.isSome_of_eq_some (r2av_proj_a_subseteq _ _ _ _ _ _ he)⟩
    | none =>
      refine .inl ⟨hi,?_⟩
      intro v hv
      obtain rfl := Option.some.inj (hi.symm.trans hv)
      exact he
  have hps := (fresh_map_lookup_Some _ _ _ _ hf).1
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (mem_dom_set.mp hps)
  exact .inr ⟨.inl hn,h,Option.isSome_of_eq_some
    ((r2av_proj_a_lookup_Some _ _ _ _ _ _).mpr
      (.inr ⟨freshMiddleOutside _ _ _ _ _ hx hf,ps,hv,hn,hf⟩))⟩

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_combine_to_b]
theorem r2av_combine_to_b (inja : GMap Prov Int) (injb : GMap Prov Loc) :
    r2av_combine inja injb = PartialMap.map (fun l => (inja !!! l.1) + l.2) (r2av_core_b inja injb) := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro p
  apply Option.ext
  intro li
  rw [r2av_combine_lookup_Some,get?_map,Option.map_eq_some_iff]
  simp only [r2av_core_b_lookup_Some]
  constructor
  · rintro ⟨l,v,hb,ha,rfl⟩
    exact ⟨l,⟨hb,Option.isSome_of_eq_some ha⟩,by rw [lookup_total_correct _ _ _ ha]⟩
  rintro ⟨l,⟨hb,ha⟩,rfl⟩
  exact ⟨l,_,hb,lookup_lookup_total _ _ ha,rfl⟩

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_core_b_proj_fresh]
theorem r2av_core_b_proj_fresh (inj inja : GMap Prov Int) (injb : GMap Prov Loc) (X : GSet Prov) (p : Prov) (l : Loc)
    (hx : (map_img (PartialMap.map Prod.fst injb) : GSet Prov) ⊆ X)
    (h : PartialMap.difference
      (r2av_core_b (r2av_proj_a inj inja injb X) (r2av_proj_b inj inja injb X))
      (r2av_core_b inja injb) !! p = some l) :
    F inj X !! p = some l.1 ∧ l.2 = 0 := by
  rw [lookup_difference_Some,r2av_core_b_lookup_Some,r2av_proj_b_lookup_Some,
    r2av_core_b_lookup_None] at h
  obtain ⟨⟨hb,ha⟩,hn⟩ := h
  rcases hb with hb|⟨_,hf,hz⟩
  · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ha
    rcases (r2av_proj_a_lookup_Some _ _ _ _ _ _).mp hv with hi|⟨_,_,_,_,hf⟩
    · rw [hn _ hb] at hi
      cases hi
    exact ((fresh_map_lookup_Some _ _ _ _ hf).2 (usedMiddle _ _ _ _ hx hb)).elim
  exact ⟨hf,hz⟩

section Vertical

variable {GF : BundledGFunctors.{v,v,v}} [SatG GF heap_bijUR] [SatG GF rec_to_asmUR]
local bi (IProp GF)

private theorem scalarPair (x y : RecVal) (h : ∀ l u t v, x = ValLoc l u → y = ValLoc t v → False) :
    val_in_bij x y = iprop(⌜x = y⌝ : UPred heap_bijUR) := by
  cases x <;> cases y <;> simp [val_in_bij]
  exact (h _ _ _ _ rfl rfl).elim

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_combine_val]
theorem r2av_combine_val (inja : GMap Prov Int) (injb : GMap Prov Loc)
    (γa : SatName rec_to_asmUR) (γb : SatName heap_bijUR) (γ : SatName rec_to_asmUR)
    (vi : Int) (vm vs : RecVal) :
    ⊢ r2a_f2i_trader (sat γ) (sat γa) -∗
      ⌈r2a_shared_auth inja @ᵂ sat γa⌉ -∗
      ⌈heap_bij_shared_auth injb @ᵂ sat γb⌉ -∗
      ⌈[∗map] p ↦ li ∈ r2av_combine inja injb, r2a_shared p li @ᵂ sat γ⌉ -∗
      ⌈r2a_val_rel vm vi @ᵂ sat γa⌉ -∗ ⌈val_in_bij vm vs @ᵂ sat γb⌉ -∗
      ⌈r2a_val_rel vs vi @ᵂ sat γ⌉ := by
  iintro ht ha hb hc hu hv
  ihave ht := r2a_f2i_trader_switch _ _ $$ ht
  by_cases hp : ∃ lm u ls t, vm = ValLoc lm u ∧ vs = ValLoc ls t
  · obtain ⟨lm,u,ls,t,rfl,rfl⟩ := hp
    simp only [r2a_val_rel,val_in_bij,loc_in_bij]
    icases hu with ⟨%a,%hi,hu⟩
    icases hv with ⟨%b,%hm,hv⟩
    subst vi lm
    ihave %he := r2a_shared_lookup _ _ _ $$ ha hu
    ihave %hf := heap_bij_shared_lookup _ _ _ $$ hb hv
    have hg := (r2av_combine_lookup_Some inja injb ls.1 (a + b.2)).mpr ⟨b,a,hf,he,rfl⟩
    rw [(weak_embed_big_sepM _ _ _).to_eq]
    iexists (a + b.2)
    isplit
    · ipureintro
      exact (Int.add_assoc a b.2 ls.2).symm
    iapply bigSepM_lookup hg $$ hc
  have he := scalarPair vm vs (fun l t m u hi hs => hp ⟨l,t,m,u,hi,hs⟩)
  simp only [he]
  icases hv with %hm
  subst vs
  cases vm with
  | ValFn f =>
    simp only [r2a_val_rel]
    iapply r2a_f2i_trade_incl _ _ _ _ $$ ht hu
  | ValLoc l t => exact (hp ⟨l,t,l,t,rfl,rfl⟩).elim
  | ValNum | ValBool =>
    simp only [r2a_val_rel]
    icases hu with %he
    ipureintro
    exact he

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_combine_val_list]
theorem r2av_combine_val_list (inja : GMap Prov Int) (injb : GMap Prov Loc)
    (γa : SatName rec_to_asmUR) (γb : SatName heap_bijUR) (γ : SatName rec_to_asmUR)
    (vi : List Int) (vm vs : List RecVal) :
    ⊢ r2a_f2i_trader (sat γ) (sat γa) -∗
      ⌈r2a_shared_auth inja @ᵂ sat γa⌉ -∗
      ⌈heap_bij_shared_auth injb @ᵂ sat γb⌉ -∗
      ⌈[∗map] p ↦ li ∈ r2av_combine inja injb, r2a_shared p li @ᵂ sat γ⌉ -∗
      ⌈[∗list] _k ↦ x;y ∈ vm;vi, r2a_val_rel x y @ᵂ sat γa⌉ -∗
      ⌈[∗list] _k ↦ x;y ∈ vm;vs, val_in_bij x y @ᵂ sat γb⌉ -∗
      ⌈[∗list] _k ↦ x;y ∈ vs;vi, r2a_val_rel x y @ᵂ sat γ⌉ := by
  induction vm generalizing vi vs with
  | nil =>
    iintro - - - - hi hs
    ihave %hi := weak_embed_mono (sat γa) bigSepL2_nil_inv_left $$ hi
    ihave %hs := weak_embed_mono (sat γb) bigSepL2_nil_inv_left $$ hs
    subst vi vs
    rw [bigSepL2_nil.to_eq,(weak_embed_emp _).to_eq]
    itrivial
  | cons m ms ih =>
    iintro #ht ha hb hc hi hs
    icases weak_embed_mono (sat γb) bigSepL2_cons_inv_left.mp $$ hs with ⟨%w,%ws,%hw,hv,hs⟩
    icases weak_embed_mono (sat γa) bigSepL2_cons_inv_left.mp $$ hi with ⟨%u,%us,%hu,hu',hi⟩
    subst vi vs
    ihave #h := r2av_combine_val _ _ _ _ _ u m w $$ ht ha hb hc hu' hv
    rw [bigSepL2_cons.to_eq]
    isplit
    · iexact h
    iapply ih $$ ht ha hb hc hi hs

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_combine_val_map]
theorem r2av_combine_val_map {K M} [LawfulFiniteMap M K]
    (inja : GMap Prov Int) (injb : GMap Prov Loc)
    (γa : SatName rec_to_asmUR) (γb : SatName heap_bijUR) (γ : SatName rec_to_asmUR)
    (vi : M Int) (vm vs : M RecVal) :
    ⊢ r2a_f2i_trader (sat γ) (sat γa) -∗
      ⌈r2a_shared_auth inja @ᵂ sat γa⌉ -∗
      ⌈heap_bij_shared_auth injb @ᵂ sat γb⌉ -∗
      ⌈[∗map] p ↦ li ∈ r2av_combine inja injb, r2a_shared p li @ᵂ sat γ⌉ -∗
      ⌈[∗map] _k ↦ x;y ∈ vi;vm, r2a_val_rel y x @ᵂ sat γa⌉ -∗
      ⌈[∗map] _k ↦ x;y ∈ vm;vs, val_in_bij x y @ᵂ sat γb⌉ -∗
      ⌈[∗map] _k ↦ x;y ∈ vi;vs, r2a_val_rel y x @ᵂ sat γ⌉ := by
  classical
  induction vm using LawfulFiniteMap.induction_on generalizing vi vs with
  | hemp =>
    iintro - - - - hi hs
    ihave %hi := weak_embed_mono (sat γa) (bigSepM2_empty_left _ _) $$ hi
    ihave %hs := weak_embed_mono (sat γb) (bigSepM2_empty_right _ _) $$ hs
    subst vi vs
    rw [(bigSepM2_empty _).to_eq,(weak_embed_emp _).to_eq]
    itrivial
  | hins k m ms hk ih =>
    iintro #ht ha hb hc hi hs
    have hm : (<[k := m]>ms) !! k = some m := get?_insert_eq rfl
    icases weak_embed_mono (sat γb) (bigSepM2_delete_left hm).mp $$ hs with ⟨%w,%hw,hv,hs⟩
    icases weak_embed_mono (sat γa) (bigSepM2_delete_right hm).mp $$ hi with ⟨%u,%hu,hu',hi⟩
    simp only [delete_insert_cancel hk]
    ihave #h := r2av_combine_val _ _ _ _ _ u m w $$ ht ha hb hc hu' hv
    rw [(bigSepM2_delete hu hw).to_eq]
    isplit
    · iexact h
    iapply ih $$ ht ha hb hc hi hs

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_split_val]
theorem r2av_split_val (inja : GMap Prov Int) (injb : GMap Prov Loc)
    (γa : SatName rec_to_asmUR) (γb : SatName heap_bijUR) (γ : SatName rec_to_asmUR)
    (vi : Int) (vs : RecVal) :
    ⊢ r2a_f2i_trader (sat γ) (sat γa) -∗
      ⌈[∗map] p ↦ li ∈ inja, r2a_shared p li @ᵂ sat γa⌉ -∗
      ⌈[∗map] p ↦ li ∈ injb, heap_bij_shared p li @ᵂ sat γb⌉ -∗
      ⌈r2a_shared_auth (r2av_combine inja injb) @ᵂ sat γ⌉ -∗
      ⌈r2a_val_rel vs vi @ᵂ sat γ⌉ -∗
      ∃ vm, ⌈r2a_val_rel vm vi @ᵂ sat γa⌉ ∗ ⌈val_in_bij vm vs @ᵂ sat γb⌉ := by
  iintro ht ha hb hc hv
  cases vs with
  | ValNum z =>
    iexists (ValNum z)
    simp only [r2a_val_rel,val_in_bij]
    icases hv with %he
    isplit <;> ipureintro <;> first | exact he | trivial
  | ValBool b =>
    iexists (ValBool b)
    simp only [r2a_val_rel,val_in_bij]
    icases hv with %he
    isplit <;> ipureintro <;> first | exact he | trivial
  | ValFn f =>
    iexists (ValFn f)
    simp only [r2a_val_rel,val_in_bij]
    isplit
    · iapply r2a_f2i_trade_incl _ _ _ _ $$ ht hv
    ipureintro
    trivial
  | ValLoc l t =>
    simp only [r2a_val_rel]
    icases hv with ⟨%a,%he,hv⟩
    ihave %hl := r2a_shared_lookup _ _ _ $$ hc hv
    obtain ⟨lm,a',hb',ha',rfl⟩ := (r2av_combine_lookup_Some _ _ _ _).mp hl
    subst vi
    ihave hu := weak_embed_mono (sat γa) (bigSepM_lookup (Φ := r2a_shared) ha') $$ ha
    ihave hw := weak_embed_mono (sat γb) (bigSepM_lookup (Φ := heap_bij_shared) hb') $$ hb
    iexists (ValLoc (lm +ₗ l.2) ())
    simp only [val_in_bij,loc_in_bij,offset_loc]
    isplitl [hu]
    · iexists a'
      iframe
      ipureintro
      exact Int.add_assoc _ _ _
    iexists lm
    isplit
    · ipureintro
      rfl
    iexact hw

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_split_val_list]
theorem r2av_split_val_list (inja : GMap Prov Int) (injb : GMap Prov Loc)
    (γa : SatName rec_to_asmUR) (γb : SatName heap_bijUR) (γ : SatName rec_to_asmUR)
    (vi : List Int) (vs : List RecVal) :
    ⊢ r2a_f2i_trader (sat γ) (sat γa) -∗
      ⌈[∗map] p ↦ li ∈ inja, r2a_shared p li @ᵂ sat γa⌉ -∗
      ⌈[∗map] p ↦ li ∈ injb, heap_bij_shared p li @ᵂ sat γb⌉ -∗
      ⌈r2a_shared_auth (r2av_combine inja injb) @ᵂ sat γ⌉ -∗
      ⌈[∗list] _k ↦ x;y ∈ vs;vi, r2a_val_rel x y @ᵂ sat γ⌉ -∗
      ∃ vm : List RecVal, ⌈[∗list] _k ↦ x;y ∈ vm;vi, r2a_val_rel x y @ᵂ sat γa⌉ ∗
        ⌈[∗list] _k ↦ x;y ∈ vm;vs, val_in_bij x y @ᵂ sat γb⌉ := by
  induction vi generalizing vs with
  | nil =>
    iintro - - - - hv
    ihave %hs := weak_embed_mono (sat γ) bigSepL2_nil_inv_right $$ hv
    subst vs
    iexists ([] : List RecVal)
    simp only [bigSepL2_nil.to_eq,(weak_embed_emp _).to_eq]
    isplit <;> itrivial
  | cons i is' ih =>
    iintro #ht ha hb hc hv
    icases weak_embed_mono (sat γ) bigSepL2_cons_inv_right.mp $$ hv with ⟨%w,%ws,%hw,hv,hs⟩
    subst vs
    ihave ⟨%m,#hu,#hw⟩ := r2av_split_val _ _ _ _ _ i w $$ ht ha hb hc hv
    ihave ⟨%ms,hi,hs⟩ := ih ws $$ ht ha hb hc hs
    iexists (m::ms)
    simp only [bigSepL2_cons.to_eq,(weak_embed_sep _ _ _).to_eq]
    iframe hu hw hi hs

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_split_val_map]
theorem r2av_split_val_map {K M} [LawfulFiniteMap M K]
    (inja : GMap Prov Int) (injb : GMap Prov Loc)
    (γa : SatName rec_to_asmUR) (γb : SatName heap_bijUR) (γ : SatName rec_to_asmUR)
    (vi : M Int) (vs : M RecVal) :
    ⊢ r2a_f2i_trader (sat γ) (sat γa) -∗
      ⌈[∗map] p ↦ li ∈ inja, r2a_shared p li @ᵂ sat γa⌉ -∗
      ⌈[∗map] p ↦ li ∈ injb, heap_bij_shared p li @ᵂ sat γb⌉ -∗
      ⌈r2a_shared_auth (r2av_combine inja injb) @ᵂ sat γ⌉ -∗
      ⌈[∗map] _k ↦ x;y ∈ vi;vs, r2a_val_rel y x @ᵂ sat γ⌉ -∗
      ∃ vm : M RecVal, ⌈[∗map] _k ↦ x;y ∈ vi;vm, r2a_val_rel y x @ᵂ sat γa⌉ ∗
        ⌈[∗map] _k ↦ x;y ∈ vm;vs, val_in_bij x y @ᵂ sat γb⌉ := by
  classical
  induction vi using LawfulFiniteMap.induction_on generalizing vs with
  | hemp =>
    iintro - - - - hv
    ihave %hs := weak_embed_mono (sat γ) (bigSepM2_empty_right _ _) $$ hv
    subst vs
    iexists (∅ : M RecVal)
    simp only [(bigSepM2_empty _).to_eq,(weak_embed_emp _).to_eq]
    isplit <;> itrivial
  | hins k i is' hk ih =>
    iintro #ht ha hb hc hv
    have hi : (<[k := i]>is') !! k = some i := get?_insert_eq rfl
    icases weak_embed_mono (sat γ) (bigSepM2_delete_left hi).mp $$ hv with ⟨%w,%hw,hv,hs⟩
    simp only [delete_insert_cancel hk]
    ihave ⟨%m,#hu,#hw'⟩ := r2av_split_val _ _ _ _ _ i w $$ ht ha hb hc hv
    ihave ⟨%ms,hi,hs⟩ := ih (delete vs k) $$ ht ha hb hc hs
    iexists (<[k := m]>ms)
    isplitl [hi]
    · iapply weak_embed_emp_valid_2 (sat γa) _ (bigSepM2_insert_elim (Φ := fun _ x y => r2a_val_rel y x) (i := k)) $$ hu hi
    ihave hres := weak_embed_emp_valid_2 (sat γb) _
      (bigSepM2_insert_elim (Φ := fun _ => val_in_bij) (i := k)) $$ hw' hs
    rw [insert_delete_cancel hw]
    iexact hres

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_alloc_residual]
theorem r2av_alloc_residual (m : GMap Prov Loc) (hm : HeapState) (γa : SatName rec_to_asmUR) (γb : SatName heap_bijUR)
    (hd : (map_img (PartialMap.map Prod.fst m) : GSet Prov) ## hm.h_provs)
    (hinj : ∀ i j k, PartialMap.map Prod.fst m !! i = some k →
      PartialMap.map Prod.fst m !! j = some k → i = j)
    (hz : ∀ i k, m !! i = some k → k.2 = 0) :
    ⊢ ⌈{sat γa}⌉ -∗ ⌈{sat γb}⌉ -∗
      ⌈r2a_heapUR_inv hm @ᵂ sat γa⌉ -∗ ⌈heap_bij_inv_i hm @ᵂ sat γb⌉ ==∗
      ∃ hm', ([∗map] _k ↦ l ∈ m, r2av_residual γa γb l) ∗
        ⌈{sat γa}⌉ ∗ ⌈{sat γb}⌉ ∗
        ⌈r2a_heapUR_inv hm' @ᵂ sat γa⌉ ∗ ⌈heap_bij_inv_i hm' @ᵂ sat γb⌉ := by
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
  have reindex {M : Type} [UCMRA M] [SatG GF M] [ORA.Discrete M]
      (O : BiOwn (UPred M) heapUR) (γ : SatName M) :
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
  imod heapUR_alloc_blocks r2a_heap bs hm hdis $$ ha with ⟨ha,ha'⟩
  imodintro
  iintro hta
  iapply weak_embed_bupd_elim (sat γb) $$ htb
  imod heapUR_alloc_blocks own_heap_i bs hm hdis $$ hb with ⟨hb,hb'⟩
  imodintro
  iintro htb
  imodintro
  iexists (heap_merge (heap_from_blocks bs) hm)
  iframe hta htb ha hb
  ihave ha := reindex r2a_heap γa $$ ha'
  ihave hb := reindex own_heap_i γb $$ hb'
  ihave hp := (BiEntails.of_eq bigSepM_sep_eq_symm).mp $$ [$ha $hb]
  iapply bigSepM_impl $$ hp
  imodintro
  iintro %k %l %hl ⟨ha,hb⟩
  unfold r2av_residual
  iexists (∅ : GMap Int RecVal)
  iframe
  ipureintro
  exact hz _ _ hl

end Vertical

section Reindex

variable {PROP : Type _} [BI PROP]
local bi PROP

@[rocq_alias dimsum.examples.r2a_bij_vertical2.big_sepM_r2av_core_a_b_1]
theorem big_sepM_r2av_core_a_b_1 (inja : GMap Prov Int) (injb : GMap Prov Loc)
    (Φa : Prov → Int → PROP) (Φb : Prov → Loc → PROP) [BIAffine PROP] :
    ⊢ (∀ p₁ p₂ l₁ l₂, ⌜l₁.1 = l₂.1⌝ -∗ Φb p₁ l₁ -∗ Φb p₂ l₂ -∗ False) -∗
      ([∗map] p ↦ l ∈ r2av_core_a inja injb, Φa p l) -∗
      ([∗map] p ↦ l ∈ r2av_core_b inja injb, Φb p l) -∗
      ([∗map] p ↦ l ∈ r2av_core_b inja injb,
        Φb p l ∗ ∃ li, ⌜r2av_core_a inja injb !! l.1 = some li⌝ ∗ Φa l.1 li) := by
  iintro hf ha hb
  ihave %hinj : ⌜∀ p q (l t : Loc), l.1 = t.1 →
      r2av_core_b inja injb !! p = some l → r2av_core_b inja injb !! q = some t → p = q⌝ $$ [hf hb]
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
  obtain ⟨hb',ha'⟩ := (r2av_core_b_lookup_Some _ _ _ _).mp h
  obtain ⟨la,hla⟩ := Option.isSome_iff_exists.mp ha'
  have hc := (r2av_core_a_lookup_Some inja injb _ _).mpr ⟨hla,pb,lb,hb',rfl⟩
  refine ⟨_,la,rfl,hc,?_,fun q t hq he => hinj pb q lb t he h hq⟩
  iintro h
  iexists la
  iframe
  ipureintro
  exact hc

@[rocq_alias dimsum.examples.r2a_bij_vertical2.big_sepM_r2av_core_a_b_2]
theorem big_sepM_r2av_core_a_b_2 (inja : GMap Prov Int) (injb : GMap Prov Loc)
    (Φa : Prov → Int → PROP) (Φb : Prov → Loc → PROP) [BIAffine PROP] :
    ([∗map] p ↦ l ∈ r2av_core_b inja injb,
        Φb p l ∗ ∃ li, ⌜r2av_core_a inja injb !! l.1 = some li⌝ ∗ Φa l.1 li) ⊢
      ([∗map] p ↦ l ∈ r2av_core_a inja injb, Φa p l) ∗
      ([∗map] p ↦ l ∈ r2av_core_b inja injb, Φb p l) := by
  rw [bigSepM_sep_eq]
  iintro ⟨hb,ha⟩
  iframe hb
  iapply big_sepM_impl_rel (fun _ lb pa _ => pa = lb.1) _ Φa _ _ ?_ $$ ha
  intro pa la h
  obtain ⟨ha',pb,lb,hb',rfl⟩ := (r2av_core_a_lookup_Some _ _ _ _).mp h
  have hc := (r2av_core_b_lookup_Some inja injb pb lb).mpr ⟨hb',Option.isSome_of_eq_some ha'⟩
  refine ⟨_,_,rfl,hc,?_,fun _ _ _ he => he.symm⟩
  iintro ⟨%l,%hl,ha⟩
  obtain rfl := Option.some.inj (h.symm.trans hl)
  iexact ha

@[rocq_alias dimsum.examples.r2a_bij_vertical2.big_sepM_r2av_core_a_b]
theorem big_sepM_r2av_core_a_b (inja : GMap Prov Int) (injb : GMap Prov Loc)
    (Φa : Prov → Int → PROP) (Φb : Prov → Loc → PROP) [BIAffine PROP]
    (hf : ∀ p₁ p₂ (l₁ l₂ : Loc), l₁.1 = l₂.1 → ⊢ Φb p₁ l₁ -∗ Φb p₂ l₂ -∗ False) :
    ([∗map] p ↦ l ∈ r2av_core_a inja injb, Φa p l) ∗
      ([∗map] p ↦ l ∈ r2av_core_b inja injb, Φb p l) ⊣⊢
      ([∗map] p ↦ l ∈ r2av_core_b inja injb,
        Φb p l ∗ ∃ li, ⌜r2av_core_a inja injb !! l.1 = some li⌝ ∗ Φa l.1 li) := by
  refine ⟨?_,big_sepM_r2av_core_a_b_2 _ _ _ _⟩
  iintro ⟨ha,hb⟩
  iapply big_sepM_r2av_core_a_b_1 inja injb Φa Φb $$ [] ha hb
  iintro %p %q %l %t %he
  iapply hf p q l t he

end Reindex

section Shared
variable {GF : BundledGFunctors.{v,v,v}} [SatG GF heap_bijUR] [SatG GF rec_to_asmUR]
local bi (IProp GF)

private def blockPair (p : Prov) (a : Loc) : UPred heap_bijUR :=
  iprop(∃ (bi bs : GMap Int RecVal), ⌜a.2 = 0⌝ ∗ a.1 ↦∗hi bi ∗ p ↦∗hs bs ∗
    [∗map] _o ↦ vi;vs ∈ bi;bs, val_in_bij vi vs)

omit [SatG GF rec_to_asmUR] in
private theorem blockPairs (inj : GMap Prov Loc) (γ : SatName heap_bijUR) :
    ⌈heap_in_bij_inv inj [] @ᵂ sat (GF := GF) γ⌉ =
      [∗map] p ↦ a ∈ inj, ⌈blockPair p a @ᵂ sat (GF := GF) γ⌉ := by
  simp only [heap_in_bij_inv,blockPair,List.not_mem_nil,BI.false_or.to_eq,
    (weak_embed_big_sepM _ _ _).to_eq]

omit [SatG GF rec_to_asmUR] in
private theorem blockPairExcl (γ : SatName heap_bijUR) (p q : Prov) (l t : Loc) (he : l.1 = t.1) :
    ⊢ ⌈blockPair p l @ᵂ sat γ⌉ -∗ ⌈blockPair q t @ᵂ sat γ⌉ -∗ False := by
  unfold blockPair
  iintro ⟨%b,%_,-,hx,-⟩ ⟨%b',%_,-,hy,-⟩
  rw [he]
  ihave %hf := heapUR_block_excl own_heap_i _ _ _ $$ hx hy
  exact hf.elim

private def memPair (p : Prov) (a : Int) : UPred rec_to_asmUR :=
  iprop(∃ (bi : GMap Int Int) (bs : GMap Int RecVal), p ↦∗h bs ∗
    r2a_mem_map (PartialMap.map some (FiniteMap.kmap (a + ·) bi)) ∗
    [∗map] _o ↦ vi;vs ∈ bi;bs, r2a_val_rel vs vi)

omit [SatG GF heap_bijUR] in
private theorem memPairs (inj : GMap Prov Int) (γ : SatName rec_to_asmUR) :
    ⌈r2a_in_inj_inv inj [] @ᵂ sat (GF := GF) γ⌉ =
      [∗map] p ↦ a ∈ inj, ⌈memPair p a @ᵂ sat (GF := GF) γ⌉ := by
  simp only [r2a_in_inj_inv,memPair,List.not_mem_nil,BI.false_or.to_eq,
    (weak_embed_big_sepM _ _ _).to_eq]

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_shared_from_ab]
theorem r2av_shared_from_ab (inja : GMap Prov Int) (injb : GMap Prov Loc)
    (γa : SatName rec_to_asmUR) (γb : SatName heap_bijUR) (γ : SatName rec_to_asmUR)
    (ha : GMap Int (Option Int)) (hb hm : HeapState) :
    ⊢ r2a_f2i_trader (sat γ) (sat γa) -∗
      memUR_trader (sat γ) (sat γa) r2a_mem r2a_mem -∗
      heapUR_trader (sat γ) (sat γb) r2a_heap own_heap_s -∗
      ⌈r2a_memUR_inv ha @ᵂ sat γa⌉ -∗
      ⌈r2a_heapUR_inv hm @ᵂ sat γa⌉ -∗
      ⌈heap_bij_inv_i hm @ᵂ sat γb⌉ -∗
      ⌈heap_bij_inv_s hb @ᵂ sat γb⌉ -∗
      ⌈r2a_shared_auth inja @ᵂ sat γa⌉ -∗
      ⌈heap_bij_shared_auth injb @ᵂ sat γb⌉ -∗
      ⌈[∗map] p ↦ li ∈ r2av_combine inja injb, r2a_shared p li @ᵂ sat γ⌉ -∗
      ⌈r2a_in_inj_inv (r2av_core_a inja injb) [] @ᵂ sat γa⌉ -∗
      ⌈heap_in_bij_inv (r2av_core_b inja injb) [] @ᵂ sat γb⌉ ==∗⌈sat γ⌉
      (⌈r2a_in_inj_inv (r2av_combine inja injb) [] @ᵂ sat γ⌉ ∗
      ([∗map] _p ↦ l ∈ r2av_core_b inja injb, r2av_residual γa γb l)) ∗
    memUR_trader (sat γ) (sat γa) r2a_mem r2a_mem ∗
      heapUR_trader (sat γ) (sat γb) r2a_heap own_heap_s ∗
      ⌈r2a_memUR_inv ha @ᵂ sat γa⌉ ∗
      ⌈r2a_heapUR_inv hm @ᵂ sat γa⌉ ∗
      ⌈heap_bij_inv_i hm @ᵂ sat γb⌉ ∗
      ⌈heap_bij_inv_s hb @ᵂ sat γb⌉ ∗
      ⌈r2a_shared_auth inja @ᵂ sat γa⌉ ∗
      ⌈heap_bij_shared_auth injb @ᵂ sat γb⌉ := by
  iintro #ht hta htb hia hma hmb hsb ha hb #hc hi hs
  simp only [memPairs,blockPairs]
  ihave hp := big_sepM_r2av_core_a_b_1 inja injb
    (fun p l => iprop(⌈memPair p l @ᵂ sat γa⌉))
    (fun p l => iprop(⌈blockPair p l @ᵂ sat γb⌉)) $$ [] hi hs
  · iintro %p %q %l %t %he
    iapply blockPairExcl γb p q l t he
  ieval (simp only [r2av_combine_to_b,IrisAdapter.bigSepM_fmap,bigSepM_sep_eq_symm])
  iapply big_sepM_impl_weak_bupd_frame (sat γ) _ _ (r2av_core_b inja injb)
    iprop(memUR_trader (sat γ) (sat γa) r2a_mem r2a_mem ∗
      heapUR_trader (sat γ) (sat γb) r2a_heap own_heap_s ∗
      ⌈r2a_memUR_inv ha @ᵂ sat γa⌉ ∗
      ⌈r2a_heapUR_inv hm @ᵂ sat γa⌉ ∗
      ⌈heap_bij_inv_i hm @ᵂ sat γb⌉ ∗
      ⌈heap_bij_inv_s hb @ᵂ sat γb⌉ ∗
      ⌈r2a_shared_auth inja @ᵂ sat γa⌉ ∗
      ⌈heap_bij_shared_auth injb @ᵂ sat γb⌉)
    $$ hp [] [$hta $htb $hia $hma $hmb $hsb $ha $hb]
  iintro !> %p %l %hl ⟨hta,htb,hia,hma,hmb,hsb,ha,hb⟩ ⟨hu,%a,%ha',hv⟩
  obtain ⟨ha',_⟩ := (r2av_core_a_lookup_Some _ _ _ _).mp ha'
  unfold blockPair memPair
  icases hu with ⟨%bm,%bs,%hz,hbi,hbs,hvb⟩
  icases hv with ⟨%bi,%bn,has,hai,hva⟩
  imod heapUR_trade_block _ _ _ _ _ _ _ $$ htb hsb hbs with ⟨htb,hsb,hs⟩
  unfold r2a_mem_map
  imod memUR_trade_ptsto_big _ _ _ _ _ _ $$ hta hia hai with ⟨hta,hia,hi⟩
  ihave %h₁ := heapUR_lookup_block r2a_heap _ _ _ _ $$ hma has
  ihave %h₂ := heapUR_lookup_block own_heap_i _ _ _ _ $$ hmb hbi
  subst bm bn
  ihave #hvs := r2av_combine_val_map _ _ _ _ _ _ _ _ $$ ht ha hb hc hva hvb
  imodintro
  iframe hta htb hia hma hmb hsb ha hb
  rw [lookup_total_correct _ _ _ ha',hz,Int.add_zero]
  isplitl [hi hs]
  · iexists bi,bs
    iframe hi hs hvs
  unfold r2av_residual
  iexists (h_block hm l.1)
  iframe
  ipureintro
  exact hz

omit [SatG GF heap_bijUR] in
private theorem combinedPairs (inja : GMap Prov Int) (injb : GMap Prov Loc) (γ : SatName rec_to_asmUR) :
    ⌈r2a_in_inj_inv (r2av_combine inja injb) [] @ᵂ sat (GF := GF) γ⌉ =
      [∗map] p ↦ l ∈ r2av_core_b inja injb,
        ⌈memPair p ((inja !!! l.1) + l.2) @ᵂ sat (GF := GF) γ⌉ := by
  rw [memPairs,r2av_combine_to_b,IrisAdapter.bigSepM_fmap]

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2av_shared_to_ab]
theorem r2av_shared_to_ab (inja : GMap Prov Int) (injb : GMap Prov Loc)
    (γa : SatName rec_to_asmUR) (γb : SatName heap_bijUR) (γ : SatName rec_to_asmUR)
    (ha : GMap Int (Option Int)) (hb hm : HeapState) :
    ⊢ r2a_f2i_trader (sat γ) (sat γa) -∗
      ⌈{sat γa}⌉ -∗ ⌈{sat γb}⌉ -∗
      memUR_trader (sat γa) (sat γ) r2a_mem r2a_mem -∗
      heapUR_trader (sat γb) (sat γ) own_heap_s r2a_heap -∗
      ⌈r2a_memUR_inv ha @ᵂ sat γ⌉ -∗
      ⌈r2a_heapUR_inv hm @ᵂ sat γa⌉ -∗
      ⌈heap_bij_inv_i hm @ᵂ sat γb⌉ -∗
      ⌈r2a_heapUR_inv hb @ᵂ sat γ⌉ -∗
      ⌈[∗map] p ↦ li ∈ inja, r2a_shared p li @ᵂ sat γa⌉ -∗
      ⌈[∗map] p ↦ li ∈ injb, heap_bij_shared p li @ᵂ sat γb⌉ -∗
      ⌈r2a_shared_auth (r2av_combine inja injb) @ᵂ sat γ⌉ -∗
      ⌈r2a_in_inj_inv (r2av_combine inja injb) [] @ᵂ sat γ⌉ -∗
      ([∗map] _p ↦ l ∈ r2av_core_b inja injb, r2av_residual γa γb l) ==∗
      ∃ hm', (⌈r2a_in_inj_inv (r2av_core_a inja injb) [] @ᵂ sat γa⌉ ∗
      ⌈heap_in_bij_inv (r2av_core_b inja injb) [] @ᵂ sat γb⌉) ∗
        ⌈{sat γa}⌉ ∗ ⌈{sat γb}⌉ ∗
        memUR_trader (sat γa) (sat γ) r2a_mem r2a_mem ∗
        heapUR_trader (sat γb) (sat γ) own_heap_s r2a_heap ∗
        ⌈r2a_memUR_inv ha @ᵂ sat γ⌉ ∗
        ⌈r2a_heapUR_inv hm' @ᵂ sat γa⌉ ∗
        ⌈heap_bij_inv_i hm' @ᵂ sat γb⌉ ∗
        ⌈r2a_heapUR_inv hb @ᵂ sat γ⌉ ∗
        ⌈r2a_shared_auth (r2av_combine inja injb) @ᵂ sat γ⌉ := by
  iintro #ht hγa hγb hta htb hia hma hmb hsb #hsa #hsb' hs hi hr
  rw [combinedPairs,memPairs,blockPairs]
  rw [(big_sepM_r2av_core_a_b inja injb
    (fun p l => iprop(⌈memPair p l @ᵂ sat (GF := GF) γa⌉))
    (fun p l => iprop(⌈blockPair p l @ᵂ sat (GF := GF) γb⌉))
    (blockPairExcl γb)).to_eq]
  ihave hp := (BiEntails.of_eq bigSepM_sep_eq_symm).mp $$ [$hr $hi]
  iapply big_sepM_impl_bupd_ex_frame
    (fun hm => iprop(⌈{sat γa}⌉ ∗ ⌈{sat γb}⌉ ∗
      memUR_trader (sat γa) (sat γ) r2a_mem r2a_mem ∗
      heapUR_trader (sat γb) (sat γ) own_heap_s r2a_heap ∗
      ⌈r2a_memUR_inv ha @ᵂ sat γ⌉ ∗
      ⌈r2a_heapUR_inv hm @ᵂ sat γa⌉ ∗
      ⌈heap_bij_inv_i hm @ᵂ sat γb⌉ ∗
      ⌈r2a_heapUR_inv hb @ᵂ sat γ⌉ ∗
      ⌈r2a_shared_auth (r2av_combine inja injb) @ᵂ sat γ⌉))
    _ _ _ hm $$ hp [] [$hγa $hγb $hta $htb $hia $hma $hmb $hsb $hs]
  iintro !> %p %l %h %hl ⟨hγa,hγb,hta,htb,hia,hma,hmb,hsb,hs⟩ ⟨hr,hi⟩
  obtain ⟨hb',ha'⟩ := (r2av_core_b_lookup_Some _ _ _ _).mp hl
  obtain ⟨a,ha'⟩ := Option.isSome_iff_exists.mp ha'
  unfold blockPair memPair r2av_residual
  icases hr with ⟨%b,%hz,hbi,has⟩
  rw [lookup_total_correct _ _ _ ha',hz,Int.add_zero]
  icases hi with ⟨%bi,%bs,hs',hi,hv⟩
  ihave ⟨%bm,#hva,#hvb⟩ := r2av_split_val_map _ _ _ _ _ _ _ $$ ht hsa hsb' hs hv
  iapply weak_embed_bupd_elim (sat γa) $$ hγa
  ihave %hm := heapUR_lookup_block_prov r2a_heap _ _ _ _ $$ hma has
  imod heapUR_update_block r2a_heap bm _ _ _ $$ hma has with ⟨hma,has⟩
  unfold r2a_mem_map
  imod memUR_trade_ptsto_big _ _ _ _ _ _ $$ hta hia hi with ⟨hta,hia,hai⟩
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
    iframe hbi hbs hvb
    ipureintro
    rfl
  iexists a
  isplit
  · ipureintro
    exact (r2av_core_a_lookup_Some _ _ _ _).mpr ⟨ha',p,l,hb',rfl⟩
  iexists bi,bm
  iframe hai has hva

end Shared

section Composition
variable {GF : BundledGFunctors.{v,v,v}} [SatG GF heap_bijUR] [SatG GF rec_to_asmUR]
local bi (IProp GF)

private def verticalInv (γa : SatName rec_to_asmUR) (γb : SatName heap_bijUR) (γ : SatName rec_to_asmUR)
    (pl : Player) (sa : RecToAsmState) (_ : Unit) (sc : RecToAsmState) : IProp GF :=
  iprop(∃ (inja : GMap Prov Int) (injb : GMap Prov Loc) (inj : GMap Prov Int),
    ⌜sa = sc⌝ ∗ r2a_f2i_trader (sat γ) (sat γa) ∗ (match pl with
    | Env => iprop(⌜submap (r2av_combine inja injb) inj⌝ ∗ ∃ hm,
        ⌈[∗map] p ↦ li ∈ inj, r2a_shared p li @ᵂ sat γ⌉ ∗
        ⌈r2a_shared_auth inja @ᵂ sat γa⌉ ∗
        ⌈heap_bij_shared_auth injb @ᵂ sat γb⌉ ∗
        ⌈r2a_in_inj_inv (PartialMap.difference inja (r2av_core_a inja injb)) [] @ᵂ sat γa⌉ ∗
        ⌈heap_in_bij_inv (PartialMap.difference injb (r2av_core_b inja injb)) [] @ᵂ sat γb⌉ ∗
        ([∗map] _p ↦ l ∈ r2av_core_b inja injb, r2av_residual γa γb l) ∗
        ⌈heapUR_inv r2a_heap hm @ᵂ sat γa⌉ ∗
        ⌈heapUR_inv own_heap_i hm @ᵂ sat γb⌉ ∗
        memUR_trader (sat γa) (sat γ) r2a_mem r2a_mem ∗
        heapUR_trader (sat γb) (sat γ) own_heap_s r2a_heap)
    | Prog => iprop(⌜inj = r2av_combine inja injb⌝ ∗
        ⌈[∗map] p ↦ li ∈ inja, r2a_shared p li @ᵂ sat γa⌉ ∗
        ⌈[∗map] p ↦ li ∈ injb, heap_bij_shared p li @ᵂ sat γb⌉ ∗
        ⌈r2a_shared_auth inj @ᵂ sat γ⌉ ∗
        memUR_trader (sat γ) (sat γa) r2a_mem r2a_mem ∗
        heapUR_trader (sat γ) (sat γb) r2a_heap own_heap_s)))

private def initialAsm (mo : GMap Int (Option Int)) (hinit : GMap Prov (GMap Int RecVal))
    (ins : GSet Int) (f2i : GMap Ident Int) : UPred rec_to_asmUR :=
  iprop(r2a_mem_map mo ∗ ([∗map] p ↦ b ∈ hinit, p ↦∗h b) ∗ r2a_f2i_incl f2i ins)

private theorem verticalInit (γa : SatName rec_to_asmUR) (γb : SatName heap_bijUR) (γ : SatName rec_to_asmUR)
    (mo : GMap Int (Option Int)) (hinit : GMap Prov (GMap Int RecVal)) (ins : GSet Int) (f2i : GMap Ident Int) :
    ∀ e, pp_to_all (rec_to_asm_pre ins e (R2A [] ∅)) fun _ y =>
      ⊢ ⌈initialAsm mo hinit ins f2i ∗ y @ᵂ sat γ⌉ -∗
        ∃ xa : UPred rec_to_asmUR, ∃ xb : UPred heap_bijUR,
          ⌜satisfiable iprop(xa ∗ initialAsm mo hinit ins f2i)⌝ ∗
          ⌜satisfiable iprop(xb ∗ rec_heap_bij_init hinit)⌝ ∗
          (⌈{sat γa}⌉ -∗ ⌈{sat γb}⌉ -∗ ⌈{sat γ}⌉ -∗ ⌈xa @ᵂ sat γa⌉ -∗ ⌈xb @ᵂ sat γb⌉ ==∗
            verticalInv γa γb γ Env (R2A [] ∅) () (R2A [] ∅) ∗ ⌈y @ᵂ sat γ⌉ ∗
              ⌈{sat γa}⌉ ∗ ⌈{sat γb}⌉ ∗ ⌈{sat γ}⌉) := by
  intro e
  cases e <;> simp only [rec_to_asm_pre,pp_to_all,false_implies]
  rename_i rs mem
  intro b h ssz vs avs
  apply (pp_to_all_forall _ _).mpr
  intro r y hy
  unfold initialAsm r2a_heap_inv
  iintro ⟨⟨hi,hs,hf⟩,⟨hm,⟨hh,hj⟩,hv⟩,hy⟩
  ihave ⟨%full,%hent,#hfull⟩ := r2a_f2i_incl_to_full _ _ $$ hf
  ihave %hblocks := heapUR_lookup_block_big r2a_heap _ _ _ $$ hh hs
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
  let xa := iprop(r2a_shared_auth ∅ ∗ r2a_heapUR_inv h₀ ∗ r2a_memUR_inv mo ∗ r2a_f2i_full full)
  have hsa : satisfiable iprop(xa ∗ initialAsm mo hinit ins f2i) := by
    refine satisfiable_bmono _ _ (r2a_res_init' full) ?_
    iintro ⟨hm,hh,ha,#hf⟩
    imod memUR_alloc_big r2a_mem mo ∅ (disjoint_empty_right _) $$ hm with ⟨hm,hmo⟩
    imod heapUR_alloc_blocks r2a_heap hinit ∅ LawfulSet.disjoint_empty_right $$ hh with ⟨hh,hb⟩
    rw [Std.LawfulRightIdentity.right_id (op := heap_merge),map_union_empty]
    unfold xa h₀ initialAsm r2a_mem_map
    imodintro
    iframe hm hh ha hf hmo hb
    iapply hent $$ hf
  iexists xa,x
  isplitr
  · ipureintro
    exact hsa
  isplitr
  · ipureintro
    exact hs₀
  unfold xa x
  iintro hγa hγb hγ ⟨ha,hha,hma,hfa⟩ ⟨hb,hib,hsb⟩
  imodintro
  iframe hγa hγb hγ hm hh hj hv hy
  have hc : r2av_combine ∅ ∅ = ∅ := by
    apply LawfulPartialMap.eq_empty_iff.mpr
    intro p
    rw [r2av_combine,get?_bindAlter,get?_empty]
    rfl
  have hd {A : Type} (m : GMap Prov A) : PartialMap.difference ∅ m = ∅ := by
    apply LawfulPartialMap.eq_empty_iff.mpr
    intro p
    erw [get?_difference (m₁ := (∅ : GMap Prov A)),get?_empty]
    split <;> rfl
  have he : r2av_core_b ∅ ∅ = ∅ := by
    apply LawfulPartialMap.eq_empty_iff.mpr
    intro p
    rw [r2av_core_b_lookup_None,get?_empty]
    simp
  unfold verticalInv
  iexists (∅ : GMap Prov Int),(∅ : GMap Prov Loc),(∅ : GMap Prov Int)
  isplit
  · ipureintro
    rfl
  isplitl [hfa]
  · iapply r2a_f2i_trader_init _ _ full $$ hfull hfa
  isplit
  · ipureintro
    rw [hc]
    exact fun _ _ h => h
  iexists h₀
  simp only [hd,he,heap_in_bij_inv,r2a_in_inj_inv,r2a_heapUR_inv,heap_bij_inv_i,bigSepM_empty.to_eq,(weak_embed_emp _).to_eq]
  iframe ha hb hha hib
  isplitl [hma hi]
  · unfold r2a_mem_map
    iapply memUR_trader_init _ _ _ _ mo $$ hma hi
  iapply heapUR_trader_init_blocks _ _ _ _ hinit $$ hsb hs

private theorem verticalDisjoint (γb : SatName heap_bijUR) (γ : SatName rec_to_asmUR) (h : HeapState)
    (inj : GMap Prov Int) (rest : GMap Prov Loc) :
    ⊢ ⌈{sat γb}⌉ -∗ heapUR_trader (sat γb) (sat γ) own_heap_s r2a_heap -∗
      ⌈r2a_heapUR_inv h @ᵂ sat γ⌉ -∗ ⌈r2a_in_inj_inv inj [] @ᵂ sat γ⌉ -∗
      ⌈heap_in_bij_inv rest [] @ᵂ sat γb⌉ -∗ ⌜(FiniteMap.dom_set inj : GSet Prov) ## (FiniteMap.dom_set rest : GSet Prov)⌝ := by
  iintro ht htb hh hi hr
  ihave %hno : ⌜∀ p a b, inj !! p = some a → rest !! p = some b → False⌝ $$ [ht htb hh hi hr]
  · iintro %p %a %b %ha %hb
    ihave ⟨%_,%u,-,hu,-⟩ := r2a_in_inj_inv_borrow p a [] inj (by simp) ha $$ hi
    ihave ⟨%_,%w,%_,-,-,hw,-⟩ := heap_in_bij_inv_borrow p b [] rest (by simp) hb $$ hr
    iapply bupd_elim
    iapply weak_embed_bupd_elim (sat γb) $$ ht
    imod heapUR_trade_block _ _ _ _ _ _ _ $$ htb hh hu with ⟨-,-,hu⟩
    ihave %he := heapUR_block_excl own_heap_s p u w $$ hu hw
    exact he.elim
  ipureintro
  rintro p ⟨ha,hb⟩
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (mem_dom_set.mp ha)
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (mem_dom_set.mp hb)
  exact hno p a b ha hb

private theorem growResidual (γa : SatName rec_to_asmUR) (γb : SatName heap_bijUR) (hm : HeapState)
    (inj inja : GMap Prov Int) (injb : GMap Prov Loc)
    (X : GSet Prov) (hx : (map_img (PartialMap.map Prod.fst injb) : GSet Prov) ⊆ X)
    (hh : hm.h_provs ⊆ X) :
    let newCore := r2av_core_b (r2av_proj_a inj inja injb X) (r2av_proj_b inj inja injb X);
    ⊢ ⌈{sat γa}⌉ -∗ ⌈{sat γb}⌉ -∗ ⌈r2a_heapUR_inv hm @ᵂ sat γa⌉ -∗
      ⌈heap_bij_inv_i hm @ᵂ sat γb⌉ -∗
      ([∗map] _p ↦ l ∈ r2av_core_b inja injb, r2av_residual γa γb l) ==∗
      ∃ hm', ([∗map] _p ↦ l ∈ newCore, r2av_residual γa γb l) ∗ ⌈{sat γa}⌉ ∗ ⌈{sat γb}⌉ ∗
        ⌈r2a_heapUR_inv hm' @ᵂ sat γa⌉ ∗ ⌈heap_bij_inv_i hm' @ᵂ sat γb⌉ := by
  intro newCore
  let old := r2av_core_b inja injb
  let m := PartialMap.difference newCore old
  have hf (i k : Prov) (hi : PartialMap.map Prod.fst m !! i = some k) : F inj X !! i = some k := by
    rw [get?_map,Option.map_eq_some_iff] at hi
    obtain ⟨l,hl,rfl⟩ := hi
    exact (r2av_core_b_proj_fresh _ _ _ _ _ _ hx hl).1
  have hd : (map_img (PartialMap.map Prod.fst m) : GSet Prov) ## hm.h_provs := by
    rintro p ⟨hp,h⟩
    obtain ⟨i,hi⟩ := elem_of_map_img.mp hp
    exact (fresh_map_lookup_Some _ _ _ _ (hf i p hi)).2 (hh p h)
  iintro hγa hγb ha hb hs
  imod r2av_alloc_residual m hm γa γb hd
    (fun i j k hi hj => fresh_map_bij _ _ _ _ _ (hf i k hi) (hf j k hj))
    (fun i l hl => (r2av_core_b_proj_fresh _ _ _ _ _ _ hx hl).2)
    $$ hγa hγb ha hb with ⟨%hm',hs',hγa,hγb,ha,hb⟩
  imodintro
  iexists hm'
  iframe hγa hγb ha hb
  ihave hp := big_sepM_union_2 _ old m (fun _ _ => inferInstance) $$ hs hs'
  have he : old ∪ₘ m = newCore := union_difference_cancel (r2av_core_b_proj_subseteq _ _ _ _)
  rw [← he]
  iexact hp

private theorem verticalPre (γa : SatName rec_to_asmUR) (γb : SatName heap_bijUR) (γ : SatName rec_to_asmUR) (ins : GSet Int) :
    ∀ (sa : RecToAsmState) (sb : Unit) (sc : RecToAsmState) e,
    pp_to_all (rec_to_asm_pre ins e sc) (fun r y =>
      ⊢ ⌈{sat γa}⌉ -∗ ⌈{sat γb}⌉ -∗ ⌈{sat γ}⌉ -∗ ⌈y @ᵂ sat γ⌉ -∗
        verticalInv γa γb γ Env sa sb sc ==∗
        pp_to_ex_bi (sat γa) (rec_to_asm_pre ins e sa) (fun ra =>
        pp_to_ex_bi (sat γb) (rec_heap_bij_pre ra.1 sb) (fun rb =>
        iprop(⌜r.1 = rb.1⌝ ∗ verticalInv γa γb γ Prog ra.2 rb.2 r.2 ∗
          ⌈{sat γa}⌉ ∗ ⌈{sat γb}⌉ ∗ ⌈{sat γ}⌉)))) := by
  intro sa sb sc e
  cases e <;> simp only [rec_to_asm_pre,pp_to_all,false_implies]
  rename_i rs mem
  intro call h ssz vs avs
  apply (pp_to_all_forall _ _).mpr
  intro r y hy
  simp only [verticalInv,r2a_mem_inv,r2a_heap_inv,r2a_in_inj]
  iintro hγa hγb hγ ⟨⟨⟨hstack,hi⟩,⟨hs,%inj,hsh,hij⟩,hv⟩,hy⟩
    ⟨%a,%b,%c,%heq,#ht,%hle,%hm,hc,ha,hb,hra,hrb,hr,hma,hmb,hta,htb⟩
  subst sc
  ihave %hlen := weak_embed_mono (sat γ) bigSepL2_length $$ hv
  ihave %hsub := r2a_shared_lookup_big _ _ $$ hsh hc
  ihave %hd := verticalDisjoint _ _ _ _ _ $$ hγb htb hs hij hrb
  let X := (FiniteMap.dom_set a : GSet Prov) ∪
    (map_img (PartialMap.map Prod.fst b) : GSet Prov) ∪ hm.h_provs
  let a' := r2av_proj_a inj a b X
  let b' := r2av_proj_b inj a b X
  have hx : (FiniteMap.dom_set a : GSet Prov) ⊆ X :=
    fun _ hp => mem_union.mpr (.inl (mem_union.mpr (.inl hp)))
  have hy : (map_img (PartialMap.map Prod.fst b) : GSet Prov) ⊆ X :=
    fun _ hp => mem_union.mpr (.inl (mem_union.mpr (.inr hp)))
  have hh : hm.h_provs ⊆ X := fun _ hp => mem_union.mpr (.inr hp)
  have he : inj = r2av_combine a' b' := r2av_combine_proj inj a b X
    (fun p l h => hsub _ _ (hle p l h)) hd hx hy
  rw [he]
  iapply weak_embed_bupd_elim (sat γb) $$ hγb
  imod heap_bij_shared_alloc_big b b' (r2av_proj_b_subseteq _ _ _ _) $$ hb with ⟨hb,#hbs⟩
  imodintro
  iintro hγb
  iapply weak_embed_bupd_elim (sat γa) $$ hγa
  imod r2a_shared_alloc_big a a' (r2av_proj_a_subseteq _ _ _ _) $$ ha with ⟨ha,#has⟩
  imodintro
  iintro hγa
  imod growResidual γa γb hm inj a b X hy hh $$ hγa hγb hma hmb hr with ⟨%hm',hr,hγa,hγb,hma,hmb⟩
  imod r2av_shared_to_ab a' b' γa γb γ _ _ hm' $$ ht hγa hγb hta htb hi hma hmb hs has hbs hsh hij hr
    with ⟨%hm'',⟨hca,hcb⟩,hγa,hγb,hta,htb,hi,hma,hmb,hs,hsh⟩
  ihave hra := r2a_in_inj_inv_combine _ _ $$ hra hca
  ihave hrb := heap_in_bij_inv_combine _ _ $$ hrb hcb
  rw [r2av_recombine_a a b a' b' inj X rfl rfl,r2av_recombine_b a b a' b' inj X rfl rfl hx]
  ihave ⟨%vm,#hva,#hvb⟩ := r2av_split_val_list _ _ _ _ _ _ _ $$ ht has hbs hsh hv
  ihave %hmv := weak_embed_mono (sat γa) bigSepL2_length $$ hva
  iapply weak_embed_bupd_elim (sat γb) $$ hγb
  imod heapUR_trader_switch _ _ _ _ _ $$ htb hs with ⟨htb,hs⟩
  imodintro
  iintro hγb
  iapply weak_embed_bupd_elim (sat γa) $$ hγa
  imod r2a_mem_stack_trade _ _ _ _ _ $$ hta hi hstack with ⟨hta,hi,hstack⟩
  imod memUR_trader_switch _ _ _ _ _ $$ hta hi with ⟨hta,hi⟩
  imodintro
  iintro hγa
  imodintro
  simp only [pp_to_ex_bi]
  iexists call,hm'',ssz,vm,avs
  isplitl [hstack hi hma ha hra]
  · unfold r2a_memUR_inv
    iframe hstack hi hma hva
    iexists a'
    iframe
  cases call <;> simp only [reduceCtorEq,↓reduceIte,pp_to_ex] at hy
  case' false =>
    obtain ⟨v,av,⟨rfl,rfl⟩,old,cs,hcs,hret,rfl,rfl⟩ := hy
    obtain ⟨u,rfl⟩ : ∃ u, vm = [u] := ⟨_,list_to_singleton vm hmv⟩
    simp only [reduceCtorEq,↓reduceIte,pp_to_ex_bi,rec_heap_bij_pre,heap_of_event,vals_of_event]
    iexists u,av
    isplit
    · ipureintro
      exact ⟨rfl,rfl⟩
    iexists old,cs
    isplit
    · ipureintro
      exact hcs
    isplit
    · ipureintro
      exact hret
    iexists [v],h
  case' true =>
    obtain ⟨f,hargs,hin,hout,rfl,rfl⟩ := hy
    simp only [↓reduceIte,pp_to_ex_bi,rec_heap_bij_pre,heap_of_event,vals_of_event]
    iexists f
    isplit
    · ipureintro
      exact hargs
    isplit
    · ipureintro
      exact hin
    isplitl [hy]
    · icases hy with ⟨hf,-⟩
      iapply r2a_f2i_trade_incl _ _ _ _ $$ ht hf
    isplit
    · ipureintro
      exact hout
    iexists vs,h
  all_goals
    simp only [heap_bij_inv,heap_in_bij,heap_bij_inv_s,event_set_vals_heap,List.getElem?_cons_zero,Option.getD_some]
    iframe hmb hs hvb hγa hγb hγ
    isplitl [hb hrb]
    · iexists b'
      iframe
    iexists a',b',(r2av_combine a' b')
    iframe ht has hbs hsh hta htb
    ipureintro
    rfl

private theorem verticalPost (γa : SatName rec_to_asmUR) (γb : SatName heap_bijUR) (γ : SatName rec_to_asmUR) (ins : GSet Int) :
    ∀ (sa : RecToAsmState) (sb : Unit) (sc : RecToAsmState) e,
    pp_to_all (rec_heap_bij_post e sb) (fun rb yb =>
      pp_to_all (rec_to_asm_post ins rb.1 sa) (fun ra ya =>
        ⊢ ⌈{sat γa}⌉ -∗ ⌈{sat γb}⌉ -∗ ⌈{sat γ}⌉ -∗ ⌈ya @ᵂ sat γa⌉ -∗ ⌈yb @ᵂ sat γb⌉ -∗
          verticalInv γa γb γ Prog sa sb sc ==∗
          pp_to_ex_bi (sat γ) (rec_to_asm_post ins e sc) (fun r =>
          iprop(⌜r.1 = ra.1⌝ ∗ verticalInv γa γb γ Env ra.2 rb.2 r.2 ∗
            ⌈{sat γa}⌉ ∗ ⌈{sat γb}⌉ ∗ ⌈{sat γ}⌉)))) := by
  intro sa sb sc e
  simp only [rec_heap_bij_post,rec_to_asm_post,pp_to_all]
  intro vm hm rs mem ssz avs
  apply (pp_to_all_forall _ _).mpr
  intro r y hy
  simp only [verticalInv,r2a_mem_inv]
  iintro hγa hγb hγ ⟨⟨⟨hstack,hi⟩,hia,hva⟩,hy⟩ ⟨⟨hib,hvb⟩,-⟩
    ⟨%a,%b,%inj,%heq,#ht,%he,hsa,hsb,hs,hta,htb⟩
  subst sc
  ihave %hlen := weak_embed_mono (sat γb) bigSepL2_length $$ hvb
  rw [heap_of_event_event_set_vals_heap,vals_of_event_event_set_vals_heap _ _ _ hlen]
  unfold heap_bij_inv heap_in_bij r2a_heap_inv r2a_in_inj
  icases hia with ⟨hma,%a',ha,hij⟩
  icases hib with ⟨hhb,hh,%b',hb,hij'⟩
  ihave %ha' := r2a_shared_lookup_big _ _ $$ ha hsa
  ihave %hb' := heap_bij_shared_lookup_big _ _ $$ hb hsb
  subst inj
  iapply weak_embed_bupd_elim (sat γ) $$ hγ
  imod r2a_shared_alloc_big _ (r2av_combine a' b') (r2av_combine_subseteq _ _ _ _ ha' hb') $$
    hs with ⟨hs,#hsh⟩
  imodintro
  iintro hγ
  icases weak_embed_mono (sat γa) (r2a_in_inj_inv_split _ _ (r2av_core_a_subseteq a' b')).mp $$ hij
    with ⟨hca,hra⟩
  icases weak_embed_mono (sat γb) (heap_in_bij_inv_split _ _ (r2av_core_b_subseteq a' b')).mp $$ hij'
    with ⟨hcb,hrb⟩
  iapply weak_embed_bupd_elim (sat γ) $$ hγ
  imod r2av_shared_from_ab a' b' γa γb γ _ _ hm $$ ht hta htb hi hma hhb hh ha hb hsh hca hcb
    with ⟨⟨hij,hr⟩,hta,htb,hi,hma,hhb,hh,ha,hb⟩
  ihave #hv := r2av_combine_val_list _ _ _ _ _ _ _ _ $$ ht ha hb hsh hva hvb
  imod r2a_mem_stack_trade _ _ _ _ _ $$ hta hi hstack with ⟨hta,hi,hstack⟩
  imod memUR_trader_switch _ _ _ _ _ $$ hta hi with ⟨hta,hi⟩
  imod heapUR_trader_switch _ _ _ _ _ $$ htb hh with ⟨htb,hh⟩
  imodintro
  iintro hγ
  imodintro
  simp only [pp_to_ex_bi]
  iexists rs,mem,ssz,avs
  isplitl [hi hh hstack hs hij]
  · simp only [r2a_memUR_inv,r2a_heapUR_inv]
    iframe hi hh hstack hv
    iexists (r2av_combine a' b')
    iframe
  cases e <;> simp only [event_set_vals_heap,pp_to_ex] at hy <;> simp only [pp_to_ex_bi]
  case' ERCall =>
    obtain ⟨harg,hout,hin,hscr,rfl,rfl⟩ := hy
    isplit
    · ipureintro
      exact harg
    isplit
    · ipureintro
      exact hout
    isplitl [hy]
    · icases hy with ⟨hf,-⟩
      ihave hft := r2a_f2i_trader_switch _ _ $$ ht
      iapply r2a_f2i_trade_incl _ _ _ _ $$ hft hf
    isplit
    · ipureintro
      exact hin
    isplit
    · ipureintro
      exact hscr
  case' ERReturn =>
    obtain ⟨old,cs,hcs,hret,hscr,rfl,rfl⟩ := hy
    iexists old,cs
    isplit
    · ipureintro
      exact hcs
    isplit
    · ipureintro
      exact hret
    isplit
    · ipureintro
      exact hscr
  all_goals
    isplit
    · ipureintro
      rfl
    iframe hγa hγb hγ
    iexists a',b',(r2av_combine a' b')
    isplit
    · ipureintro
      rfl
    iframe ht
    isplit
    · ipureintro
      exact fun _ _ h => h
    iexists hm
    simp only [r2a_heapUR_inv,heap_bij_inv_i]
    iframe hsh ha hb hra hrb hr hma hhb hta htb

end Composition

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2a_bij_vertical]
theorem r2a_bij_vertical (m : Module.{s,0} rec_event) (moinit : GMap Int (Option Int))
    (hinit : GMap Prov (GMap Int RecVal)) [VisNoAng m.m_trans] (ins : GSet Int) (f2i : GMap Ident Int) :
    trefines (rec_to_asm ins f2i moinit hinit (rec_heap_bij hinit m))
      (rec_to_asm ins f2i moinit hinit m) := by
  letI : ∀ x : heap_bijUR, CoreCancelable x :=
    fun x => prod_total_core_cancelable x (h₂ := prod_total_core_cancelable _)
  letI : ∀ x : rec_to_asmUR, CoreCancelable x :=
    fun x => prod_total_core_cancelable x (h₂ := prod_total_core_cancelable _ (h₂ := prod_total_core_cancelable _))
  apply mod_prepost_combine_bi m (rec_to_asm_pre ins) (rec_to_asm_post ins)
    rec_heap_bij_pre rec_heap_bij_post (rec_to_asm_pre ins) (rec_to_asm_post ins) (R2A [] ∅) () (R2A [] ∅)
    (initialAsm moinit hinit ins f2i) (rec_heap_bij_init hinit) (initialAsm moinit hinit ins f2i)
  let sig := IrisAdapter.toBundled («satΣ» heap_bijUR ++ «satΣ» rec_to_asmUR)
  haveI : SatG sig heap_bijUR := inferInstanceAs
    (SatG (IrisAdapter.toBundled («satΣ» heap_bijUR ++ «satΣ» rec_to_asmUR)) heap_bijUR)
  haveI : SatG sig rec_to_asmUR := inferInstanceAs
    (SatG (IrisAdapter.toBundled («satΣ» heap_bijUR ++ «satΣ» rec_to_asmUR)) rec_to_asmUR)
  refine ⟨sig,inferInstance,inferInstance,inferInstance,?_⟩
  intro γa γb γ
  exact ⟨verticalInv γa γb γ,verticalInit γa γb γ moinit hinit ins f2i,
    verticalPre γa γb γ ins,verticalPost γa γb γ ins⟩

@[rocq_alias dimsum.examples.r2a_bij_vertical2.r2a_bij_vertical_N]
theorem r2a_bij_vertical_N (m : Module.{s,0} rec_event) (moinit : GMap Int (Option Int))
    (hinit : GMap Prov (GMap Int RecVal)) [VisNoAng m.m_trans] (ins : GSet Int) (f2i : GMap Ident Int)
    (n : Nat) :
    trefines (rec_to_asm ins f2i moinit hinit (rec_heap_bij_N n hinit m))
      (rec_to_asm ins f2i moinit hinit m) := by
  induction n with
  | zero => exact trefines.refl _
  | succ n ih => exact trefines.trans (r2a_bij_vertical (rec_heap_bij_N n hinit m) moinit hinit ins f2i) ih

end DimSum.Examples
