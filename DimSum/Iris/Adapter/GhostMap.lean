/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Сухарик (@suhr)
Adapted from Instances/Lib/GhostMap.lean at dd3afcc7 for use with ConstantG.
See LICENSE.iris-lean and NOTICE.iris-lean.
-/
module

public import DimSum.Iris.Adapter.Constant
public import Iris.Algebra.HeapView

/-! Ghost maps stored in a signature at a different universe level. -/

@[expose] public section

namespace DimSum.IrisAdapter.GhostMap
open Iris Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap Iris.HeapView
  Iris.Algebra Iris.ORA Iris.BI Iris.BI.BIBase Iris.OFE
local stepindex Nat
universe u v w t
variable {GF : BundledGFunctors.{u,u,u}}
local bi (IProp GF)

private theorem bigOpM_constantOwn {A : Type v} [UCMRA A] [c : ConstantG GF A]
    {K : Type w} {B : Type _} {M : Type _ → Type t} [LawfulFiniteMap M K]
    (γ : GName) (g : K → B → A) (m : M B) :
    constantOwn γ ([^ op map] k ↦ x ∈ m, g k x) ⊢ [∗map] k ↦ x ∈ m, constantOwn γ (g k x) := by
  letI : MonoidHomomorphism (op (α := A)) sep unit iprop(emp) Entails (constantOwn (GF := GF) γ) :=
    { rel_refl := .rfl
      rel_trans := .trans
      op_proper := sep_mono
      map_ne := ⟨fun _ _ _ he =>
        (iOwn_ne (GF := GF) (F := constantRF c.Carrier) (E := c.elem) (τ := γ)).ne
          ((c.store_dist _ _ _).mpr he)⟩
      map_op := constantOwn_op.mp
      map_unit := affine }
  exact BigOpM.bigOpM_hom g m

abbrev Carrier (K : Type w) (V : Type v) (H : Type v → Type t) [LawfulFiniteMap H K] :=
  HeapView K (Agree (DiscreteO V)) H

@[rocq_alias iris.base_logic.lib.ghost_map.ghost_mapG]
abbrev GhostMapG (GF : BundledGFunctors.{u,u,u}) (K : Type w) (V : Type v)
    (H : Type v → Type t) [LawfulFiniteMap H K] := ConstantG GF (Carrier K V H)

variable {K : Type w} {V : Type v} {H : Type v → Type t} [LawfulFiniteMap H K]
  [GhostMapG GF K V H]

@[rocq_alias iris.base_logic.lib.ghost_map.ghost_map_auth]
def ghost_map_auth (γ : GName) (dq : DFrac) (m : H V) : IProp GF :=
  constantOwn γ (HeapView.Auth dq (PartialMap.map (fun x => toAgree (DiscreteO.mk x)) m))

@[rocq_alias iris.base_logic.lib.ghost_map.ghost_map_elem]
def ghost_map_elem (γ : GName) (dq : DFrac) (k : K) (v : V) : IProp GF :=
  constantOwn γ (Frag (H := H) k dq (toAgree (DiscreteO.mk v)))

local notation "frag" => ghost_map_elem (H := H)

@[rocq_alias iris.base_logic.lib.ghost_map.ghost_map_elem_valid_2]
theorem ghost_map_elem_valid_2 (γ : GName) (k : K) (dq₁ dq₂ : DFrac) (v₁ v₂ : V) :
    frag γ dq₁ k v₁ ∗ frag γ dq₂ k v₂ ⊢ ✓ (dq₁ • dq₂) ∧ ⌜v₁ = v₂⌝ := by
  unfold ghost_map_elem
  refine constantOwn_cmraValid_op.trans ?_
  iintro %hv
  obtain ⟨vdq,va⟩ := frag_op_valid_iff.mp hv
  ipureintro
  exact ⟨vdq,congrArg (·.car) (toAgree_op_valid_iff_eq.mp va)⟩

@[rocq_alias iris.base_logic.lib.ghost_map.ghost_map_alloc]
theorem ghost_map_alloc [DecidableEq K] (m : H V) :
    ⊢ |==> ∃ γ, ghost_map_auth γ (.own 1) m ∗ [∗map] k ↦ v ∈ m, frag γ (.own 1) k v := by
  unfold ghost_map_auth ghost_map_elem
  imod constantOwn_alloc (HeapView.Auth (DFrac.own 1) (V := Agree (DiscreteO V)) (∅ : H _))
    (by simpa only [auth_valid_iff] using DFrac.valid_own_one) with ⟨%γ,h⟩
  iexists γ
  iapply BIUpdate.mono <| sep_mono_right <| bigOpM_constantOwn γ _ m
  iapply BIUpdate.mono <| constantOwn_op.mp
  iapply constantOwn_update $$ h
  have ha := update_big_alloc _ (PartialMap.map (fun x : V => toAgree (DiscreteO.mk x)) m) _
    (disjoint_empty_right _) DFrac.valid_own_one (all_map fun _ _ => Agree.toAgree_valid)
  rw [union_empty_right,BigOpM.bigOpM_map_eq] at ha
  exact ha

@[rocq_alias iris.base_logic.lib.ghost_map.ghost_map_lookup]
theorem ghost_map_lookup {γ dq} {m : H V} {k : K} {dq' v} :
    ⊢ ghost_map_auth γ dq m -∗ frag γ dq' k v -∗ ⌜get? m k = some v⌝ := by
  unfold ghost_map_auth ghost_map_elem
  iintro ha hf
  ihave %hv := constantOwn_cmraValid_op $$ [$ha $hf]
  ipureintro
  obtain ⟨av,_,_,h_av,_,h⟩ := auth_op_frag_valid_total_discrete_iff hv
  cases h₂ : get? m k <;> grind [LawfulPartialMap.get?_map,Agree.toAgree_included]

@[rocq_alias iris.base_logic.lib.ghost_map.ghost_map_update]
theorem ghost_map_update {γ} {m : H V} {k : K} {v : V} (w : V) :
    ⊢ ghost_map_auth γ (.own 1) m -∗ frag γ (.own 1) k v ==∗
      ghost_map_auth γ (.own 1) (PartialMap.insert m k w) ∗ frag γ (.own 1) k w := by
  unfold ghost_map_auth ghost_map_elem
  rw [map_insert]
  iintro ha hf
  iapply BIUpdate.mono <| constantOwn_op.mp
  iapply constantOwn_update_op (update_replace Agree.toAgree_valid) $$ [$ha $hf]

@[rocq_alias iris.base_logic.lib.ghost_map.ghost_map_lookup_big]
theorem ghost_map_lookup_big {γ dq} {m : H V} {dq'} (m₀ : H V) :
    ⊢ ghost_map_auth γ dq m -∗ ([∗map] k ↦ v ∈ m₀, frag γ dq' k v) -∗ ⌜m₀ ⊆ m⌝ := by
  iintro ha hf
  simp only [Subset,submap]
  iintro %k %v %he
  iapply ghost_map_lookup $$ ha [hf]
  iapply BigSepM.bigSepM_lookup he $$ hf

end DimSum.IrisAdapter.GhostMap
