/-
DimSum, dimsum/product_srefines.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
public import DimSum.SRefines
public import DimSum.Filter
public import DimSum.Product
import DimSum.Axioms

/-! Set refinement example for the filtered product and the two unfinished relations. -/

@[expose] public section

namespace DimSum

namespace product_example

@[rocq_alias dimsum.core.product_srefines.product_example.prod_mod1_step]
inductive prod_mod1_step : Nat → Option Nat → (Nat → Prop) → Prop where
  | PM1S0 : prod_mod1_step 0 none (fun σ => σ = 1 ∨ σ = 4)
  | PM1S1 : prod_mod1_step 1 (some 1) (· = 2)
  | PM1S2 : prod_mod1_step 2 (some 3) (· = 3)
  | PM1S4 : prod_mod1_step 4 (some 2) (· = 5)
  | PM1S5 : prod_mod1_step 5 (some 4) (· = 6)

attribute [rocq_alias dimsum.core.product_srefines.product_example.PM1S0] prod_mod1_step.PM1S0
attribute [rocq_alias dimsum.core.product_srefines.product_example.PM1S1] prod_mod1_step.PM1S1
attribute [rocq_alias dimsum.core.product_srefines.product_example.PM1S2] prod_mod1_step.PM1S2
attribute [rocq_alias dimsum.core.product_srefines.product_example.PM1S4] prod_mod1_step.PM1S4
attribute [rocq_alias dimsum.core.product_srefines.product_example.PM1S5] prod_mod1_step.PM1S5
export prod_mod1_step (PM1S0 PM1S1 PM1S2 PM1S4 PM1S5)

@[rocq_alias dimsum.core.product_srefines.product_example.prod_mod1_trans]
abbrev prod_mod1_trans : ModTrans Nat := ⟨prod_mod1_step⟩

@[rocq_alias dimsum.core.product_srefines.product_example.prod_mod1]
abbrev prod_mod1 : Module Nat := ⟨prod_mod1_trans,0⟩

@[rocq_alias dimsum.core.product_srefines.product_example.prod_modA_step]
inductive prod_modA_step : Nat → Option Nat → (Nat → Prop) → Prop where
  | PMAS0 : prod_modA_step 0 (some 10) (· = 1)
  | PMAS11 : prod_modA_step 1 none (· = 2)
  | PMAS12 : prod_modA_step 1 none (· = 5)
  | PMAS2 : prod_modA_step 2 (some 1) (· = 3)
  | PMAS3 : prod_modA_step 3 (some 11) (· = 4)
  | PMAS5 : prod_modA_step 5 (some 2) (· = 6)
  | PMAS6 : prod_modA_step 6 (some 11) (· = 7)

attribute [rocq_alias dimsum.core.product_srefines.product_example.PMAS0] prod_modA_step.PMAS0
attribute [rocq_alias dimsum.core.product_srefines.product_example.PMAS11] prod_modA_step.PMAS11
attribute [rocq_alias dimsum.core.product_srefines.product_example.PMAS12] prod_modA_step.PMAS12
attribute [rocq_alias dimsum.core.product_srefines.product_example.PMAS2] prod_modA_step.PMAS2
attribute [rocq_alias dimsum.core.product_srefines.product_example.PMAS3] prod_modA_step.PMAS3
attribute [rocq_alias dimsum.core.product_srefines.product_example.PMAS5] prod_modA_step.PMAS5
attribute [rocq_alias dimsum.core.product_srefines.product_example.PMAS6] prod_modA_step.PMAS6
export prod_modA_step (PMAS0 PMAS11 PMAS12 PMAS2 PMAS3 PMAS5 PMAS6)

@[rocq_alias dimsum.core.product_srefines.product_example.prod_modA_trans]
abbrev prod_modA_trans : ModTrans Nat := ⟨prod_modA_step⟩

@[rocq_alias dimsum.core.product_srefines.product_example.prod_modA]
abbrev prod_modA : Module Nat := ⟨prod_modA_trans,0⟩

@[rocq_alias dimsum.core.product_srefines.product_example.prod_modB_step]
inductive prod_modB_step : Nat → Option Nat → (Nat → Prop) → Prop where
  | PMBS0 : prod_modB_step 0 none (fun σ => σ = 1 ∨ σ = 5)
  | PMBS1 : prod_modB_step 1 (some 10) (· = 2)
  | PMBS2 : prod_modB_step 2 (some 11) (· = 3)
  | PMBS3 : prod_modB_step 3 (some 3) (· = 4)
  | PMBS5 : prod_modB_step 5 (some 10) (· = 6)
  | PMBS6 : prod_modB_step 6 (some 11) (· = 7)
  | PMBS7 : prod_modB_step 7 (some 4) (· = 8)

attribute [rocq_alias dimsum.core.product_srefines.product_example.PMBS0] prod_modB_step.PMBS0
attribute [rocq_alias dimsum.core.product_srefines.product_example.PMBS1] prod_modB_step.PMBS1
attribute [rocq_alias dimsum.core.product_srefines.product_example.PMBS2] prod_modB_step.PMBS2
attribute [rocq_alias dimsum.core.product_srefines.product_example.PMBS3] prod_modB_step.PMBS3
attribute [rocq_alias dimsum.core.product_srefines.product_example.PMBS5] prod_modB_step.PMBS5
attribute [rocq_alias dimsum.core.product_srefines.product_example.PMBS6] prod_modB_step.PMBS6
attribute [rocq_alias dimsum.core.product_srefines.product_example.PMBS7] prod_modB_step.PMBS7
export prod_modB_step (PMBS0 PMBS1 PMBS2 PMBS3 PMBS5 PMBS6 PMBS7)

@[rocq_alias dimsum.core.product_srefines.product_example.prod_modB_trans]
abbrev prod_modB_trans : ModTrans Nat := ⟨prod_modB_step⟩

@[rocq_alias dimsum.core.product_srefines.product_example.prod_modB]
abbrev prod_modB : Module Nat := ⟨prod_modB_trans,0⟩

@[rocq_alias dimsum.core.product_srefines.product_example.prod_modB'_step]
inductive prod_modB'_step : Nat → Option Nat → (Nat → Prop) → Prop where
  | PMB'S0 : prod_modB'_step 0 (some 10) (· = 1)
  | PMB'S1 : prod_modB'_step 1 (some 11) (· = 2)
  | PMB'S2 : prod_modB'_step 2 none (fun σ => σ = 3 ∨ σ = 5)
  | PMB'S3 : prod_modB'_step 3 (some 3) (· = 4)
  | PMB'S5 : prod_modB'_step 5 (some 4) (· = 6)

attribute [rocq_alias dimsum.core.product_srefines.product_example.PMB'S0] prod_modB'_step.PMB'S0
attribute [rocq_alias dimsum.core.product_srefines.product_example.PMB'S1] prod_modB'_step.PMB'S1
attribute [rocq_alias dimsum.core.product_srefines.product_example.PMB'S2] prod_modB'_step.PMB'S2
attribute [rocq_alias dimsum.core.product_srefines.product_example.PMB'S3] prod_modB'_step.PMB'S3
attribute [rocq_alias dimsum.core.product_srefines.product_example.PMB'S5] prod_modB'_step.PMB'S5
export prod_modB'_step (PMB'S0 PMB'S1 PMB'S2 PMB'S3 PMB'S5)

@[rocq_alias dimsum.core.product_srefines.product_example.prod_modB'_trans]
abbrev prod_modB'_trans : ModTrans Nat := ⟨prod_modB'_step⟩

@[rocq_alias dimsum.core.product_srefines.product_example.prod_modB']
abbrev prod_modB' : Module Nat := ⟨prod_modB'_trans,0⟩

@[rocq_alias dimsum.core.product_srefines.product_example.filterR]
def filterR (e : Option Nat × Option Nat) (k : Option Nat) : Prop :=
  (e = (some 10,some 10) ∧ k = none) ∨
  (e = (some 11,some 11) ∧ k = none) ∨
  (e = (some 1,none) ∧ k = some 1) ∨
  (e = (some 2,none) ∧ k = some 2) ∨
  (e = (none,some 3) ∧ k = some 3) ∨
  (e = (none,some 4) ∧ k = some 4)

@[rocq_alias dimsum.core.product_srefines.product_example.prod_mod]
abbrev prod_mod : Module Nat := filter_mod (product_mod prod_modA prod_modB) filterR
@[rocq_alias dimsum.core.product_srefines.product_example.prod_mod']
abbrev prod_mod' : Module Nat := filter_mod (product_mod prod_modA prod_modB') filterR

@[rocq_alias dimsum.core.product_srefines.product_example.prod_mod1_srefines_prod_mod]
theorem prod_mod1_srefines_prod_mod : srefines prod_mod1 prod_mod := by
  constructor
  intro K hi
  cases hi with
  | STraceEnd _ he => exact STraceEnd trivial he
  | STraceStep hs h he =>
    cases hs
    refine STraceStep (FilterStep (e' := none) (ProductStepR PMBS0) rfl) ?_ he
    rintro ⟨_,_⟩ ⟨rfl,rfl | rfl⟩
    · cases h 1 (.inl rfl) with
      | STraceEnd _ hn => exact STraceEnd trivial hn
      | STraceStep hs h' hv =>
        cases hs
        refine STraceStep (FilterStep (e' := none) (ProductStepBoth PMAS0 PMBS1) (by simp [filterR])) ?_ he
        rintro ⟨_,_⟩ ⟨rfl,rfl⟩
        refine STraceStep (FilterStep (e' := none) (ProductStepL PMAS11) rfl) ?_ he
        rintro ⟨_,_⟩ ⟨rfl,rfl⟩
        refine STraceStep (FilterStep (e' := some 1) (ProductStepL PMAS2) (by simp [filterR])) ?_ hv
        rintro ⟨_,_⟩ ⟨rfl,rfl⟩
        refine STraceStep (FilterStep (e' := none) (ProductStepBoth PMAS3 PMBS2) (by simp [filterR])) ?_ ⟨hv.2,hv.2⟩
        rintro ⟨_,_⟩ ⟨rfl,rfl⟩
        cases h' 2 rfl with
        | STraceEnd _ hn => exact STraceEnd trivial hn
        | STraceStep hs h'' hv' =>
          cases hs
          refine STraceStep (FilterStep (e' := some 3) (ProductStepR PMBS3) (by simp [filterR])) ?_ hv'
          rintro ⟨_,_⟩ ⟨rfl,rfl⟩
          cases h'' 3 rfl with
          | STraceEnd _ hn => exact STraceEnd trivial hn
          | STraceStep hs => cases hs
    · cases h 4 (.inr rfl) with
      | STraceEnd _ hn => exact STraceEnd trivial hn
      | STraceStep hs h' hv =>
        cases hs
        refine STraceStep (FilterStep (e' := none) (ProductStepBoth PMAS0 PMBS5) (by simp [filterR])) ?_ he
        rintro ⟨_,_⟩ ⟨rfl,rfl⟩
        refine STraceStep (FilterStep (e' := none) (ProductStepL PMAS12) rfl) ?_ he
        rintro ⟨_,_⟩ ⟨rfl,rfl⟩
        refine STraceStep (FilterStep (e' := some 2) (ProductStepL PMAS5) (by simp [filterR])) ?_ hv
        rintro ⟨_,_⟩ ⟨rfl,rfl⟩
        refine STraceStep (FilterStep (e' := none) (ProductStepBoth PMAS6 PMBS6) (by simp [filterR])) ?_ ⟨hv.2,hv.2⟩
        rintro ⟨_,_⟩ ⟨rfl,rfl⟩
        cases h' 5 rfl with
        | STraceEnd _ hn => exact STraceEnd trivial hn
        | STraceStep hs h'' hv' =>
          cases hs
          refine STraceStep (FilterStep (e' := some 4) (ProductStepR PMBS7) (by simp [filterR])) ?_ hv'
          rintro ⟨_,_⟩ ⟨rfl,rfl⟩
          cases h'' 6 rfl with
          | STraceEnd _ hn => exact STraceEnd trivial hn
          | STraceStep hs => cases hs

end product_example

namespace failed_product_proof_attempts

variable {EV₁ : Type _} {EV₂ : Type _}

@[rocq_alias dimsum.core.product_srefines.failed_product_proof_attempts.mod_product_rel1]
inductive mod_product_rel1 (m₂ : ModTrans EV₂) :
    List (Event EV₁) → m₂.m_state → List (Event (Option EV₁ × Option EV₂)) → Prop where
  | MPR1_nil (σ : m₂.m_state) : mod_product_rel1 m₂ [] σ []
  | MPR1_nb (σ : m₂.m_state) : mod_product_rel1 m₂ [Nb] σ [Nb]

attribute [rocq_alias dimsum.core.product_srefines.failed_product_proof_attempts.MPR1_nil] mod_product_rel1.MPR1_nil
attribute [rocq_alias dimsum.core.product_srefines.failed_product_proof_attempts.MPR1_nb] mod_product_rel1.MPR1_nb
export mod_product_rel1 (MPR1_nil MPR1_nb)

-- The declaration at line 268 has no constructors. The following block is a comment.
@[rocq_alias dimsum.core.product_srefines.failed_product_proof_attempts.mod_product_rel2]
inductive mod_product_rel2 : (List (Event (Option EV₁ × Option EV₂)) → Prop) →
    (List (Event EV₁) → Prop) → (List (Event EV₂) → Prop) → Prop where

end failed_product_proof_attempts

end DimSum
