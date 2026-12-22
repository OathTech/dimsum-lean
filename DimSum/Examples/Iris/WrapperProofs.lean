module

public import DimSum.Examples.Iris.RecToAsm
public import DimSum.Iris.Spec

/-! State and suspension lemmas shared by the Rec-to-Asm link examples. -/

@[expose] public section

namespace DimSum.Examples

noncomputable section
namespace WrapperProofs

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS DimSum.IrisAdapter
open scoped DimSum.Hotpot
local stepindex Nat
attribute [local instance] default_rec_label_params
local prefix:max "ι" => Ident.ofString

variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF] [SatG GF rec_to_asmUR]
local bi (IProp GF)
local notation "PC" => ι"PC"
local notation "LR" => ι"R30"
local notation "RZero" => ι"R0"
local notation "SS" => spec_trans asm_event Unit
local notation "PP" => PrepostMNames

abbrev wrapped (A : GSet Int) :=
  prepost_trans (rec_to_asm_pre A) (rec_to_asm_post A) rec_trans.{1}

abbrev simNames (A B : GSet Int) :=
  SimMNames (asm_link_trans A B (wrapped A) asm_trans.{1}) SS

abbrev linkNames (A : GSet Int) := LinkingMNames (wrapped A) asm_trans.{1}

@[instance_reducible]
def wrapInhabited (A : GSet Int) : Inhabited (wrapped A).m_state :=
  ⟨(rec_to_asm A ∅ ∅ ∅ (rec_mod.{1} ∅)).m_init⟩

@[instance_reducible] def recInhabited : Inhabited rec_trans.{1}.m_state := ⟨rec_init ∅⟩
@[instance_reducible] def asmInhabited : Inhabited asm_trans.{1}.m_state := ⟨asm_init ∅⟩
attribute [local instance] recInhabited asmInhabited wrapInhabited
variable {A : GSet Int}

def wrapClaim (A : GSet Int) (fns : GMap Ident Int) : UPred rec_to_asmUR :=
  iprop(r2a_mem_map ∅ ∗ ([∗map] p ↦ b ∈ (∅ : GMap Prov (GMap Int RecVal)), p ↦∗h b) ∗
    r2a_f2i_incl fns A)

abbrev leftMod (A : GSet Int) (fns : GMap Ident Int) (prog : GMap Ident FnDef) :=
  rec_to_asm A fns ∅ ∅ (rec_mod.{1} prog)

abbrev linked (A B : GSet Int) (fns : GMap Ident Int) (prog : GMap Ident FnDef)
    (code : GMap Int asm_instr) :=
  asm_link A B (leftMod A fns prog) (asm_mod.{1} code)

theorem ready_wrap (π : DSHandler (GF := GF) true Tgt (wrapped A)) (ρ : PP rec_trans.{1})
    (fns : GMap Ident Int) (prog : GMap Ident FnDef) :
    ⊢ π.ds_handler_name ⤳ (leftMod A fns prog).m_init -∗ ρ.mnPPσ ⤳ rec_init prog -∗
      π ⤆ (|==> prepost_waiting π ρ (R2A [] ∅) (wrapClaim A fns)) := by
  iintro hl hp
  iapply sim_suspended_bupd
  iapply sim_suspended_intro
  iintro %σ hv h
  ihave ⟨%he,hl⟩ := mstate_var_merge _ _ _ $$ hl hv
  subst σ
  simp only [rec_mod,wrapClaim]
  iapply sim_prepost_init (γ := ρ) (π := π) (R2A [] ∅) _ (rec_init prog) $$ hp hl h

omit [SatG GF rec_to_asmUR] in
theorem ready_asm [AsmGS GF] (π : DSHandler (GF := GF) true Tgt asm_trans.{1})
    (code : GMap Int asm_instr) :
    ⊢ asm_instrs_auth code -∗ π.ds_handler_name ⤳ asm_init code -∗ π ⤆ asm_waiting π := by
  iintro #hcode hr
  iapply sim_suspended_intro
  iintro %σ hv h
  ihave ⟨%he,hr⟩ := mstate_var_merge _ _ _ $$ hr hv
  subst σ
  unfold asm_init
  iapply sim_gen_asm_init_waiting π code ∅ ∅ $$ hcode hr h

theorem initial_registers :
    ([RZero,LR,PC] ++ (r2a_tmp_registers ++ saved_registers)).Nodup := by decide

variable [RecGS GF]
local notation "Regs" => GMap Ident Int

abbrev caller (π : DSHandler (GF := GF) true Tgt (mtrans (rec_mod_lang (GF := GF))))
    (Φ : RecExpr → IProp GF) :=
  rec_waiting π (iprop(∀ e, rec_ev_sel true e -∗
    |~[(¿ e) @ π]~> |~[- @ π]~> ∃ v h' ς', ⌜e = ERReturn v h' ς'⌝ ∗ rec_inv h' ∗ Φ (Val v)))

abbrev stack (rs : Regs) := [R2AI false (rs !!! LR) rs]

end WrapperProofs

end

end DimSum.Examples
