/-
DimSum, dimsum_examples/iris/asm.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Iris.Iris
public import DimSum.Iris.Expr
public import DimSum.Iris.Spec
public import DimSum.Iris.Combinators
public import DimSum.Examples.MemUR
public import DimSum.Examples.Asm
public import DimSum.Iris.Adapter.GhostMap
public import DimSum.Iris.Adapter.Agreement

/-! Hotpot rules for assembly register, memory and instruction resources and execution. -/

@[expose] public section

namespace DimSum.Hotpot
open Examples

noncomputable scoped instance asm_trans_inhabited.{s} : Inhabited (asm_trans.{s}).m_state :=
  asm_state_inhabited

end DimSum.Hotpot

namespace DimSum.Examples

noncomputable section HotpotAsm
open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepS DimSum.IrisAdapter
open scoped DimSum.Hotpot
local stepindex Nat
universe s v u

instance : OFE AsmInstrElem := OFE.ofDiscrete _
instance : OFE.Discrete AsmInstrElem := ⟨fun h => h⟩

@[rocq_alias dimsum.examples.iris.asm.instrsUR]
abbrev instrsUR := Agree (GMap Int asm_instr)

@[rocq_alias dimsum.examples.iris.asm.to_instrs]
def to_instrs (instrs : GMap Int asm_instr) : instrsUR := toAgree instrs

@[rocq_alias dimsum.examples.iris.asm.asmPreGS]
class AsmPreGS (GF : BundledGFunctors.{v,v,v}) where
  [asm_memUR_preG : ConstantG GF memUR]
  [asm_reg_mapsto_ghost_map_preG : GhostMap.GhostMapG GF Ident Int (GMap Ident)]
  [asm_instrs_preG : ElemG GF (constantRF (Agree (ULift.{v} (GMap Int asm_instr))))]

attribute [rocq_alias dimsum.examples.iris.asm.AsmPreGS] AsmPreGS.mk
attribute [rocq_alias dimsum.examples.iris.asm.asm_memUR_preG] AsmPreGS.asm_memUR_preG
attribute [rocq_alias dimsum.examples.iris.asm.asm_reg_mapsto_ghost_map_preG] AsmPreGS.asm_reg_mapsto_ghost_map_preG
attribute [rocq_alias dimsum.examples.iris.asm.asm_instrs_preG] AsmPreGS.asm_instrs_preG
export AsmPreGS (asm_memUR_preG asm_reg_mapsto_ghost_map_preG asm_instrs_preG)

@[rocq_alias dimsum.examples.iris.asm.asmGS]
class AsmGS (GF : BundledGFunctors.{v,v,v}) where
  [asm_memURG : ConstantG GF memUR]
  [asm_reg_mapsto_ghost_mapG : GhostMap.GhostMapG GF Ident Int (GMap Ident)]
  [asm_instrsG : ElemG GF (constantRF (Agree (ULift.{v} (GMap Int asm_instr))))]
  asm_mem_name : GName
  asm_reg_mapsto_name : GName
  asm_instrs_name : GName

attribute [rocq_alias dimsum.examples.iris.asm.AsmGS] AsmGS.mk
attribute [rocq_alias dimsum.examples.iris.asm.asm_memURG] AsmGS.asm_memURG
attribute [rocq_alias dimsum.examples.iris.asm.asm_reg_mapsto_ghost_mapG] AsmGS.asm_reg_mapsto_ghost_mapG
attribute [rocq_alias dimsum.examples.iris.asm.asm_instrsG] AsmGS.asm_instrsG
attribute [rocq_alias dimsum.examples.iris.asm.asm_mem_name] AsmGS.asm_mem_name
attribute [rocq_alias dimsum.examples.iris.asm.asm_reg_mapsto_name] AsmGS.asm_reg_mapsto_name
attribute [rocq_alias dimsum.examples.iris.asm.asm_instrs_name] AsmGS.asm_instrs_name
export AsmGS (asm_memURG asm_reg_mapsto_ghost_mapG asm_instrsG asm_mem_name asm_reg_mapsto_name asm_instrs_name)

attribute [reducible,instance] AsmGS.asm_memURG AsmGS.asm_reg_mapsto_ghost_mapG AsmGS.asm_instrsG
attribute [reducible,instance 900] AsmPreGS.asm_memUR_preG AsmPreGS.asm_reg_mapsto_ghost_map_preG
  AsmPreGS.asm_instrs_preG

@[rocq_alias dimsum.examples.iris.asm.«asmΣ»]
def «asmΣ» : GFunctors.{v} :=
  [⟨constantRF (PUnit.{v+1} → memUR)⟩,
   ⟨constantRF (PUnit.{v+1} → GhostMap.Carrier Ident Int (GMap Ident))⟩,
   ⟨constantRF (Agree (ULift.{v} (GMap Int asm_instr)))⟩]

@[instance, rocq_alias dimsum.examples.iris.asm.«subG_asmΣ»]
opaque «subG_asmΣ» (GF : BundledGFunctors.{v,v,v}) [h : SubG «asmΣ» GF] : AsmPreGS GF := {
  asm_memUR_preG := ConstantG.lifted (A := memUR) (h.get ⟨0,Nat.zero_lt_succ _⟩)
  asm_reg_mapsto_ghost_map_preG := ConstantG.lifted (A := GhostMap.Carrier Ident Int (GMap Ident))
    (h.get ⟨1,by decide⟩)
  asm_instrs_preG := h.get ⟨2,Nat.lt_succ_self _⟩
}

@[reducible] def asm_mem_own {GF : BundledGFunctors.{v,v,v}} [AsmGS GF] : BiOwn (IProp GF) memUR :=
  bi_own_own (asm_mem_name GF)

scoped notation:65 a:66 " ↦ₐ? " v:66 => memUR_ptsto asm_mem_own a (DFrac.own 1) v
scoped notation:65 a:66 " ↦ₐ " v:66 => memUR_ptsto asm_mem_own a (DFrac.own 1) (some v)
scoped notation:65 a:66 " ↦ₐ " "#" => memUR_ptsto asm_mem_own a (DFrac.own 1) none

@[rocq_alias dimsum.examples.iris.asm.asm_mem_inv]
abbrev asm_mem_inv {GF : BundledGFunctors.{v,v,v}} [AsmGS GF] : GMap Int (Option Int) → IProp GF :=
  memUR_inv asm_mem_own

section Resources
variable {GF : BundledGFunctors.{v,v,v}}
local bi (IProp GF)

section definitions
variable [AsmGS GF]

@[rocq_alias dimsum.examples.iris.asm.asm_reg_mapsto_def]
def asm_reg_mapsto_def (r : Ident) (v : Int) : IProp GF :=
  GhostMap.ghost_map_elem (H := GMap Ident) (asm_reg_mapsto_name GF) (.own 1) r v

@[rocq_alias dimsum.examples.iris.asm.asm_reg_mapsto_aux]
protected opaque asm_reg_mapsto_aux :
    {P : Ident → Int → IProp GF // P = asm_reg_mapsto_def} := ⟨_,rfl⟩

@[rocq_alias dimsum.examples.iris.asm.asm_reg_mapsto]
def asm_reg_mapsto : Ident → Int → IProp GF := DimSum.Examples.asm_reg_mapsto_aux.val

@[rocq_alias dimsum.examples.iris.asm.asm_reg_mapsto_unseal]
protected theorem asm_reg_mapsto_unseal :
    asm_reg_mapsto (GF := GF) = asm_reg_mapsto_def := DimSum.Examples.asm_reg_mapsto_aux.property

open DimSum.Examples (asm_reg_mapsto_unseal)

@[rocq_alias dimsum.examples.iris.asm.asm_reg_auth]
def asm_reg_auth (regs : GMap Ident Int) : IProp GF :=
  iprop(∃ rs : GMap Ident Int, ⌜∀ r z, rs !! r = some z → regs !!! r = z⌝ ∗
    GhostMap.ghost_map_auth (asm_reg_mapsto_name GF) (.own 1) rs)

@[rocq_alias dimsum.examples.iris.asm.reg_col]
def reg_col (rs : List Ident) (regs : GMap Ident Int) : IProp GF :=
  iprop([∗list] r ∈ rs, asm_reg_mapsto r (regs !!! r))

@[rocq_alias dimsum.examples.iris.asm.asm_instrs_auth]
def asm_instrs_auth (instrs : GMap Int asm_instr) : IProp GF :=
  iOwn (F := constantRF (Agree (ULift.{v} (GMap Int asm_instr)))) (asm_instrs_name GF)
    (agreeUp (to_instrs instrs))

@[rocq_alias dimsum.examples.iris.asm.asm_instrs_mapsto_def]
def asm_instrs_mapsto_def (a : Int) (instr : Option asm_instr) : IProp GF :=
  iprop(∃ instrs, ⌜instrs !! a = instr⌝ ∗ asm_instrs_auth instrs)

@[rocq_alias dimsum.examples.iris.asm.asm_instrs_mapsto_aux]
protected opaque asm_instrs_mapsto_aux :
    {P : Int → Option asm_instr → IProp GF // P = asm_instrs_mapsto_def} := ⟨_,rfl⟩

@[rocq_alias dimsum.examples.iris.asm.asm_instrs_mapsto]
def asm_instrs_mapsto : Int → Option asm_instr → IProp GF := DimSum.Examples.asm_instrs_mapsto_aux.val

@[rocq_alias dimsum.examples.iris.asm.asm_instrs_mapsto_unseal]
protected theorem asm_instrs_mapsto_unseal :
    asm_instrs_mapsto (GF := GF) = asm_instrs_mapsto_def := DimSum.Examples.asm_instrs_mapsto_aux.property

open DimSum.Examples (asm_instrs_mapsto_unseal)

@[rocq_alias dimsum.examples.iris.asm.asm_instrs_mapsto_big]
def asm_instrs_mapsto_big (instrs : GMap Int asm_instr) : IProp GF :=
  iprop([∗map] a ↦ i ∈ instrs, asm_instrs_mapsto a (some i))

@[rocq_alias dimsum.examples.iris.asm.asm_state_interp]
def asm_state_interp (σ : AsmState.{s}) : IProp GF :=
  iprop(asm_instrs_auth σ.asm_instrs ∗ asm_mem_inv σ.asm_mem ∗ asm_reg_auth σ.asm_regs)

scoped infix:65 " ↦ᵣ " => asm_reg_mapsto
scoped notation:65 r:66 " ↦ᵣ?" => iprop(∃ z, asm_reg_mapsto r z)
scoped infix:65 " ↪ₐ " => asm_instrs_mapsto
scoped prefix:66 "↪ₐ∗ " => asm_instrs_mapsto_big

@[rocq_alias dimsum.examples.iris.asm.asm_reg_mapsto_lookup]
theorem asm_reg_mapsto_lookup (regs : GMap Ident Int) (r : Ident) (z : Int) :
    ⊢ asm_reg_auth regs -∗ r ↦ᵣ z -∗ ⌜regs !!! r = z⌝ := by
  rw [asm_reg_mapsto_unseal]
  unfold asm_reg_mapsto_def asm_reg_auth
  iintro ⟨%rs,%ht,ha⟩ hr
  ihave %hl := GhostMap.ghost_map_lookup $$ ha hr
  ipureintro
  exact ht _ _ hl

@[rocq_alias dimsum.examples.iris.asm.asm_reg_mapsto_disj]
theorem asm_reg_mapsto_disj (r : Ident) (z₁ z₂ : Int) :
    ⊢ r ↦ᵣ z₁ -∗ r ↦ᵣ z₂ -∗ False := by
  rw [asm_reg_mapsto_unseal]
  unfold asm_reg_mapsto_def
  iintro h₁ h₂
  ihave %hv := GhostMap.ghost_map_elem_valid_2 (asm_reg_mapsto_name GF) r (.own 1) (.own 1) z₁ z₂
    (H := GMap Ident) $$ [$h₁ $h₂]
  ipureintro
  exact DFrac.own_whole_exclusive.exclusive0_l _ hv.1.validN

@[rocq_alias dimsum.examples.iris.asm.asm_reg_mapsto_update]
theorem asm_reg_mapsto_update (regs : GMap Ident Int) (r : Ident) (v v' : Int) :
    ⊢ asm_reg_auth regs -∗ r ↦ᵣ v ==∗ asm_reg_auth (<[r := v']>regs) ∗ r ↦ᵣ v' := by
  rw [asm_reg_mapsto_unseal]
  unfold asm_reg_mapsto_def asm_reg_auth
  iintro ⟨%rs,%ht,ha⟩ hr
  imod GhostMap.ghost_map_update v' $$ ha hr with ⟨ha,hr⟩
  imodintro
  iframe hr
  iexists <[r := v']>rs
  iframe
  ipureintro
  intro r' z hz
  unfold getD
  by_cases he : r = r'
  · subst r'
    rw [get?_insert_eq rfl] at hz ⊢
    exact Option.some.inj hz
  rw [get?_insert_ne he] at hz ⊢
  exact ht _ _ hz

@[rocq_alias dimsum.examples.iris.asm.asm_reg_auth_eq_total_lookup]
theorem asm_reg_auth_eq_total_lookup (regs regs' : GMap Ident Int) (he : ∀ i, regs !!! i = regs' !!! i) :
    ⊢ asm_reg_auth regs -∗ asm_reg_auth regs' := by
  unfold asm_reg_auth
  iintro ⟨%rs,%ht,ha⟩
  iexists rs
  iframe
  ipureintro
  exact fun r z hz => (he r).symm.trans (ht _ _ hz)

@[rocq_alias dimsum.examples.iris.asm.reg_col_NoDup]
theorem reg_col_NoDup (regs : GMap Ident Int) (l : List Ident) :
    ⊢ reg_col l regs -∗ ⌜l.Nodup⌝ := by
  unfold reg_col
  rw [List.nodup_iff_eq_of_getElem_eq]
  iintro hs %i %j %hi %hj %he
  by_cases e : j = i
  · ipureintro; exact e.symm
  have hi' := List.getElem?_eq_getElem hi
  have hj' := (List.getElem?_eq_getElem hj).trans (congrArg some he.symm)
  icases (bigSepL_delete (PROP := IProp GF) hi').mp $$ hs with ⟨hp,hs⟩
  icases (bigSepL_delete (PROP := IProp GF) hj').mp $$ hs with ⟨hq,_⟩
  ihave hq := pure_imp_elim e $$ hq
  ihave %hf := asm_reg_mapsto_disj _ _ _ $$ hp hq
  exact hf.elim

@[rocq_alias dimsum.examples.iris.asm.asm_reg_auth_scramble_update]
theorem asm_reg_auth_scramble_update (l : List Ident) (regs regs' : GMap Ident Int)
    (hs : map_scramble l regs regs') :
    ⊢ reg_col l regs -∗ asm_reg_auth regs ==∗ asm_reg_auth regs' ∗ reg_col l regs' := by
  iintro hl ha
  ihave %hn := reg_col_NoDup _ _ $$ hl
  change List.Pairwise (· ≠ ·) l at hn
  iinduction hn generalizing %regs %regs' %hs hl ha with
  | nil =>
    unfold map_scramble at hs
    simp only [reg_col,bigSepL_nil.to_eq]
    imodintro
    iframe
    iapply asm_reg_auth_eq_total_lookup regs regs' (fun i => hs i (by simp)) $$ ha
  | @cons r rs hne hnd ih =>
    have hr : r ∉ rs := fun h => hne r h rfl
    have hscr := (map_scramble_insert_l_not_in rs regs regs' r (regs' !!! r) hr).mpr ⟨rfl,hs⟩
    have he (m : GMap Ident Int) :
        reg_col (GF := GF) (r :: rs) m ⊣⊢ r ↦ᵣ (m !!! r) ∗ reg_col rs m := by
      unfold reg_col
      rw [bigSepL_cons.to_eq]
      exact .rfl
    have hm : reg_col rs regs ⊢@{IProp GF} reg_col rs (<[r := regs' !!! r]>regs) := by
      unfold reg_col
      apply bigSepL_mono
      intro k x hx
      have hne : r ≠ x := fun h => hr (h ▸ List.mem_iff_getElem?.mpr ⟨k,hx⟩)
      simp only [getD,get?_insert_ne hne]
      exact .rfl
    rw [(he regs).to_eq,(he regs').to_eq]
    icases hl with ⟨hr,hl⟩
    imod asm_reg_mapsto_update regs r _ (regs' !!! r) $$ ha hr with ⟨ha,hr⟩
    ihave hl := hm $$ hl
    imod ih $$ %(<[r := regs' !!! r]>regs) %regs' %hscr hl ha with ⟨ha,hl⟩
    imodintro
    iframe

@[rocq_alias dimsum.examples.iris.asm.asm_instrs_auth_pers]
instance asm_instrs_auth_pers (instrs : GMap Int asm_instr) :
    Persistent (asm_instrs_auth (GF := GF) instrs) := by
  unfold asm_instrs_auth to_instrs
  rw [agreeUp_toAgree]
  infer_instance

@[rocq_alias dimsum.examples.iris.asm.asm_instrs_mapsto_pers]
instance asm_instrs_mapsto_pers (a : Int) (instr : Option asm_instr) :
    Persistent (PROP := IProp GF) (a ↪ₐ instr) := by
  rw [asm_instrs_mapsto_unseal]
  unfold asm_instrs_mapsto_def
  infer_instance

instance asm_instrs_mapsto_big_pers (instrs : GMap Int asm_instr) :
    Persistent (PROP := IProp GF) (↪ₐ∗ instrs) := by
  unfold asm_instrs_mapsto_big
  infer_instance

@[rocq_alias dimsum.examples.iris.asm.asm_instrs_auth_agree]
theorem asm_instrs_auth_agree (instrs₁ instrs₂ : GMap Int asm_instr) :
    ⊢ asm_instrs_auth instrs₁ -∗ asm_instrs_auth instrs₂ -∗ ⌜instrs₁ = instrs₂⌝ := by
  unfold asm_instrs_auth to_instrs
  rw [agreeUp_toAgree,agreeUp_toAgree]
  refine wand_intro (wand_intro ((sep_mono emp_sep.mp .rfl).trans
    (iOwn_cmraValid_op.trans (internalCmraValid_discrete.mp.trans (pure_mono ?_)))))
  exact fun hv => congrArg ULift.down (toAgree_op_valid_iff_eq.mp hv)

@[rocq_alias dimsum.examples.iris.asm.asm_instrs_intro]
theorem asm_instrs_intro (a : Int) (instr : Option asm_instr) (instrs : GMap Int asm_instr)
    (hl : instrs !! a = instr) : asm_instrs_auth instrs ⊢@{IProp GF} a ↪ₐ instr := by
  rw [asm_instrs_mapsto_unseal,asm_instrs_mapsto_def]
  iintro h
  iexists instrs
  iframe
  ipureintro
  exact hl

@[rocq_alias dimsum.examples.iris.asm.asm_subseteq_instrs_big_intro]
theorem asm_subseteq_instrs_big_intro (instrs' instrs : GMap Int asm_instr) (hs : instrs' ⊆ instrs) :
    asm_instrs_auth instrs ⊢@{IProp GF} ↪ₐ∗ instrs' := by
  unfold asm_instrs_mapsto_big
  iintro #ht
  iinduction instrs' using LawfulFiniteMap.induction_on generalizing %hs with
  | hemp =>
    rw [bigSepM_empty.to_eq]
    itrivial
  | hins a i m ha ih =>
    rw [(bigSepM_insert ha).to_eq]
    isplit
    · iapply asm_instrs_intro a _ instrs (hs _ _ (get?_insert_eq rfl)) $$ ht
    iapply ih $$ %(PartialMap.subset_trans (subset_insert ha) hs)

@[rocq_alias dimsum.examples.iris.asm.asm_instrs_big_intro]
theorem asm_instrs_big_intro (instrs : GMap Int asm_instr) :
    asm_instrs_auth instrs ⊢@{IProp GF} ↪ₐ∗ instrs :=
  asm_subseteq_instrs_big_intro _ _ (fun _ _ h => h)

@[rocq_alias dimsum.examples.iris.asm.asm_instrs_lookup]
theorem asm_instrs_lookup (a : Int) (instr : Option asm_instr) (instrs : GMap Int asm_instr) :
    ⊢ asm_instrs_auth instrs -∗ a ↪ₐ instr -∗ ⌜instrs !! a = instr⌝ := by
  rw [asm_instrs_mapsto_unseal,asm_instrs_mapsto_def]
  iintro h ⟨%instrs',%hl,h'⟩
  ihave %he := asm_instrs_auth_agree _ _ $$ h h'
  ipureintro
  exact he.symm ▸ hl

@[rocq_alias dimsum.examples.iris.asm.asm_instrs_big_lookup]
theorem asm_instrs_big_lookup (a : Int) (instr : asm_instr) (instrs : GMap Int asm_instr)
    (hl : instrs !! a = some instr) : (↪ₐ∗ instrs) ⊢@{IProp GF} a ↪ₐ some instr := by
  unfold asm_instrs_mapsto_big
  iintro h
  iapply bigSepM_lookup hl $$ h

@[rocq_alias dimsum.examples.iris.asm.asm_instrs_big_lookup_deep]
theorem asm_instrs_big_lookup_deep (n : Nat) (a₀ a : Int) (instr : DeepAsmInstr)
    (instrs : List DeepAsmInstr) (ha : a = a₀ + n) (hl : instrs[n]? = some instr) :
    (↪ₐ∗ (deep_to_asm_instrs a₀ instrs)) ⊢@{IProp GF} a ↪ₐ some (deep_to_asm_instr instr) := by
  apply asm_instrs_big_lookup
  rw [deep_to_asm_instrs_lookup_nat n _ _ _ ha,hl]
  rfl

@[rocq_alias dimsum.examples.iris.asm.asm_instrs_big_lookup_deep']
theorem asm_instrs_big_lookup_deep' (a₀ a : Int) (instr : DeepAsmInstr)
    (instrs : List DeepAsmInstr) (ha : a₀ ≤ a) (hl : instrs[(a-a₀).toNat]? = some instr) :
    (↪ₐ∗ (deep_to_asm_instrs a₀ instrs)) ⊢@{IProp GF} a ↪ₐ some (deep_to_asm_instr instr) :=
  asm_instrs_big_lookup_deep _ _ _ _ _ (by omega) hl

@[rocq_alias dimsum.examples.iris.asm.learn_regs]
def learn_regs (P : GMap Ident Int → Prop) : IProp GF :=
  iprop(∃ rs : GMap Ident Int, ([∗map] r ↦ v ∈ rs, r ↦ᵣ v) ∗
    ⌜∀ regs, (∀ r z, rs !! r = some z → regs !!! r = z) → P regs⌝)

@[rocq_alias dimsum.examples.iris.asm.learn_regs_dual]
def learn_regs_dual (regs : GMap Ident Int) (Φ : IProp GF) : IProp GF :=
  iprop(∀ C, (∃ P, learn_regs P ∧ (⌜P regs⌝ -∗ Φ -∗ C)) -∗ C)

@[rocq_alias dimsum.examples.iris.asm.learn_regs_mono]
theorem learn_regs_mono (P Q : GMap Ident Int → Prop) (hpq : ∀ rs, P rs → Q rs) :
    ⊢ learn_regs P -∗ learn_regs Q := by
  unfold learn_regs
  iintro ⟨%rs,hs,%hp⟩
  iexists rs
  iframe
  ipureintro
  exact fun a ha => hpq a (hp a ha)

@[rocq_alias dimsum.examples.iris.asm.learn_regs_reg]
theorem learn_regs_reg (r : Ident) (v : Int) (P : GMap Ident Int → Prop) :
    ⊢ r ↦ᵣ v -∗ learn_regs P -∗ learn_regs (fun regs => regs !!! r = v ∧ P regs) := by
  unfold learn_regs
  iintro hr ⟨%rs,hs,%hp⟩
  cases he : rs !! r with
  | some w =>
    ihave hr' := bigSepM_lookup he $$ hs
    ihave %hf := asm_reg_mapsto_disj r _ _ $$ hr hr'
    exact hf.elim
  | none =>
    iexists <[r := v]>rs
    rw [(bigSepM_insert he).to_eq]
    iframe
    ipureintro
    intro regs hregs
    exact ⟨hregs _ _ (get?_insert_eq rfl),hp regs (fun i z hi => hregs i z (subset_insert he i z hi))⟩

@[rocq_alias dimsum.examples.iris.asm.learn_regs_reg_col]
theorem learn_regs_reg_col (P : GMap Ident Int → Prop) (rs : GMap Ident Int) (l : List Ident) :
    ⊢ reg_col l rs -∗ learn_regs P -∗ learn_regs (fun regs => map_preserved l rs regs ∧ P regs) := by
  unfold reg_col
  iintro hl hp
  iinduction l generalizing hl hp with
  | nil =>
    iapply learn_regs_mono P _ (fun a h => ⟨map_preserved_nil rs a,h⟩) $$ hp
  | cons r l ih =>
    rw [bigSepL_cons.to_eq]
    icases hl with ⟨hr,hl⟩
    ihave hl := ih $$ hl hp
    ihave hs := learn_regs_reg r _ _ $$ hr hl
    iapply learn_regs_mono _ _ _ $$ hs
    rintro a ⟨he,ht,hp⟩
    exact ⟨map_preserved_cons _ _ _ _ he.symm ht,hp⟩

@[rocq_alias dimsum.examples.iris.asm.learn_regs_done]
theorem learn_regs_done : ⊢ learn_regs (GF := GF) (fun _ => True) := by
  unfold learn_regs
  iexists ∅
  rw [bigSepM_empty.to_eq]
  isplit
  · itrivial
  ipureintro
  exact fun _ _ => trivial

@[rocq_alias dimsum.examples.iris.asm.learn_regs_elim]
theorem learn_regs_elim (P : GMap Ident Int → Prop) (regs : GMap Ident Int) :
    ⊢ learn_regs P -∗ asm_reg_auth regs -∗ ⌜P regs⌝ := by
  unfold learn_regs asm_reg_auth
  rw [asm_reg_mapsto_unseal]
  unfold asm_reg_mapsto_def
  iintro ⟨%rs,hs,%hp⟩ ⟨%rs',%ht,ha⟩
  ihave %hsub := GhostMap.ghost_map_lookup_big rs $$ ha hs
  ipureintro
  exact hp regs (fun r v h => ht r v (hsub r v h))

@[rocq_alias dimsum.examples.iris.asm.reg_col_big_sepL]
theorem reg_col_big_sepL (regs : GMap Ident Int) (l : List Ident) :
    ⊢ reg_col l regs -∗ [∗list] r ∈ l, r ↦ᵣ (regs !!! r) := by
  unfold reg_col
  iintro h
  iexact h

@[rocq_alias dimsum.examples.iris.asm.reg_col_cons]
theorem reg_col_cons (r : Ident) (l : List Ident) (regs : GMap Ident Int) :
    reg_col (GF := GF) (r :: l) regs ⊣⊢ r ↦ᵣ (regs !!! r) ∗ reg_col l regs := by
  unfold reg_col
  rw [bigSepL_cons.to_eq]
  exact .rfl

@[rocq_alias dimsum.examples.iris.asm.reg_col_app]
theorem reg_col_app (l₁ l₂ : List Ident) (regs : GMap Ident Int) :
    reg_col (GF := GF) (l₁ ++ l₂) regs ⊣⊢ reg_col l₁ regs ∗ reg_col l₂ regs := by
  unfold reg_col
  rw [bigSepL_append.to_eq]
  exact .rfl

@[rocq_alias dimsum.examples.iris.asm.reg_col_lookup]
theorem reg_col_lookup (r : Ident) (regs regs' : GMap Ident Int) (l : List Ident) (hr : r ∈ l) :
    ⊢ asm_reg_auth regs -∗ reg_col l regs' -∗ ⌜regs !!! r = regs' !!! r⌝ := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
  unfold reg_col
  iintro ha hl
  ihave hr := bigSepL_lookup hi $$ hl
  iapply asm_reg_mapsto_lookup $$ ha hr

@[rocq_alias dimsum.examples.iris.asm.reg_col_preserved]
theorem reg_col_preserved (l : List Ident) (regs regs' : GMap Ident Int) :
    ⊢ asm_reg_auth regs' -∗ reg_col l regs -∗ ⌜map_preserved l regs regs'⌝ := by
  iintro ha hl
  iinduction l generalizing ha hl with
  | nil =>
    ipureintro; exact map_preserved_nil _ _
  | cons r l ih =>
    rw [(reg_col_cons r l regs).to_eq]
    icases hl with ⟨hr,hl⟩
    ihave %he := asm_reg_mapsto_lookup _ _ _ $$ ha hr
    ihave %hp := ih $$ ha hl
    ipureintro
    exact map_preserved_cons _ _ _ _ he.symm hp

@[rocq_alias dimsum.examples.iris.asm.reg_col_preserved_inv]
theorem reg_col_preserved_inv (l : List Ident) (regs regs' : GMap Ident Int)
    (hp : map_preserved l regs regs') :
    ⊢ reg_col l regs' -∗ reg_col l regs := by
  unfold reg_col
  refine wand_intro (emp_sep.mp.trans (bigSepL_mono ?_))
  intro i r hi
  rw [map_preserved_elem_of_eq r _ _ _ (List.mem_iff_getElem?.mpr ⟨i,hi⟩) hp]

@[rocq_alias dimsum.examples.iris.asm.reg_col_update]
theorem reg_col_update (l : List Ident) (regs regs' : GMap Ident Int) :
    ⊢ asm_reg_auth regs -∗ reg_col l regs' -∗ reg_col l regs ∗ asm_reg_auth regs := by
  unfold reg_col
  iintro ha hl
  iapply big_sepL_impl_frame _ _ _ _ $$ hl [] ha
  iintro !> %k %r %_ ha hr
  ihave %he := asm_reg_mapsto_lookup _ _ _ $$ ha hr
  rw [he]
  iframe

@[rocq_alias dimsum.examples.iris.asm.reg_col_construct]
theorem reg_col_construct (l : List Ident) (regs : GMap Ident Int) :
    ⊢ asm_reg_auth regs -∗ ([∗list] r ∈ l, r ↦ᵣ?) -∗ reg_col l regs ∗ asm_reg_auth regs := by
  unfold reg_col
  iintro ha hl
  iapply big_sepL_impl_frame _ _ _ _ $$ hl [] ha
  iintro !> %k %r %_ ha ⟨%z,hr⟩
  ihave %he := asm_reg_mapsto_lookup _ _ _ $$ ha hr
  subst z
  iframe

private theorem reg_col_perm {l l' : List Ident} (regs : GMap Ident Int) (hs : l' ⊆+ l) (hn : l.Nodup) :
    reg_col (GF := GF) l regs ⊣⊢ reg_col l' regs ∗ reg_col (list_difference l l') regs := by
  refine .trans ?_ (reg_col_app l' (list_difference l l') regs)
  unfold reg_col
  exact bigSepL_perm (Φ := fun r => r ↦ᵣ (regs !!! r)) (submseteq_app_difference _ _ hs hn)

@[rocq_alias dimsum.examples.iris.asm.reg_col_split]
theorem reg_col_split (l' : List Ident) (regs : GMap Ident Int) (l : List Ident) (hs : l' ⊆+ l) :
    ⊢ reg_col l regs -∗ reg_col (list_difference l l') regs ∗ [∗list] r ∈ l', r ↦ᵣ (regs !!! r) := by
  iintro hl
  ihave %hn := reg_col_NoDup _ _ $$ hl
  icases (reg_col_perm regs hs hn).mp $$ hl with ⟨hl',hd⟩
  iframe hd
  iapply reg_col_big_sepL $$ hl'

@[rocq_alias dimsum.examples.iris.asm.reg_col_acc_sublist]
theorem reg_col_acc_sublist (l' l : List Ident) (regs : GMap Ident Int) (hs : l' ⊆+ l) :
    ⊢ reg_col l regs -∗
      (([∗list] r ∈ l', r ↦ᵣ (regs !!! r)) -∗ reg_col l regs) ∗ [∗list] r ∈ l', r ↦ᵣ (regs !!! r) := by
  iintro hl
  ihave %hn := reg_col_NoDup _ _ $$ hl
  icases reg_col_split l' regs l hs $$ hl with ⟨hd,hl'⟩
  iframe hl'
  iintro hl'
  iapply (reg_col_perm regs hs hn).mpr
  iframe hd
  unfold reg_col
  iexact hl'

@[rocq_alias dimsum.examples.iris.asm.reg_col_acc_sublist_tmp]
theorem reg_col_acc_sublist_tmp (l' l : List Ident) (regs : GMap Ident Int) (hs : l' ⊆+ l) :
    ⊢ reg_col l regs -∗
      (∀ regs', asm_reg_auth regs' -∗ ([∗list] r ∈ l', r ↦ᵣ?) -∗
        reg_col l regs' ∗ asm_reg_auth regs') ∗ [∗list] r ∈ l', r ↦ᵣ (regs !!! r) := by
  iintro hl
  ihave %hn := reg_col_NoDup _ _ $$ hl
  icases reg_col_split l' regs l hs $$ hl with ⟨hd,hl'⟩
  iframe hl'
  iintro %regs' ha ht
  icases reg_col_construct _ _ $$ ha ht with ⟨hl',ha⟩
  icases reg_col_update _ _ _ $$ ha hd with ⟨hd,ha⟩
  iframe ha
  iapply (reg_col_perm regs' hs hn).mpr
  iframe

end definitions

open DimSum.Examples (asm_reg_mapsto_unseal)

scoped syntax "learn_reg_list " "[" term,* "]" : tactic
scoped syntax "learn_reg_list! " "[" term,* "]" : tactic
macro_rules
  | `(tactic| learn_reg_list []) => `(tactic| skip)
  | `(tactic| learn_reg_list [$r:term]) => `(tactic| iapply learn_regs_reg $r $$ [$])
  | `(tactic| learn_reg_list [$r:term, $rs:term,*]) =>
    `(tactic| (iapply learn_regs_reg $r $$ [$]; learn_reg_list [$rs,*]))
  | `(tactic| learn_reg_list! [$rs:term,*]) =>
    `(tactic| (learn_reg_list [$rs,*]; iapply learn_regs_done))

@[rocq_alias dimsum.examples.iris.asm.asmgs_alloc]
theorem asmgs_alloc [pre : AsmPreGS GF] (rs : List Ident) (regs : GMap Ident Int)
    (instrs : GMap Int asm_instr) (hn : rs.Nodup) :
    ⊢ |==> ∃ gs : AsmGS GF, @asm_mem_inv GF gs ∅ ∗ @asm_reg_auth GF gs regs ∗
      @asm_instrs_auth GF gs instrs ∗ @reg_col GF gs rs regs := by
  imod iOwn_alloc (F := constantRF (Agree (ULift.{v} (GMap Int asm_instr))))
    (agreeUp (to_instrs instrs)) (by rw [to_instrs,agreeUp_toAgree]; exact Agree.toAgree_valid)
    with ⟨%γi,#hi⟩
  imod constantOwn_alloc memUR_init memUR_init_valid with ⟨%γm,hm⟩
  let l := rs.map fun r => (r,regs !!! r)
  have hd : NoDupKeys l := by simpa [l,NoDupKeys,List.map_map,Function.comp_def] using hn
  imod GhostMap.ghost_map_alloc (ofList l : GMap Ident Int) with ⟨%γr,ha,hr⟩
  letI gs : AsmGS GF := @AsmGS.mk GF pre.asm_memUR_preG pre.asm_reg_mapsto_ghost_map_preG
    pre.asm_instrs_preG γm γr γi
  imodintro
  iexists gs
  isplitl [hm]
  · unfold asm_mem_inv
    iapply memUR_init_own
    simp only [asm_mem_own,bi_own_own]
    iexact hm
  isplitl [ha]
  · unfold asm_reg_auth
    iexists ofList l
    isplit
    · ipureintro
      intro r z hz
      have hm : (r,z) ∈ l := mem_of_mem_ofList hz
      obtain ⟨r',_,he⟩ := List.mem_map.mp hm
      cases he
      rfl
    iexact ha
  isplitr
  · unfold asm_instrs_auth
    iexact hi
  rw [(bigSepM_ofList hd).to_eq,reg_col,asm_reg_mapsto_unseal]
  simp only [l,bigSepL_map,asm_reg_mapsto_def]
  iexact hr

end Resources

variable {GF : BundledGFunctors.{s+1,s+1,s+1}}
local bi (IProp GF)

@[rocq_alias dimsum.examples.iris.asm.asm_mod_lang]
def asm_mod_lang [AsmGS GF] : ModLang.{s,0,0,0} asm_event GF where
  mexpr := asm_instr
  mectx := Unit
  mfill _ x := x
  mcomp_ectx _ _ := ()
  mtrans := asm_trans
  mexpr_rel σ e _ := σ.asm_cur_instr = ARunning e
  mstate_interp σ := asm_state_interp σ
  mfill_comp _ _ _ _ := Iff.rfl

attribute [instance_reducible] asm_mod_lang

local notation "AsmLang" => asm_mod_lang (GF := GF)
local notation "PC" => Ident.ofString "PC"
local notation "RZero" => Ident.ofString "R0"

variable [DimsumGS GF]

@[rocq_alias dimsum.examples.iris.asm.asm_spec]
def asm_spec [AsmGS GF] {A : Type u} {ts : TgtSrc} (π : DSHandler (GF := GF) true ts (mtrans AsmLang))
    (pre : (A → IProp GF) → IProp GF) (post : A → IProp GF) : IProp GF :=
  iprop(pre (fun a => iprop(post a -∗ WP [] @ π {{ - }})) -∗ WP [] @ π {{ - }})

open Lean.Parser.Term in
scoped macro:max "{" noWs "{[" ret:funBinder ", " P:term "]}" noWs "}" " ⋅ " " @ " π:term:max
    "{" noWs "{[" a:funBinder ", " Q:term "]}" noWs "}" :
    term => `(asm_spec $π (fun $ret => iprop($P)) (fun $a => iprop($Q)))

@[rocq_alias dimsum.examples.iris.asm.asm_waiting]
def asm_waiting [AsmGS GF] {ts : TgtSrc} (π : DSHandler (GF := GF) true ts (mtrans AsmLang)) : IProp GF :=
  iprop(∀ instrs, asm_instrs_auth instrs -∗ π.ds_handler_name ⤳ - -∗
    ∀ rs m, AsmState.mk AWaiting rs m instrs ≈≈> π)

@[rocq_alias dimsum.examples.iris.asm.sim_gen_asm_Waiting_raw]
theorem sim_gen_asm_Waiting_raw {ts : TgtSrc} {π : DSHandler (GF := GF) true ts asm_trans.{s}}
    (regs : GMap Ident Int) (mem : GMap Int (Option Int)) (instrs : GMap Int asm_instr) :
    ⊢ (∀/∃{ts} regs' mem' instr, ⌜instrs !! (regs' !!! PC) = some instr⌝ -∗/∗{ts}
        ▷ₒ? ts (|==> π (¿EAJump regs' mem') ⟨ARunning [],regs',mem',instrs⟩)) -∗
      AsmState.mk AWaiting regs mem instrs ≈≈> π := by
  cases ts <;> simp only [ts_all_ex,ts_wand_star,ts_ord_later]
  · iintro hs
    iapply sim_tgt_step_end
    iintro %κ %P %hp
    cases hp with
    | @SRecvJump _ regs' _ _ es _ mem' he hl =>
      subst_vars
      imodintro
      iexists AsmState.mk (ARunning []) regs' mem' instrs
      isplit
      · ipureintro; rfl
      imod hs $$ %regs' %mem' %es %hl with hs
      imod hs with hs
      imodintro
      iexact hs
  · iintro ⟨%regs',%mem',%instr,%hl,hs⟩
    imod hs with hs
    iapply sim_gen_step_end
    simp only [ts_step,ts_all_ex,ts_wand_star,ts_ex_all,ts_star_wand,ts_ord_later]
    iexists (¿EAJump regs' mem'),(fun x => x = AsmState.mk (ARunning []) regs' mem' instrs)
    isplit
    · ipureintro; exact SRecvJump rfl hl
    iintro !> %x %hx
    subst x
    imodintro
    iexact hs

private theorem asm_enter_running [AsmGS GF] {ts : TgtSrc} (π : DSHandler (GF := GF) true ts (mtrans AsmLang))
    (regs : GMap Ident Int) (mem : GMap Int (Option Int)) (instrs : GMap Int asm_instr) :
    ⊢ π.ds_handler_name ⤳ - -∗ asm_instrs_auth instrs -∗ asm_mem_inv mem -∗ asm_reg_auth regs -∗
      WP [] @ π {{ - }} -∗ AsmState.mk (ARunning []) regs mem instrs ≈≈> π := by
  iintro hγ hi hm ha h
  iapply sim_gen_expr_elim (Λ := AsmLang) () [] π (AsmState.mk (ARunning []) regs mem instrs) rfl
    $$ hγ [hi hm ha]
  · simp only [asm_mod_lang,asm_state_interp]
    iframe
  iapply sim_gen_expr_wand $$ h
  iintro %i %hf
  exact hf.elim

@[rocq_alias dimsum.examples.iris.asm.sim_gen_asm_init]
theorem sim_gen_asm_init [AsmPreGS GF] {ts : TgtSrc} {π : DSHandler (GF := GF) true ts asm_trans.{s}}
    (used_regs : List Ident) (instrs : GMap Int asm_instr) (rs : GMap Ident Int)
    (m : GMap Int (Option Int)) (hn : used_regs.Nodup) :
    ⊢ π.ds_handler_name ⤳ - -∗
      (∀/∃{ts} regs mem instr, ⌜instrs !! (regs !!! PC) = some instr⌝ -∗/∗{ts}
        |~[(¿EAJump regs mem) @ π]~> |~[- @ π]~>
        ∀ gs : AsmGS GF, @asm_instrs_auth GF gs instrs -∗ @reg_col GF gs used_regs regs -∗
          ([∗map] a ↦ v ∈ mem, memUR_ptsto (@asm_mem_own GF gs) a (.own 1) v) -∗
            sim_gen_expr (Λ := @asm_mod_lang GF gs) π [] (fun _ => iprop(False))) -∗
      AsmState.mk AWaiting rs m instrs ≈≈> π := by
  iintro hγ hs
  iapply sim_gen_asm_Waiting_raw
  iapply ts_all_ex_wand $$ hs
  iintro %regs hs
  iapply ts_all_ex_wand $$ hs
  iintro %mem hs
  iapply ts_all_ex_wand $$ hs
  iintro %instr hs
  imod hs with ⟨_,hs⟩
  imodintro
  imod asmgs_alloc used_regs regs instrs hn with ⟨%gs,hm,ha,#hi,hr⟩
  letI : AsmGS GF := gs
  imod memUR_alloc_big asm_mem_own mem ∅ (disjoint_empty_right _) $$ hm with ⟨hm,hb⟩
  rw [map_union_empty]
  imod mstate_var_split π.ds_handler_name (AsmState.mk (ARunning []) regs mem instrs) $$ hγ with ⟨hγ,hγ'⟩
  imodintro
  iapply switch_mod_elim $$ hγ hs
  iintro %σ hγ hs
  icases mstate_var_merge _ $$ hγ hγ' with ⟨%he,hγ⟩
  subst σ
  iapply asm_enter_running π regs mem instrs $$ hγ hi hm ha
  iapply sim_gen_expr_None
  imod hs with hs
  iapply hs $$ %gs hi hr hb

section gen_lifting
variable [AsmGS GF] {ts : TgtSrc}

@[rocq_alias dimsum.examples.iris.asm.sim_gen_asm_init_waiting]
theorem sim_gen_asm_init_waiting (π : DSHandler (GF := GF) true ts (mtrans AsmLang))
    (instrs : GMap Int asm_instr) (rs : GMap Ident Int) (m : GMap Int (Option Int)) :
    ⊢ asm_instrs_auth instrs -∗ π.ds_handler_name ⤳ - -∗ asm_waiting π -∗
      AsmState.mk AWaiting rs m instrs ≈≈> π := by
  unfold asm_waiting
  iintro #hi hγ h
  iapply h $$ %instrs hi hγ %rs %m

@[rocq_alias dimsum.examples.iris.asm.sim_gen_asm_waiting_intro_Jump]
theorem sim_gen_asm_waiting_intro_Jump (π : DSHandler (GF := GF) true ts (mtrans AsmLang)) :
    ⊢ (∀/∃{ts} regs mem instr, (regs !!! PC) ↪ₐ some instr -∗/∗{ts}
        |~[(¿EAJump regs mem) @ π]~> |~[- @ π]~>
        asm_mem_inv mem ∗ asm_reg_auth regs ∗ WP [] @ π {{ - }}) -∗ asm_waiting π := by
  unfold asm_waiting
  iintro hs %instrs #hi hγ %rs %m
  iapply sim_gen_asm_Waiting_raw
  iapply ts_all_ex_wand $$ hs
  iintro %regs hs
  iapply ts_all_ex_wand $$ hs
  iintro %mem hs
  iapply ts_all_ex_wand $$ hs
  iintro %instr hs
  iapply ts_wand_star_wand_iff $$ [] hs
  · isplit
    · iintro h
      iapply asm_instrs_lookup $$ hi h
    iintro %hl
    iapply asm_instrs_intro _ _ _ hl $$ hi
  iintro hs
  imodintro
  imod mstate_var_split π.ds_handler_name (AsmState.mk (ARunning []) regs mem instrs) $$ hγ with ⟨hγ,hγ'⟩
  imodintro
  iapply switch_mod_elim $$ hγ hs
  iintro %σ hγ hs
  iapply sim_gen_stop
  iapply switch_mod_elim $$ hγ hs
  iintro %σ' hγ ⟨hm,ha,hwp⟩
  icases mstate_var_merge _ $$ hγ hγ' with ⟨%he,hγ⟩
  subst σ'
  iapply asm_enter_running π regs mem instrs $$ hγ hi hm ha hwp

@[rocq_alias dimsum.examples.iris.asm.sim_gen_asm_Jump_internal]
theorem sim_gen_asm_Jump_internal (π : DSHandler (GF := GF) true ts (mtrans AsmLang)) (pc : Int) (es : asm_instr) :
    ⊢ PC ↦ᵣ pc -∗ pc ↪ₐ some es -∗ (▷ₒ? ts (PC ↦ᵣ pc -∗ WP es @ π {{ - }})) -∗
      WP [] @ π {{ - }} := by
  iintro hpc he hs
  iapply sim_gen_expr_steps_None
  iintro %σ %ctx %he hs'
  rcases σ with ⟨x,regs,mem,instrs⟩
  cases ctx
  simp only [asm_mod_lang] at he
  subst x
  ieval (simp only [asm_mod_lang,asm_state_interp]) at hs'
  icases hs' with ⟨#hi,hm,ha⟩
  iapply sim_gen_step_end
  ihave %hpc := asm_reg_mapsto_lookup regs PC pc $$ ha hpc
  ihave %hl := asm_instrs_lookup _ _ _ $$ hi he
  iapply ts_step_det ts asm_trans _ none ⟨ARunning es,regs,mem,instrs⟩ _ _
    (SJumpInternal hpc hl) (fun _ h => h)
    (by
      intro κ p hp
      cases hp with
      | SJumpInternal hpc' hl' =>
        rw [← hpc',hpc,hl] at hl'
        cases hl'
        exact ⟨rfl,rfl⟩
      | SJumpExternal hpc' hl' => rw [← hpc',hpc,hl] at hl'; contradiction)
  imod hs with hs
  imodintro
  simp only [ds_handler_lift]
  iexists es
  isplitr
  · ipureintro; trivial
  isplitr
  · ipureintro; rfl
  isplitl [hm ha]
  · simp only [asm_mod_lang,asm_state_interp]
    iframe
    iexact hi
  iapply hs $$ hpc

@[rocq_alias dimsum.examples.iris.asm.sim_gen_asm_Jump_external]
theorem sim_gen_asm_Jump_external (π : DSHandler (GF := GF) true ts (mtrans AsmLang)) (pc : Int) :
    ⊢ PC ↦ᵣ pc -∗ pc ↪ₐ none -∗
      (∀ mem regs, asm_mem_inv mem -∗ asm_reg_auth regs -∗ PC ↦ᵣ pc -∗
        ▷ₒ? ts (|~[(¡EAJump regs mem) @ π]~> asm_waiting π)) -∗ WP [] @ π {{ - }} := by
  iintro hpc #he hs
  iapply sim_gen_expr_steps
  iintro %σ %ctx %he hs'
  rcases σ with ⟨x,regs,mem,instrs⟩
  cases ctx
  simp only [asm_mod_lang] at he
  subst x
  ieval (simp only [asm_mod_lang,asm_state_interp]) at hs'
  icases hs' with ⟨#hi,hm,ha⟩
  iapply sim_gen_step_end
  ihave %hpc := asm_reg_mapsto_lookup regs PC pc $$ ha hpc
  ihave %hl := asm_instrs_lookup _ _ _ $$ hi he
  iapply ts_step_det ts asm_trans _ (¡EAJump regs mem) ⟨AWaiting,regs,mem,instrs⟩ _ _
    (SJumpExternal hpc hl) (fun _ h => h)
    (by
      intro κ p hp
      cases hp with
      | SJumpInternal hpc' hl' => rw [← hpc',hpc,hl] at hl'; contradiction
      | SJumpExternal _ _ => exact ⟨rfl,rfl⟩)
  imod hs $$ %mem %regs hm ha hpc with hs
  imodintro
  simp only [ds_handler_lift]
  iintro hw
  iapply switch_mod_intro
  iintro %σ hγ hπ
  iapply switch_mod_elim $$ hγ hs
  iintro %σ' hγ hs
  icases mstate_var_merge _ $$ hγ hw with ⟨%hz,hγ⟩
  subst σ'
  unfold asm_waiting
  iapply hs $$ %instrs hi hγ %regs %mem

@[rocq_alias dimsum.examples.iris.asm.sim_gen_asm_Jump_external_post]
theorem sim_gen_asm_Jump_external_post (π : DSHandler (GF := GF) true ts (mtrans AsmLang)) (pc : Int)
    (Φ : asm_instr → IProp GF) :
    ⊢ PC ↦ᵣ pc -∗ pc ↪ₐ none -∗
      (∀ mem regs, asm_mem_inv mem -∗ asm_reg_auth regs -∗ PC ↦ᵣ pc -∗
        ▷ₒ? ts (|~[(¡EAJump regs mem) @ π]~>
          (∀/∃{ts} regs mem instr, (regs !!! PC) ↪ₐ some instr -∗/∗{ts}
            |~[(¿EAJump regs mem) @ π]~> |~[- @ π]~>
            asm_mem_inv mem ∗ asm_reg_auth regs ∗ WP [] @ π {{ Φ }}))) -∗
      WP [] @ π {{ Φ }} := by
  iintro hpc #he hs
  iapply sim_gen_expr_steps
  iintro %σ %ctx %he hs'
  rcases σ with ⟨x,regs,mem,instrs⟩
  cases ctx
  simp only [asm_mod_lang] at he
  subst x
  ieval (simp only [asm_mod_lang,asm_state_interp]) at hs'
  icases hs' with ⟨#hi,hm,ha⟩
  iapply sim_gen_step_end
  ihave %hpc := asm_reg_mapsto_lookup regs PC pc $$ ha hpc
  ihave %hl := asm_instrs_lookup _ _ _ $$ hi he
  iapply ts_step_det ts asm_trans _ (¡EAJump regs mem) ⟨AWaiting,regs,mem,instrs⟩ _ _
    (SJumpExternal hpc hl) (fun _ h => h)
    (by
      intro κ p hp
      cases hp with
      | SJumpInternal hpc' hl' => rw [← hpc',hpc,hl] at hl'; contradiction
      | SJumpExternal _ _ => exact ⟨rfl,rfl⟩)
  imod hs $$ %mem %regs hm ha hpc with hs
  imodintro
  simp only [ds_handler_lift]
  iintro hw
  iapply switch_mod_intro
  iintro %σ hγ hπ
  iapply switch_mod_elim $$ hγ hs
  iintro %σ' hγ hs
  icases mstate_var_merge _ $$ hγ hw with ⟨%hz,hγ⟩
  subst σ'
  iapply sim_gen_asm_Waiting_raw
  iapply ts_all_ex_wand $$ hs
  iintro %regs hs
  iapply ts_all_ex_wand $$ hs
  iintro %mem hs
  iapply ts_all_ex_wand $$ hs
  iintro %instr hs
  iapply ts_wand_star_wand_iff $$ [] hs
  · isplit
    · iintro h
      iapply asm_instrs_lookup $$ hi h
    iintro %hl
    iapply asm_instrs_intro _ _ _ hl $$ hi
  iintro hs
  imodintro
  imod mstate_var_split π.ds_handler_name (AsmState.mk (ARunning []) regs mem instrs) $$ hγ with ⟨hγ,hγ'⟩
  imodintro
  iapply switch_mod_elim $$ hγ hs
  iintro %σ hγ hs
  iapply sim_gen_stop
  iapply switch_mod_elim $$ hγ hs
  iintro %σ' hγ ⟨hm,ha,hwp⟩
  iapply sim_suspended_elim $$ hγ hπ
  iexists AsmState.mk (ARunning []) regs mem instrs,[]
  simp only [asm_mod_lang,asm_state_interp]
  iframe
  iexact hi

@[rocq_alias dimsum.examples.iris.asm.sim_gen_asm_WriteReg]
theorem sim_gen_asm_WriteReg (π : DSHandler (GF := GF) true ts (mtrans AsmLang)) (r : Ident)
    (P : GMap Ident Int → Prop) (f : GMap Ident Int → Int) (v : Int) (es : asm_instr) :
    ⊢ learn_regs P ∧ (r ↦ᵣ v ∗ ▷ₒ? ts (∀ regs, ⌜P regs⌝ -∗ r ↦ᵣ f regs -∗ WP es @ π {{ - }})) -∗
      WP (WriteReg r f :: es) @ π {{ - }} := by
  iintro hs
  iapply sim_gen_expr_steps_None
  iintro %σ %ctx %he hs'
  rcases σ with ⟨x,regs,mem,instrs⟩
  cases ctx
  simp only [asm_mod_lang] at he
  subst x
  ieval (simp only [asm_mod_lang,asm_state_interp]) at hs'
  icases hs' with ⟨#hi,hm,ha⟩
  ihave %hp : ⌜P regs⌝ $$ [hs ha]
  · icases hs with ⟨hp,-⟩
    iapply learn_regs_elim $$ hp ha
  icases hs with ⟨-,hr,hs⟩
  iapply sim_gen_step_end
  iapply ts_step_det ts asm_trans _ none ⟨ARunning es,<[r := f regs]>regs,mem,instrs⟩ _ _
    (SWriteReg (r := r) (f := f)) (fun _ h => h)
    (by intro κ p h; cases h; exact ⟨rfl,rfl⟩)
  imod hs with hs
  imod asm_reg_mapsto_update regs r v (f regs) $$ ha hr with ⟨ha,hr⟩
  imodintro
  simp only [ds_handler_lift]
  iexists es
  isplitr
  · ipureintro; trivial
  isplitr
  · ipureintro; rfl
  isplitl [hm ha]
  · simp only [asm_mod_lang,asm_state_interp]
    iframe
    iexact hi
  iapply hs $$ %regs %hp hr

@[rocq_alias dimsum.examples.iris.asm.sim_gen_asm_ReadMem]
theorem sim_gen_asm_ReadMem (π : DSHandler (GF := GF) true ts (mtrans AsmLang)) (r₁ r₂ : Ident) (f : Int → Int)
    (v₁ v₂ z : Int) (es : asm_instr) :
    ⊢ r₁ ↦ᵣ v₁ -∗ r₂ ↦ᵣ v₂ -∗ f v₂ ↦ₐ z -∗
      (▷ₒ? ts (r₁ ↦ᵣ z -∗ r₂ ↦ᵣ v₂ -∗ f v₂ ↦ₐ z -∗ WP es @ π {{ - }})) -∗
      WP (ReadMem r₁ r₂ f :: es) @ π {{ - }} := by
  iintro hr₁ hr₂ hv hs
  iapply sim_gen_expr_steps_None
  iintro %σ %ctx %he hs'
  rcases σ with ⟨x,regs,mem,instrs⟩
  cases ctx
  simp only [asm_mod_lang] at he
  subst x
  ieval (simp only [asm_mod_lang,asm_state_interp]) at hs'
  icases hs' with ⟨#hi,hm,ha⟩
  iapply sim_gen_step_end
  ihave %he := asm_reg_mapsto_lookup _ _ _ $$ ha hr₂
  subst v₂
  ihave %hl := memUR_lookup asm_mem_own _ _ _ _ $$ hm hv
  iapply ts_step_det ts asm_trans _ none ⟨ARunning es,<[r₁ := z]>regs,mem,instrs⟩ _ _
    (SReadMem (r₁ := r₁) (r₂ := r₂) (f := f))
    (by
      rintro _ ⟨w,hw,he⟩
      rw [hl] at hw
      cases hw
      exact he)
    (by intro κ p hp; cases hp; exact ⟨rfl,some z,hl,rfl⟩)
  imod hs with hs
  imod asm_reg_mapsto_update regs r₁ v₁ z $$ ha hr₁ with ⟨ha,hr₁⟩
  imodintro
  simp only [ds_handler_lift]
  iexists es
  isplitr
  · ipureintro; trivial
  isplitr
  · ipureintro; rfl
  isplitl [hm ha]
  · simp only [asm_mod_lang,asm_state_interp]
    iframe
    iexact hi
  iapply hs $$ hr₁ hr₂ hv

@[rocq_alias dimsum.examples.iris.asm.sim_gen_asm_WriteMem]
theorem sim_gen_asm_WriteMem (π : DSHandler (GF := GF) true ts (mtrans AsmLang)) (r₁ r₂ : Ident) (f : Int → Int)
    (v₁ v₂ z : Int) (es : asm_instr) :
    ⊢ r₁ ↦ᵣ v₁ -∗ r₂ ↦ᵣ v₂ -∗ f v₂ ↦ₐ z -∗
      (▷ₒ? ts (r₁ ↦ᵣ v₁ -∗ r₂ ↦ᵣ v₂ -∗ f v₂ ↦ₐ v₁ -∗ WP es @ π {{ - }})) -∗
      WP (WriteMem r₁ r₂ f :: es) @ π {{ - }} := by
  iintro hr₁ hr₂ hv hs
  iapply sim_gen_expr_steps_None
  iintro %σ %ctx %he hs'
  rcases σ with ⟨x,regs,mem,instrs⟩
  cases ctx
  simp only [asm_mod_lang] at he
  subst x
  ieval (simp only [asm_mod_lang,asm_state_interp]) at hs'
  icases hs' with ⟨#hi,hm,ha⟩
  iapply sim_gen_step_end
  ihave %he := asm_reg_mapsto_lookup _ _ _ $$ ha hr₂
  subst v₂
  ihave %he := asm_reg_mapsto_lookup _ _ _ $$ ha hr₁
  subst v₁
  ihave %hl := memUR_lookup asm_mem_own _ _ _ _ $$ hm hv
  iapply ts_step_det ts asm_trans _ none ⟨ARunning es,regs,<[f (regs !!! r₂) := some (regs !!! r₁)]>mem,instrs⟩ _ _
    (SWriteMem (r₁ := r₁) (r₂ := r₂) (f := f))
    (by
      rintro _ ⟨w,hw,he⟩
      rw [hl] at hw
      cases hw
      exact he)
    (by intro κ p hp; cases hp; exact ⟨rfl,some z,hl,rfl⟩)
  imod hs with hs
  imod memUR_update asm_mem_own (some (regs !!! r₁)) _ _ _ $$ hm hv with ⟨hm,hv⟩
  imodintro
  simp only [ds_handler_lift]
  iexists es
  isplitr
  · ipureintro; trivial
  isplitr
  · ipureintro; rfl
  isplitl [hm ha]
  · simp only [asm_mod_lang,asm_state_interp]
    iframe
    iexact hi
  iapply hs $$ hr₁ hr₂ hv

end gen_lifting

@[rocq_alias dimsum.examples.iris.asm.sim_tgt_asm_Syscall]
theorem sim_tgt_asm_Syscall [AsmGS GF] (π : DSHandler (GF := GF) true Tgt (mtrans AsmLang)) (es : asm_instr) :
    ⊢ ▷ₒ (∀ regs mem, ∃ P, learn_regs P ∧ (⌜P regs⌝ -∗ asm_mem_inv mem -∗
        |~[(¡EASyscallCall (extract_syscall_args regs) mem) @ π]~>
          ∃ ret₀, RZero ↦ᵣ ret₀ ∗ ∀ ret mem', RZero ↦ᵣ ret -∗
          |~[(¿EASyscallRet ret mem') @ π]~> asm_mem_inv mem' ∗ TGT es @ π {{ - }})) -∗
      TGT (Syscall :: es) @ π {{ - }} := by
  iintro hs
  iapply sim_gen_expr_steps
  iintro %σ %ctx %he hs'
  rcases σ with ⟨x,regs,mem,instrs⟩
  cases ctx
  simp only [asm_mod_lang] at he
  subst x
  ieval (simp only [asm_mod_lang,asm_state_interp]) at hs'
  icases hs' with ⟨#hi,hm,ha⟩
  iapply sim_gen_step_end
  simp only [ts_step,ts_all_ex,ts_wand_star,ts_ex_all,ts_star_wand,ts_ord_later]
  iintro %κ %p %h
  cases h
  imodintro
  iexists AsmState.mk (AWaitingSyscall es) regs mem instrs
  isplit
  · ipureintro; rfl
  imod hs with hs
  imodintro
  simp only [ds_handler_lift]
  iintro hw
  iapply switch_mod_intro
  iintro %σ hγ hπ
  icases hs $$ %regs %mem with ⟨%P,hs⟩
  ihave %hp : ⌜P regs⌝ $$ [hs ha]
  · icases hs with ⟨hp,-⟩
    iapply learn_regs_elim $$ hp ha
  icases hs with ⟨-,hs⟩
  ihave hs := hs $$ %hp hm
  iapply switch_mod_elim $$ hγ hs
  iintro %σ' hγ ⟨%ret₀,hr,hs⟩
  icases mstate_var_merge _ $$ hγ hw with ⟨%he,hγ⟩
  subst σ'
  iapply sim_gen_step_end
  simp only [ts_step,ts_all_ex,ts_wand_star,ts_ex_all,ts_star_wand,ts_ord_later]
  iintro %κ %p %h
  cases h with
  | @SSyscallRet _ _ _ _ mem' ret =>
    imodintro
    let y : AsmState.{s} := ⟨ARunning es,<[RZero := ret]>regs,mem',instrs⟩
    iexists y
    isplit
    · ipureintro; rfl
    imodintro
    imod asm_reg_mapsto_update regs RZero ret₀ ret $$ ha hr with ⟨ha,hr⟩
    imod mstate_var_split π.ds_handler_name y $$ hγ with ⟨hγ,hγ'⟩
    imodintro
    ihave hs := hs $$ %ret %mem' hr
    iapply switch_mod_elim $$ hγ hs
    iintro %z hz ⟨hm,hwp⟩
    iapply sim_suspended_elim $$ hz hπ
    iexists y,es
    simp only [asm_mod_lang,asm_state_interp,y]
    iframe
    iexact hi

section linking
variable {ml mr : ModTrans.{s,0} asm_event}
  [VisNoAng ml] [VisNoAng mr] {addrs_l addrs_r : GSet Int}
  [Inhabited ml.m_state] [Inhabited mr.m_state] {ts : TgtSrc}
local notation "ALink" => link_trans (asm_link_filter addrs_l addrs_r) ml mr

@[rocq_alias dimsum.examples.iris.asm.asm_link_recv_switch]
def asm_link_recv_switch (π : DSHandler (GF := GF) true ts ALink) (γ : LinkingMNames ml mr)
    (p : SeqProductCase) (e : AsmEvent) : IProp GF :=
  match e with
  | EAJump rs m =>
    if rs !!! PC ∈ addrs_l then link_recv_switch.{s,0,0} π γ SPLeft none (EAJump rs m)
    else if rs !!! PC ∈ addrs_r then link_recv_switch.{s,0,0} π γ SPRight none (EAJump rs m)
    else iprop(False)
  | EASyscallRet ret m =>
    match p with
    | some ps => link_recv_switch.{s,0,0} π γ ps none (EASyscallRet ret m)
    | none => iprop(False)
  | EASyscallCall _ _ => iprop(False)

@[rocq_alias dimsum.examples.iris.asm.sim_gen_asm_link_init]
theorem sim_gen_asm_link_init {π : DSHandler (GF := GF) true ts ALink} {γ : LinkingMNames ml mr}
    (σl : ml.m_state) (σr : mr.m_state) (a : SeqProductCase) :
    ⊢ (link_left_handler.{s,0,0} π γ).ds_handler_name ⤳ σl -∗ (link_right_handler.{s,0,0} π γ).ds_handler_name ⤳ σr -∗
      π.ds_handler_name ⤳ - -∗
      link_waiting.{s,0,0} π γ a -∗ (((MLFRun none,a),σl),σr) ≈≈> π :=
  sim_gen_link_init_waiting.{s,0,0} π γ σl σr a

@[rocq_alias dimsum.examples.iris.asm.asm_link_recv_intro_Jump_left]
theorem asm_link_recv_intro_Jump_left {π : DSHandler (GF := GF) true ts ALink} {γ : LinkingMNames ml mr}
    (rs : GMap Ident Int) (m : GMap Int (Option Int)) (P : IProp GF) (hl : rs !!! PC ∈ addrs_l) :
    ⊢ link_left_handler.{s,0,0} π γ ⤆ P -∗
      ((¿[(EAJump rs m) @ link_left_handler.{s,0,0} π γ]~> Γ_link_in π none) -∗ P) -∗
      asm_link_recv_switch π γ none (EAJump rs m) := by
  simp only [asm_link_recv_switch,ite_eq_left hl,link_recv_switch]
  iintro hs hw
  iexists P
  iframe

@[rocq_alias dimsum.examples.iris.asm.asm_link_recv_intro_Jump_right]
theorem asm_link_recv_intro_Jump_right {π : DSHandler (GF := GF) true ts ALink} {γ : LinkingMNames ml mr}
    (rs : GMap Ident Int) (m : GMap Int (Option Int)) (P : IProp GF)
    (hl : rs !!! PC ∉ addrs_l) (hr : rs !!! PC ∈ addrs_r) :
    ⊢ link_right_handler.{s,0,0} π γ ⤆ P -∗
      ((¿[(EAJump rs m) @ link_right_handler.{s,0,0} π γ]~> Γ_link_in π none) -∗ P) -∗
      asm_link_recv_switch π γ none (EAJump rs m) := by
  simp only [asm_link_recv_switch,ite_eq_right hl,ite_eq_left hr,link_recv_switch]
  iintro hs hw
  iexists P
  iframe

@[rocq_alias dimsum.examples.iris.asm.asm_link_recv_intro_SyscallRet_left]
theorem asm_link_recv_intro_SyscallRet_left {π : DSHandler (GF := GF) true ts ALink} {γ : LinkingMNames ml mr}
    (ret : Int) (m : GMap Int (Option Int)) (P : IProp GF) :
    ⊢ link_left_handler.{s,0,0} π γ ⤆ P -∗
      ((¿[(EASyscallRet ret m) @ link_left_handler.{s,0,0} π γ]~> Γ_link_in π none) -∗ P) -∗
      asm_link_recv_switch π γ (some SPLeft) (EASyscallRet ret m) := by
  simp only [asm_link_recv_switch,link_recv_switch]
  iintro hs hw
  iexists P
  iframe

@[rocq_alias dimsum.examples.iris.asm.asm_link_recv_intro_SyscallRet_right]
theorem asm_link_recv_intro_SyscallRet_right {π : DSHandler (GF := GF) true ts ALink} {γ : LinkingMNames ml mr}
    (ret : Int) (m : GMap Int (Option Int)) (P : IProp GF) :
    ⊢ link_right_handler.{s,0,0} π γ ⤆ P -∗
      ((¿[(EASyscallRet ret m) @ link_right_handler.{s,0,0} π γ]~> Γ_link_in π none) -∗ P) -∗
      asm_link_recv_switch π γ (some SPRight) (EASyscallRet ret m) := by
  simp only [asm_link_recv_switch,link_recv_switch]
  iintro hs hw
  iexists P
  iframe

@[rocq_alias dimsum.examples.iris.asm.asm_link_waiting_intro_Jump]
theorem asm_link_waiting_intro_Jump {π : DSHandler (GF := GF) true ts ALink} {γ : LinkingMNames ml mr} :
    ⊢ (∀/∃{ts} rs m, ⌜rs !!! PC ∈ addrs_l ∨ rs !!! PC ∈ addrs_r⌝ -∗/∗{ts}
        |==> (|~[(¿EAJump rs m) @ π]~> |~[- @ π]~> asm_link_recv_switch π γ none (EAJump rs m))) -∗
      link_waiting.{s,0,0} π γ none := by
  iintro hs
  iapply link_waiting_intro.{s,0,0}
  cases ts <;> simp only [ts_all_ex,ts_wand_star]
  · iintro %e %p %a %e' %ok %hR
    obtain ⟨rfl,rfl,he⟩ := hR
    cases e' with
    | EASyscallCall _ _ => exact nomatch he.2.2.1
    | EASyscallRet _ _ => exact nomatch he.1
    | EAJump rs m =>
      obtain ⟨_,ha,hp,_⟩ := he
      subst a
      by_cases hl : rs !!! PC ∈ addrs_l
      · simp only [ite_eq_left hl, Option.some.injEq] at hp
        subst p
        imod hs $$ %rs %m %(Or.inl hl) with hs
        imodintro
        imod hs with hs
        simp only [asm_link_recv_switch,ite_eq_left hl]
        iexact hs
      by_cases hr : rs !!! PC ∈ addrs_r
      · simp only [ite_eq_right hl,ite_eq_left hr,Option.some.injEq] at hp
        subst p
        imod hs $$ %rs %m %(Or.inr hr) with hs
        imodintro
        imod hs with hs
        simp only [asm_link_recv_switch,ite_eq_right hl,ite_eq_left hr]
        iexact hs
      simp only [ite_eq_right hl,ite_eq_right hr] at hp
      contradiction
  · icases hs with ⟨%rs,%m,%hp,hs⟩
    iexists EAJump rs m,(if rs !!! PC ∈ addrs_l then SPLeft else SPRight),none,EAJump rs m,true
    by_cases hl : rs !!! PC ∈ addrs_l
    · simp only [asm_link_recv_switch,ite_eq_left hl]
      iframe
      ipureintro
      exact ⟨rfl,rfl,rfl,rfl,(ite_eq_left hl).symm,by simp⟩
    have hr := hp.resolve_left hl
    simp only [asm_link_recv_switch,ite_eq_right hl,ite_eq_left hr]
    iframe
    ipureintro
    exact ⟨rfl,rfl,rfl,rfl,by rw [ite_eq_right hl,ite_eq_left hr],by simp⟩

@[rocq_alias dimsum.examples.iris.asm.asm_link_waiting_intro_SyscallRet]
theorem asm_link_waiting_intro_SyscallRet {π : DSHandler (GF := GF) true ts ALink} {γ : LinkingMNames ml mr}
    (p : SeqProductSide) :
    ⊢ (∀/∃{ts} ret m, |~[(¿EASyscallRet ret m) @ π]~>
        |~[- @ π]~> asm_link_recv_switch π γ (some p) (EASyscallRet ret m)) -∗
      link_waiting.{s,0,0} π γ (some p) := by
  iintro hs
  iapply link_waiting_intro.{s,0,0}
  cases ts <;> simp only [ts_all_ex,ts_wand_star]
  · iintro %e %c %a %e' %ok %hR
    obtain ⟨rfl,rfl,he⟩ := hR
    cases e' with
    | EAJump _ _ => exact nomatch he.1
    | EASyscallCall _ _ => exact nomatch he.1
    | EASyscallRet ret m =>
      obtain ⟨hp,ha,_⟩ := he
      cases hp
      subst a
      simp only [asm_link_recv_switch]
      imodintro
      iapply hs $$ %ret %m
  · icases hs with ⟨%ret,%m,hs⟩
    iexists EASyscallRet ret m,p,none,EASyscallRet ret m,true
    isplit
    · ipureintro; simp [asm_link_filter]
    imodintro
    simp only [asm_link_recv_switch]
    iexact hs

@[rocq_alias dimsum.examples.iris.asm.asm_link_left_handler_Jump_right]
theorem asm_link_left_handler_Jump_right {π : DSHandler (GF := GF) true ts ALink} {γ : LinkingMNames ml mr}
    (P : IProp GF) (rs : GMap Ident Int) (m : GMap Int (Option Int))
    (hr : rs !!! PC ∈ addrs_r) (hl : rs !!! PC ∉ addrs_l) :
    ⊢ Γ_link_in π none -∗
      ((¿[(EAJump rs m) @ link_right_handler.{s,0,0} π γ]~> Γ_link_in π none) -∗ P) -∗
      |~[(¡EAJump rs m) @ link_left_handler.{s,0,0} π γ ⤳ link_right_handler.{s,0,0} π γ]~> P := by
  apply simple_link_left_to_right.{s,0,0} π γ
  change asm_link_filterF addrs_l addrs_r (some SPLeft) none (EAJump rs m) = _
  simp only [asm_link_filterF,ite_eq_right hl,ite_eq_left hr]
  rfl

@[rocq_alias dimsum.examples.iris.asm.asm_link_right_handler_Jump_left]
theorem asm_link_right_handler_Jump_left {π : DSHandler (GF := GF) true ts ALink} {γ : LinkingMNames ml mr}
    (P : IProp GF) (rs : GMap Ident Int) (m : GMap Int (Option Int)) (hl : rs !!! PC ∈ addrs_l) :
    ⊢ Γ_link_in π none -∗
      ((¿[(EAJump rs m) @ link_left_handler.{s,0,0} π γ]~> Γ_link_in π none) -∗ P) -∗
      |~[(¡EAJump rs m) @ link_right_handler.{s,0,0} π γ ⤳ link_left_handler.{s,0,0} π γ]~> P := by
  apply simple_link_right_to_left.{s,0,0} π γ
  change asm_link_filterF addrs_l addrs_r (some SPRight) none (EAJump rs m) = _
  simp only [asm_link_filterF,ite_eq_left hl]
  rfl

@[rocq_alias dimsum.examples.iris.asm.asm_link_left_handler_Jump_external]
theorem asm_link_left_handler_Jump_external {π : DSHandler (GF := GF) true ts ALink} {γ : LinkingMNames ml mr}
    (rs : GMap Ident Int) (m : GMap Int (Option Int))
    (hl : rs !!! PC ∉ addrs_l) (hr : rs !!! PC ∉ addrs_r) :
    ⊢ Γ_link_in π none -∗
      (|~[(¡EAJump rs m) @ π]~> link_waiting.{s,0,0} π γ none) -∗
      |~[(¡EAJump rs m) @ link_left_handler.{s,0,0} π γ] := by
  apply simple_link_left_to_env.{s,0,0} π γ
  change asm_link_filterF addrs_l addrs_r (some SPLeft) none (EAJump rs m) = _
  simp only [asm_link_filterF,ite_eq_right hl,ite_eq_right hr]
  rfl

@[rocq_alias dimsum.examples.iris.asm.asm_link_right_handler_Jump_external]
theorem asm_link_right_handler_Jump_external {π : DSHandler (GF := GF) true ts ALink} {γ : LinkingMNames ml mr}
    (rs : GMap Ident Int) (m : GMap Int (Option Int))
    (hl : rs !!! PC ∉ addrs_l) (hr : rs !!! PC ∉ addrs_r) :
    ⊢ Γ_link_in π none -∗
      (|~[(¡EAJump rs m) @ π]~> link_waiting.{s,0,0} π γ none) -∗
      |~[(¡EAJump rs m) @ link_right_handler.{s,0,0} π γ] := by
  apply simple_link_right_to_env.{s,0,0} π γ
  change asm_link_filterF addrs_l addrs_r (some SPRight) none (EAJump rs m) = _
  simp only [asm_link_filterF,ite_eq_right hl,ite_eq_right hr]
  rfl

@[rocq_alias dimsum.examples.iris.asm.asm_link_left_handler_Syscall]
theorem asm_link_left_handler_Syscall {π : DSHandler (GF := GF) true ts ALink} {γ : LinkingMNames ml mr}
    (rs : List Int) (m : GMap Int (Option Int)) :
    ⊢ Γ_link_in π none -∗
      (|~[(¡EASyscallCall rs m) @ π]~> link_waiting.{s,0,0} π γ (some SPLeft)) -∗
      |~[(¡EASyscallCall rs m) @ link_left_handler.{s,0,0} π γ] := by
  apply simple_link_left_to_env.{s,0,0} π γ
  change asm_link_filterF addrs_l addrs_r (some SPLeft) none (EASyscallCall rs m) = _
  rfl

@[rocq_alias dimsum.examples.iris.asm.asm_link_right_handler_Syscall]
theorem asm_link_right_handler_Syscall {π : DSHandler (GF := GF) true ts ALink} {γ : LinkingMNames ml mr}
    (rs : List Int) (m : GMap Int (Option Int)) :
    ⊢ Γ_link_in π none -∗
      (|~[(¡EASyscallCall rs m) @ π]~> link_waiting.{s,0,0} π γ (some SPRight)) -∗
      |~[(¡EASyscallCall rs m) @ link_right_handler.{s,0,0} π γ] := by
  apply simple_link_right_to_env.{s,0,0} π γ
  change asm_link_filterF addrs_l addrs_r (some SPRight) none (EASyscallCall rs m) = _
  rfl

end linking

attribute [irreducible] asm_link_recv_switch asm_waiting

end HotpotAsm

end DimSum.Examples
