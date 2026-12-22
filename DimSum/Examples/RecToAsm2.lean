/-
DimSum, dimsum_examples/rec_to_asm2.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
public import DimSum.Stdpp.Submap
public import DimSum.Prepost
import DimSum.Link
import DimSum.Axioms
import DimSum.Iris.WeakEmbed
public import DimSum.Examples.HeapUR
public import DimSum.Examples.MemUR

/-! Rec-to-Asm wrapper, memory injections and compatibility with linking. -/

@[expose] public section

noncomputable section
namespace DimSum.Examples

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS
local stepindex Nat
attribute [local instance] default_rec_label_params

/-! ## Register convention (16–34) -/

@[rocq_alias dimsum.examples.rec_to_asm2.args_registers]
def args_registers : List Ident :=
  [Ident.ofString "R0", Ident.ofString "R1", Ident.ofString "R2",
    Ident.ofString "R3", Ident.ofString "R4", Ident.ofString "R5",
    Ident.ofString "R6", Ident.ofString "R7", Ident.ofString "R8"]

@[rocq_alias dimsum.examples.rec_to_asm2.tmp_registers]
def tmp_registers : List Ident :=
  args_registers ++ [Ident.ofString "R9", Ident.ofString "R10", Ident.ofString "R11",
    Ident.ofString "R12", Ident.ofString "R13", Ident.ofString "R14",
    Ident.ofString "R15", Ident.ofString "R16", Ident.ofString "R17",
    Ident.ofString "R30", Ident.ofString "PC"]

@[rocq_alias dimsum.examples.rec_to_asm2.saved_registers]
def saved_registers : List Ident :=
  [Ident.ofString "R19", Ident.ofString "R20", Ident.ofString "R21",
    Ident.ofString "R22", Ident.ofString "R23", Ident.ofString "R24",
    Ident.ofString "R25", Ident.ofString "R26", Ident.ofString "R27",
    Ident.ofString "R28", Ident.ofString "R29", Ident.ofString "SP"]

@[rocq_alias dimsum.examples.rec_to_asm2.touched_registers]
def touched_registers : List Ident := tmp_registers ++ saved_registers

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_regs_ret]
def r2a_regs_ret (rs rsold : GMap Ident Int) (av : Int) : Prop :=
  rs !!! Ident.ofString "R0" = av ∧ map_preserved saved_registers rsold rs

@[rocq_alias dimsum.examples.rec_to_asm2.NoDup_touched_registers]
theorem NoDup_touched_registers : touched_registers.Nodup := by decide

/-! ## Product camera and the two ownership projections (36–80) -/

@[rocq_alias dimsum.examples.rec_to_asm2.rec_to_asmUR]
abbrev rec_to_asmUR :=
  HeapView Prov (Agree Int) (GMap Prov) ×
    Option (Agree (GMap Ident Int)) × heapUR × memUR

@[rocq_alias dimsum.examples.rec_to_asm2.rec_to_asmUR_shrink]
instance rec_to_asmUR_shrink : Shrink.{0,0} rec_to_asmUR := by solve_shrink

@[rocq_alias dimsum.examples.rec_to_asm2.rec_to_asmUR_discrete]
instance rec_to_asmUR_discrete : ORA.Discrete rec_to_asmUR :=
  inferInstanceAs (ORA.Discrete (HeapView Prov (Agree Int) (GMap Prov) ×
    Option (Agree (GMap Ident Int)) × heapUR × memUR))

section Resources
local bi (UPred rec_to_asmUR)

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_heap]
def r2a_heap : BiOwn (UPred rec_to_asmUR) heapUR where
  bi_own r := UPred.ownM (unit,unit,r,unit)
  bi_own_valid r := (UPred.ownM_valid _).trans
    (internalCmraValid_discrete.mp.trans (pure_mono fun h => h.2.2.1))
  bi_own_op x y := by
    rw [Prod.mk_op_fst,Prod.mk_op_snd,Prod.mk_op_snd]
    exact UPred.ownM_op _ _
  bi_own_bupd _ _ h := UPred.bupd_ownM_update
    (Update.prod _ .id (Update.prod _ .id (Update.prod _ h .id)))
  bi_own_core _ := inferInstance
  bi_own_proper := by intro x y e; cases e; rfl

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem]
def r2a_mem : BiOwn (UPred rec_to_asmUR) memUR where
  bi_own r := UPred.ownM (unit,unit,unit,r)
  bi_own_valid r := (UPred.ownM_valid _).trans
    (internalCmraValid_discrete.mp.trans (pure_mono fun h => h.2.2.2))
  bi_own_op x y := by
    rw [Prod.mk_op_snd,Prod.mk_op_snd,Prod.mk_op_snd]
    exact UPred.ownM_op _ _
  bi_own_bupd _ _ h := UPred.bupd_ownM_update
    (Update.prod _ .id (Update.prod _ .id (Update.prod _ .id h)))
  bi_own_core _ := inferInstance
  bi_own_proper := by intro x y e; cases e; rfl

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_shared_inj]
def r2a_shared_inj (r : HeapView Prov (Agree Int) (GMap Prov)) : rec_to_asmUR :=
  (r,unit)

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_inj]
def r2a_f2i_inj (f2i : GMap Ident Int) : rec_to_asmUR :=
  (unit,some (toAgree f2i),unit)

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_heapUR_inv]
abbrev r2a_heapUR_inv := heapUR_inv r2a_heap
@[rocq_alias dimsum.examples.rec_to_asm2.r2a_memUR_inv]
abbrev r2a_memUR_inv := memUR_inv r2a_mem

scoped notation:65 a:66 " ↦h " v:66 => heapUR_ptsto r2a_heap a (DFrac.own 1) v
scoped notation:65 a:66 " ↦h{" dq "} " v:66 => heapUR_ptsto r2a_heap a dq v
scoped notation:65 a:66 " ↦∗h " v:66 => heapUR_block r2a_heap a (DFrac.own 1) v
scoped notation:65 a:66 " ↦∗h{" dq "} " v:66 => heapUR_block r2a_heap a dq v
scoped notation:65 a:66 " ⤚h " v:66 => heapUR_dom r2a_heap a (DFrac.own 1) v
scoped notation:65 a:66 " ⤚h{" dq "} " v:66 => heapUR_dom r2a_heap a dq v
scoped notation:65 a:66 " ↦m " v:66 => memUR_ptsto r2a_mem a (DFrac.own 1) v
scoped notation:65 a:66 " ↦m{" dq "} " v:66 => memUR_ptsto r2a_mem a dq v

/-! ## Shared addresses and function tables (94–115) -/

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_shared_auth_raw]
def r2a_shared_auth_raw (ps : GMap Prov Int) : UPred rec_to_asmUR :=
  UPred.ownM (r2a_shared_inj (HeapView.Auth (.own 1) (PartialMap.map toAgree ps)))

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_shared]
def r2a_shared (p : Prov) (a : Int) : UPred rec_to_asmUR :=
  UPred.ownM (r2a_shared_inj (HeapView.Frag p .discard (toAgree a)))

instance (p : Prov) (a : Int) : Persistent (r2a_shared p a) := by
  unfold r2a_shared r2a_shared_inj
  infer_instance

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_shared_auth]
def r2a_shared_auth (ps : GMap Prov Int) : UPred rec_to_asmUR :=
  iprop(r2a_shared_auth_raw ps ∗ [∗map] p ↦ a ∈ ps, r2a_shared p a)

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_map]
abbrev r2a_mem_map (m : GMap Int (Option Int)) : UPred rec_to_asmUR :=
  iprop([∗map] a ↦ v ∈ m, a ↦m v)

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_uninit]
def r2a_mem_uninit (a len : Int) : UPred rec_to_asmUR :=
  iprop([∗list] i ∈ seqZ a len, ∃ v, i ↦m (some v))

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_full]
def r2a_f2i_full (f2i : GMap Ident Int) : UPred rec_to_asmUR :=
  UPred.ownM (r2a_f2i_inj f2i)

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_incl]
def r2a_f2i_incl (f2i : GMap Ident Int) (ins : GSet Int) : UPred rec_to_asmUR :=
  iprop(∃ full : GMap Ident Int, ⌜PartialMap.submap f2i full⌝ ∗
    ⌜∀ f i, i ∈ ins → full !! f = some i → f2i !! f = some i⌝ ∗ r2a_f2i_full full)

/-! ## Ghost state for the injection (117–229) -/

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_shared_agree]
theorem r2a_shared_agree (p : Prov) (a₁ a₂ : Int) :
    ⊢ r2a_shared p a₁ -∗ r2a_shared p a₂ -∗ ⌜a₁ = a₂⌝ := by
  unfold r2a_shared
  refine wand_intro (wand_intro ((sep_mono emp_sep.mp .rfl).trans
    ((UPred.ownM_op _ _).mpr.trans ((UPred.ownM_valid _).trans
      (internalCmraValid_discrete.mp.trans (pure_mono ?_))))))
  exact fun h => toAgree_op_valid_iff_eq.mp (HeapView.frag_op_valid_iff.mp h.1).2

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_shared_agree_big]
theorem r2a_shared_agree_big (ps : GMap Prov Int) (p : Prov) (a : Int) :
    ⊢ ([∗map] q ↦ z ∈ ps, r2a_shared q z) -∗ r2a_shared p a -∗
      ⌜a = (ps !! p).getD a⌝ := by
  iintro hps hp
  cases he : ps !! p with
  | none => ipureintro; rfl
  | some z =>
    ihave hz := bigSepM_lookup he $$ hps
    ihave %ha := r2a_shared_agree p z a $$ hz hp
    ipureintro
    exact ha.symm

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_shared_alloc_raw]
theorem r2a_shared_alloc_raw (p : Prov) (a : Int) (inj : GMap Prov Int) (hp : inj !! p = none) :
    r2a_shared_auth_raw inj ⊢ |==> (r2a_shared_auth_raw (<[p := a]>inj) ∗ r2a_shared p a) := by
  unfold r2a_shared_auth_raw r2a_shared r2a_shared_inj
  rw [map_insert]
  refine Entails.trans ?_ (bupd_mono (UPred.ownM_op _ _).mp)
  refine UPred.bupd_ownM_update (Update.prod _ ?_ ?_)
  · exact HeapView.update_one_alloc (by rw [get?_map,hp]; rfl) DFrac.valid_discard Agree.toAgree_valid
  · change (unit : Option (Agree (GMap Ident Int)) × heapUR × memUR) ~~> unit • unit
    rw [unit_left_id]

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_shared_alloc]
theorem r2a_shared_alloc (p : Prov) (a : Int) (inj : GMap Prov Int) (hp : inj !! p = none) :
    r2a_shared_auth inj ⊢ |==> (r2a_shared_auth (<[p := a]>inj) ∗ r2a_shared p a) := by
  unfold r2a_shared_auth
  iintro ⟨ha,hs⟩
  imod r2a_shared_alloc_raw p a inj hp $$ ha with ⟨ha,#hp⟩
  imodintro
  iframe ha
  rw [(bigSepM_insert hp).to_eq]
  iframe hs
  isplit
  · iexact hp
  iexact hp

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_shared_lookup_raw]
theorem r2a_shared_lookup_raw (p : Prov) (a : Int) (inj : GMap Prov Int) :
    ⊢ r2a_shared_auth_raw inj -∗ r2a_shared p a -∗ ⌜inj !! p = some a⌝ := by
  unfold r2a_shared_auth_raw r2a_shared
  refine wand_intro (wand_intro ((sep_mono emp_sep.mp .rfl).trans
    ((UPred.ownM_op _ _).mpr.trans ((UPred.ownM_valid _).trans
      (internalCmraValid_discrete.mp.trans (pure_mono ?_))))))
  intro hv
  obtain ⟨w,_,_,hw,_,hi⟩ := HeapView.auth_op_frag_valid_total_discrete_iff hv.1
  rw [get?_map,Option.map_eq_some_iff] at hw
  obtain ⟨v,hv,rfl⟩ := hw
  exact (Agree.toAgree_included.mp hi).symm ▸ hv

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_shared_lookup]
theorem r2a_shared_lookup (p : Prov) (a : Int) (inj : GMap Prov Int) :
    ⊢ r2a_shared_auth inj -∗ r2a_shared p a -∗ ⌜inj !! p = some a⌝ := by
  unfold r2a_shared_auth
  iintro ⟨ha,-⟩ hp
  iapply r2a_shared_lookup_raw p a inj $$ ha hp

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_shared_lookup_big]
theorem r2a_shared_lookup_big (inj' inj : GMap Prov Int) :
    ⊢ r2a_shared_auth inj -∗ ([∗map] p ↦ a ∈ inj', r2a_shared p a) -∗
      ⌜PartialMap.submap inj' inj⌝ := by
  induction inj' using LawfulFiniteMap.induction_on with
  | hemp =>
    iintro - -
    ipureintro
    exact map_empty_subseteq inj
  | hins p a m hp ih =>
    iintro ha hs
    icases (bigSepM_insert hp).mp $$ hs with ⟨hp,hs⟩
    ihave %hsub := ih $$ ha hs
    ihave %he := r2a_shared_lookup p a inj $$ ha hp
    ipureintro
    exact insert_subseteq_l m inj p a he hsub

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_shared_alloc_big_raw]
theorem r2a_shared_alloc_big_raw (inj inj' : GMap Prov Int) (hs : PartialMap.submap inj inj') :
    r2a_shared_auth inj ⊢ |==> r2a_shared_auth inj' := by
  have hd : inj ##ₘ PartialMap.difference inj' inj := map_disjoint_difference_r' inj inj'
  have he : PartialMap.difference inj' inj ∪ₘ inj = inj' :=
    (map_union_comm _ _ hd).symm.trans (union_difference_cancel hs)
  rw [← he]
  clear he hs
  generalize PartialMap.difference inj' inj = m at hd ⊢
  induction m using LawfulFiniteMap.induction_on with
  | hemp => rw [map_empty_union]; exact BIUpdate.intro
  | hins p a m hp ih =>
    obtain ⟨hp',hd'⟩ := (disjoint_insert_left_iff hp).mp (disjoint_comm hd)
    rw [← insert_union_l]
    iintro ha
    imod ih (disjoint_comm hd') $$ ha with ha
    imod r2a_shared_alloc p a _ ((lookup_union_None _ _ _).mpr ⟨hp,hp'⟩) $$ ha with ⟨ha,-⟩
    imodintro
    iexact ha

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_shared_alloc_big]
theorem r2a_shared_alloc_big (inj inj' : GMap Prov Int) (hs : PartialMap.submap inj inj') :
    r2a_shared_auth inj ⊢ |==>
      (r2a_shared_auth inj' ∗ [∗map] p ↦ a ∈ inj', r2a_shared p a) := by
  iintro ha
  imod r2a_shared_alloc_big_raw inj inj' hs $$ ha with ha
  unfold r2a_shared_auth
  icases ha with ⟨ha,#hs⟩
  imodintro
  iframe ha
  isplit
  · iexact hs
  iexact hs

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_shared_auth_shared]
theorem r2a_shared_auth_shared (inj : GMap Prov Int) :
    r2a_shared_auth inj ⊢ [∗map] p ↦ a ∈ inj, r2a_shared p a := by
  unfold r2a_shared_auth
  iintro ⟨-,hs⟩
  iexact hs

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_map_union]
theorem r2a_mem_map_union (m₁ m₂ : GMap Int (Option Int)) (hd : m₁ ##ₘ m₂) :
    r2a_mem_map (m₁ ∪ₘ m₂) ⊣⊢ r2a_mem_map m₁ ∗ r2a_mem_map m₂ :=
  bigSepM_union hd

/-! ## Function-table agreement and inclusion (231–368) -/

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_full_agree]
theorem r2a_f2i_full_agree (f2i₁ f2i₂ : GMap Ident Int) :
    ⊢ r2a_f2i_full f2i₁ -∗ r2a_f2i_full f2i₂ -∗ ⌜f2i₁ = f2i₂⌝ := by
  unfold r2a_f2i_full
  refine wand_intro (wand_intro ((sep_mono emp_sep.mp .rfl).trans
    ((UPred.ownM_op _ _).mpr.trans ((UPred.ownM_valid _).trans
      (internalCmraValid_discrete.mp.trans (pure_mono ?_))))))
  exact fun h => toAgree_op_valid_iff_eq.mp h.2.1

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_incl_from_full]
theorem r2a_f2i_incl_from_full (full f2i : GMap Ident Int) (ins : GSet Int)
    (hs : PartialMap.submap f2i full)
    (hi : ∀ f i, i ∈ ins → full !! f = some i → f2i !! f = some i) :
    ⊢ r2a_f2i_full full -∗ r2a_f2i_incl f2i ins := by
  unfold r2a_f2i_incl
  iintro hf
  iexists full
  iframe
  ipureintro
  exact ⟨hs,hi⟩

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_incl_to_full]
theorem r2a_f2i_incl_to_full (f2i : GMap Ident Int) (ins : GSet Int) :
    ⊢ r2a_f2i_incl f2i ins -∗
      ∃ full, ⌜r2a_f2i_full full ⊢ r2a_f2i_incl f2i ins⌝ ∗ r2a_f2i_full full := by
  unfold r2a_f2i_incl
  iintro ⟨%full,%hs,%hi,hf⟩
  iexists full
  iframe
  ipureintro
  exact wand_entails (r2a_f2i_incl_from_full full f2i ins hs hi)

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_incl_in_ins]
theorem r2a_f2i_incl_in_ins (f : Ident) (i : Int) (f2i : GMap Ident Int) (ins : GSet Int)
    (hi : i ∈ ins) :
    ⊢ r2a_f2i_incl f2i ins -∗ r2a_f2i_incl (<[f := i]>∅) ∅ -∗ ⌜f2i !! f = some i⌝ := by
  unfold r2a_f2i_incl
  iintro ⟨%full,%_,%hins,hf⟩ ⟨%full',%hs,%_,hf'⟩
  ihave %he := r2a_f2i_full_agree full' full $$ hf' hf
  subst full'
  ipureintro
  exact hins f i hi (lookup_weaken _ _ _ _ (get?_insert_eq rfl) hs)

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_incl_agree_f]
theorem r2a_f2i_incl_agree_f (f : Ident) (i₁ i₂ : Int) (f2i₁ f2i₂ : GMap Ident Int)
    (ins₁ ins₂ : GSet Int) (h₁ : f2i₁ !! f = some i₁) (h₂ : f2i₂ !! f = some i₂) :
    ⊢ r2a_f2i_incl f2i₁ ins₁ -∗ r2a_f2i_incl f2i₂ ins₂ -∗ ⌜i₁ = i₂⌝ := by
  unfold r2a_f2i_incl
  iintro ⟨%full,%hs,%_,hf⟩ ⟨%full',%hs',%_,hf'⟩
  ihave %he := r2a_f2i_full_agree full' full $$ hf' hf
  subst full'
  ipureintro
  exact Option.some.inj ((hs f i₁ h₁).symm.trans (hs' f i₂ h₂))

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_incl_subset_r]
theorem r2a_f2i_incl_subset_r (f2i : GMap Ident Int) (ins₁ ins₂ : GSet Int) (hs : ins₂ ⊆ ins₁) :
    ⊢ r2a_f2i_incl f2i ins₁ -∗ r2a_f2i_incl f2i ins₂ := by
  unfold r2a_f2i_incl
  iintro ⟨%full,%hsub,%hins,hf⟩
  iexists full
  iframe
  ipureintro
  exact ⟨hsub,fun f i hi => hins f i (hs i hi)⟩

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_incl_subset_l]
theorem r2a_f2i_incl_subset_l (f2i₁ f2i₂ : GMap Ident Int) (ins : GSet Int)
    (hs : PartialMap.submap f2i₂ f2i₁)
    (hi : ∀ i f, i ∈ ins → f2i₁ !! f = some i → f2i₂ !! f = some i) :
    ⊢ r2a_f2i_incl f2i₁ ins -∗ r2a_f2i_incl f2i₂ ins := by
  unfold r2a_f2i_incl
  iintro ⟨%full,%hsub,%hins,hf⟩
  iexists full
  iframe
  ipureintro
  exact ⟨fun f i he => hsub f i (hs f i he),fun f i hm he => hi i f hm (hins f i hm he)⟩

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_incl_union]
theorem r2a_f2i_incl_union (f2i₁ f2i₂ : GMap Ident Int) (ins₁ ins₂ : GSet Int)
    (hag : map_agree f2i₁ f2i₂)
    (hi₁ : ∀ i f, i ∈ ins₁ → f2i₂ !! f = some i → f2i₁ !! f = some i)
    (hi₂ : ∀ i f, i ∈ ins₂ → f2i₁ !! f = some i → f2i₂ !! f = some i) :
    r2a_f2i_incl (f2i₁ ∪ₘ f2i₂) (ins₁ ∪ ins₂) ⊣⊢
      r2a_f2i_incl f2i₁ ins₁ ∗ r2a_f2i_incl f2i₂ ins₂ := by
  unfold r2a_f2i_incl
  constructor
  · haveI : ∀ f2i, Persistent (r2a_f2i_full f2i) := by
      intro f2i; unfold r2a_f2i_full r2a_f2i_inj; infer_instance
    iintro ⟨%full,%hsub,%hins,#hf⟩
    isplit
    · iexists full
      iframe hf
      ipureintro
      refine ⟨fun f i he => hsub f i (map_union_subseteq_l _ f2i₂ f i he),?_⟩
      intro f i hm he
      rcases (lookup_union_Some_raw _ _ _ _).mp (hins f i (mem_union.mpr (.inl hm)) he) with h|h
      · exact h
      exact hi₁ i f hm h.2
    · iexists full
      iframe hf
      ipureintro
      refine ⟨fun f i he => hsub f i (map_union_subseteq_agree_r _ _ hag f i he),?_⟩
      intro f i hm he
      rcases (lookup_union_Some_raw _ _ _ _).mp (hins f i (mem_union.mpr (.inr hm)) he) with h|h
      · exact hi₂ i f hm h
      exact h.2
  · iintro ⟨⟨%full,%hs₁,%hi₁,hf⟩,%full',%hs₂,%hi₂,hf'⟩
    ihave %he := r2a_f2i_full_agree full' full $$ hf' hf
    subst full'
    iexists full
    iframe hf
    ipureintro
    constructor
    · exact map_union_least _ _ _ hs₁ hs₂
    intro f i hm he
    exact (lookup_union_Some_agree _ _ f i hag).mpr
      ((mem_union.mp hm).imp (fun h => hi₁ f i h he) (fun h => hi₂ f i h he))

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_incl_single]
theorem r2a_f2i_incl_single (f2i : GMap Ident Int) (ins : GSet Int) (f : Ident) (i : Int)
    (hf : f2i !! f = some i) :
    ⊢ r2a_f2i_incl f2i ins -∗ r2a_f2i_incl (<[f := i]>∅) ∅ := by
  iintro h
  iapply r2a_f2i_incl_subset_l f2i _ ∅ ((map_singleton_subseteq_l _ _ _).mpr hf)
    (fun _ _ h => (mem_empty h).elim)
  iapply r2a_f2i_incl_subset_r f2i ins ∅ (fun _ h => (mem_empty h).elim) $$ h

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_full_incl]
theorem r2a_f2i_full_incl (f2i f2i₂ : GMap Ident Int) (ins : GSet Int) :
    ⊢ r2a_f2i_full f2i -∗ r2a_f2i_incl f2i₂ ins -∗ ⌜PartialMap.submap f2i₂ f2i⌝ := by
  unfold r2a_f2i_incl
  iintro hf ⟨%full,%hs,%_,hf'⟩
  ihave %he := r2a_f2i_full_agree f2i full $$ hf hf'
  ipureintro
  exact he.symm ▸ hs

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_full_singleton]
theorem r2a_f2i_full_singleton (f2i : GMap Ident Int) (f : Ident) (i : Int) (ins : GSet Int) :
    ⊢ r2a_f2i_full f2i -∗ r2a_f2i_incl (<[f := i]>∅) ins -∗ ⌜f2i !! f = some i⌝ := by
  iintro hf hi
  ihave %hs := r2a_f2i_full_incl _ _ _ $$ hf hi
  ipureintro
  exact lookup_weaken _ _ _ _ (get?_insert_eq rfl) hs

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_full_to_singleton]
theorem r2a_f2i_full_to_singleton (f2i : GMap Ident Int) (f : Ident) (i : Int)
    (hf : f2i !! f = some i) :
    ⊢ r2a_f2i_full f2i -∗ r2a_f2i_incl (<[f := i]>∅) ∅ :=
  r2a_f2i_incl_from_full _ _ _ ((map_singleton_subseteq_l _ _ _).mpr hf)
    (fun _ _ h => (mem_empty h).elim)

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_full_pers]
instance r2a_f2i_full_pers (f2i : GMap Ident Int) : Persistent (r2a_f2i_full f2i) := by
  unfold r2a_f2i_full r2a_f2i_inj
  infer_instance

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_incl_pers]
instance r2a_f2i_incl_pers (f2i : GMap Ident Int) (ins : GSet Int) :
    Persistent (r2a_f2i_incl f2i ins) := by
  unfold r2a_f2i_incl
  infer_instance

end Resources

/-! ## Trading a function table between embeddings (370–413) -/

section Trader
variable {PROP : Type _} [BI PROP]
  (W₁ W₂ : BiWeakEmbed (UPred rec_to_asmUR) PROP)
local bi PROP

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_trader]
def r2a_f2i_trader : PROP :=
  iprop(∃ f2i, ⌈r2a_f2i_full f2i @ᵂ W₁⌉ ∗ ⌈r2a_f2i_full f2i @ᵂ W₂⌉)

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_trader_pers]
instance r2a_f2i_trader_pers : Persistent (r2a_f2i_trader W₁ W₂) := by
  unfold r2a_f2i_trader
  infer_instance

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_trade_full]
theorem r2a_f2i_trade_full [BIAffine PROP] (f2i : GMap Ident Int) :
    ⊢ r2a_f2i_trader W₁ W₂ -∗ ⌈r2a_f2i_full f2i @ᵂ W₁⌉ -∗ ⌈r2a_f2i_full f2i @ᵂ W₂⌉ := by
  unfold r2a_f2i_trader
  iintro ⟨%full,h₁,h₂⟩ hf
  ihave %he := r2a_f2i_full_agree full f2i $$ h₁ hf
  subst full
  iexact h₂

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_trade_incl]
theorem r2a_f2i_trade_incl [BIAffine PROP] (f2i : GMap Ident Int) (ins : GSet Int) :
    ⊢ r2a_f2i_trader W₁ W₂ -∗ ⌈r2a_f2i_incl f2i ins @ᵂ W₁⌉ -∗
      ⌈r2a_f2i_incl f2i ins @ᵂ W₂⌉ := by
  unfold r2a_f2i_trader r2a_f2i_incl
  iintro ⟨%full,h₁,h₂⟩ ⟨%full',%hs,%hi,hf⟩
  ihave %he := r2a_f2i_full_agree full' full $$ hf h₁
  subst full'
  iexists full
  iframe
  ipureintro
  exact ⟨hs,hi⟩

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_trader_init]
theorem r2a_f2i_trader_init (f2i : GMap Ident Int) :
    ⊢ ⌈r2a_f2i_full f2i @ᵂ W₁⌉ -∗ ⌈r2a_f2i_full f2i @ᵂ W₂⌉ -∗ r2a_f2i_trader W₁ W₂ := by
  unfold r2a_f2i_trader
  iintro h₁ h₂
  iexists f2i
  iframe

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_f2i_trader_switch]
theorem r2a_f2i_trader_switch :
    ⊢ r2a_f2i_trader W₁ W₂ -∗ r2a_f2i_trader W₂ W₁ := by
  unfold r2a_f2i_trader
  iintro ⟨%full,h₁,h₂⟩
  iexists full
  iframe

end Trader

attribute [irreducible] r2a_f2i_trader

/-! ## Agreement of functions with the protected instruction addresses (415–478) -/

local bi (UPred rec_to_asmUR)

@[rocq_alias dimsum.examples.rec_to_asm2.f2i_fns_ins_wf]
def f2i_fns_ins_wf (f2i : GMap Ident Int) (fns : GSet Ident) (ins : GSet Int) : Prop :=
  map_Forall (fun f i => i ∈ ins ↔ f ∈ fns) f2i ∧ fns ⊆ FiniteMap.dom_set f2i

@[rocq_alias dimsum.examples.rec_to_asm2.f2i_fns_ins_wf_in_ins]
theorem f2i_fns_ins_wf_in_ins (f2i : GMap Ident Int) (fns : GSet Ident) (ins : GSet Int)
    (f : Ident) (i : Int) (hw : f2i_fns_ins_wf f2i fns ins) (hi : i ∈ ins) :
    ⊢ r2a_f2i_incl f2i ins -∗ r2a_f2i_incl (<[f := i]>∅) ∅ -∗ ⌜f ∈ fns⌝ := by
  iintro ht hf
  ihave %hl := r2a_f2i_incl_in_ins f i f2i ins hi $$ ht hf
  ipureintro
  exact (hw.1 f i hl).mp hi

@[rocq_alias dimsum.examples.rec_to_asm2.f2i_fns_ins_wf_in_fns]
theorem f2i_fns_ins_wf_in_fns (f2i : GMap Ident Int) (fns : GSet Ident) (ins : GSet Int)
    (f : Ident) (i : Int) (hw : f2i_fns_ins_wf f2i fns ins) (hf : f ∈ fns) :
    ⊢ r2a_f2i_incl f2i ins -∗ r2a_f2i_incl (<[f := i]>∅) ∅ -∗ ⌜i ∈ ins⌝ := by
  obtain ⟨i',hl⟩ := Option.isSome_iff_exists.mp (mem_dom_set.mp (hw.2 f hf))
  iintro ht hs
  ihave %he := r2a_f2i_incl_agree_f f i' i f2i (<[f := i]>∅) ins ∅ hl (get?_insert_eq rfl) $$ ht hs
  ipureintro
  exact he ▸ (hw.1 f i' hl).mpr hf

@[rocq_alias dimsum.examples.rec_to_asm2.f2i_fns_ins_wf_not_in_ins]
theorem f2i_fns_ins_wf_not_in_ins (f2i : GMap Ident Int) (fns : GSet Ident) (ins : GSet Int)
    (f : Ident) (i : Int) (hw : f2i_fns_ins_wf f2i fns ins) (hi : i ∉ ins) :
    ⊢ r2a_f2i_incl f2i ins -∗ r2a_f2i_incl (<[f := i]>∅) ∅ -∗ ⌜f ∉ fns⌝ := by
  iintro ht hs
  by_cases hf : f ∈ fns
  · ihave %he := f2i_fns_ins_wf_in_fns f2i fns ins f i hw hf $$ ht hs
    ipureintro
    exact (hi he).elim
  ipureintro
  exact hf

@[rocq_alias dimsum.examples.rec_to_asm2.f2i_fns_ins_wf_not_in_fns]
theorem f2i_fns_ins_wf_not_in_fns (f2i : GMap Ident Int) (fns : GSet Ident) (ins : GSet Int)
    (f : Ident) (i : Int) (hw : f2i_fns_ins_wf f2i fns ins) (hf : f ∉ fns) :
    ⊢ r2a_f2i_incl f2i ins -∗ r2a_f2i_incl (<[f := i]>∅) ∅ -∗ ⌜i ∉ ins⌝ := by
  iintro ht hs
  by_cases hi : i ∈ ins
  · ihave %he := f2i_fns_ins_wf_in_ins f2i fns ins f i hw hi $$ ht hs
    ipureintro
    exact (hf he).elim
  ipureintro
  exact hi

@[rocq_alias dimsum.examples.rec_to_asm2.f2i_fns_ins_wf_in_fns_pure]
theorem f2i_fns_ins_wf_in_fns_pure (f2i : GMap Ident Int) (fns : GSet Ident) (ins : GSet Int)
    (f : Ident) (i : Int) (hw : f2i_fns_ins_wf f2i fns ins) (he : f2i !! f = some i)
    (hf : f ∈ fns) : i ∈ ins := (hw.1 f i he).mpr hf

@[rocq_alias dimsum.examples.rec_to_asm2.f2i_fns_ins_wf_in_ins_pure]
theorem f2i_fns_ins_wf_in_ins_pure (f2i : GMap Ident Int) (fns : GSet Ident) (ins : GSet Int)
    (f : Ident) (i : Int) (hw : f2i_fns_ins_wf f2i fns ins) (he : f2i !! f = some i)
    (hi : i ∈ ins) : f ∈ fns := (hw.1 f i he).mp hi

end DimSum.Examples
