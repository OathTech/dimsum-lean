/-
DimSum, dimsum_examples/rec_to_asm2.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
public import DimSum.Stdpp.Submap
public import DimSum.Stdpp.SeqZ
public import DimSum.Stdpp.Imap
public import DimSum.Stdpp.Locked
public import DimSum.Prepost
import DimSum.Stdpp.Array
import DimSum.Link
import DimSum.Axioms
import DimSum.Iris.WeakEmbed
import DimSum.Examples.Rec
import DimSum.Examples.Asm
import DimSum.Iris.Adapter.BigOp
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

@[instance, rocq_alias dimsum.examples.rec_to_asm2.rec_to_asmUR_shrink]
opaque rec_to_asmUR_shrink : Shrink.{0,0} rec_to_asmUR := by solve_shrink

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
  iintro ha hs
  iinduction inj' using LawfulFiniteMap.induction_on generalizing ha hs with
  | hemp =>
    ipureintro
    exact map_empty_subseteq inj
  | hins p a m hp ih =>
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
  iintro ha
  iinduction m using LawfulFiniteMap.induction_on generalizing %hd ha with
  | hemp =>
    rw [map_empty_union]
    imodintro
    iexact ha
  | hins p a m hp ih =>
    obtain ⟨hp',hd'⟩ := (disjoint_insert_left_iff hp).mp (disjoint_comm hd)
    imod ih $$ %(disjoint_comm hd') ha with ha
    rw [← insert_union_l]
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

section Injections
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

/-! ## Value translation and the shared block invariant (480–557) -/

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_val_rel]
def r2a_val_rel (iv : RecVal) (av : Int) : UPred rec_to_asmUR :=
  match iv with
  | ValNum z => iprop(⌜av = z⌝)
  | ValBool b => iprop(⌜av = bool_to_Z b⌝)
  | ValFn f => r2a_f2i_incl (<[f := av]>∅) ∅
  | ValLoc l _ => iprop(∃ z, ⌜av = z + l.2⌝ ∗ r2a_shared l.1 z)

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_val_rel_pers]
instance r2a_val_rel_pers (iv : RecVal) (av : Int) : Persistent (r2a_val_rel iv av) := by
  cases iv <;> simp only [r2a_val_rel] <;> infer_instance

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_in_inj_inv]
def r2a_in_inj_inv (inj : GMap Prov Int) (rem : List Prov) : UPred rec_to_asmUR :=
  iprop([∗map] p ↦ a ∈ inj, ⌜p ∈ rem⌝ ∨
    ∃ (bi : GMap Int Int) (bs : GMap Int RecVal), p ↦∗h bs ∗ r2a_mem_map (PartialMap.map some (FiniteMap.kmap (a + ·) bi)) ∗
        [∗map] _o ↦ av;v ∈ bi;bs, r2a_val_rel v av)

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_in_inj]
def r2a_in_inj (rem : List Prov) : UPred rec_to_asmUR :=
  iprop(∃ inj, r2a_shared_auth inj ∗ r2a_in_inj_inv inj rem)

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_in_inj_inv_borrow]
theorem r2a_in_inj_inv_borrow (p : Prov) (a : Int) (rem : List Prov) (inj : GMap Prov Int)
    (hp : p ∉ rem) (ha : inj !! p = some a) :
    ⊢ r2a_in_inj_inv inj rem -∗
      ∃ (bi : GMap Int Int) (bs : GMap Int RecVal), r2a_in_inj_inv inj (p::rem) ∗
        p ↦∗h bs ∗ r2a_mem_map (PartialMap.map some (FiniteMap.kmap (a + ·) bi)) ∗
        [∗map] _o ↦ av;v ∈ bi;bs, r2a_val_rel v av := by
  unfold r2a_in_inj_inv
  iintro hi
  ihave ⟨(h|⟨%bi,%bs,hb⟩),hk⟩ := bigSepM_lookup_acc_impl ha $$ hi
  · icases h with %h
    exact (hp h).elim
  iexists bi,bs
  isplitr [hb]
  · iapply hk
    · imodintro
      iintro %q %z %_ %_ (hm|h)
      · icases hm with %hm
        ileft
        ipureintro
        exact List.mem_cons_of_mem _ hm
      iright
      iexact h
    ileft
    ipureintro
    exact List.mem_cons_self
  iexact hb

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_in_inj_inv_split]
theorem r2a_in_inj_inv_split (inj' inj : GMap Prov Int) (hs : PartialMap.submap inj' inj) :
    r2a_in_inj_inv inj [] ⊣⊢
      r2a_in_inj_inv inj' [] ∗ r2a_in_inj_inv (PartialMap.difference inj inj') [] := by
  unfold r2a_in_inj_inv
  conv => lhs; rw [← union_difference_cancel hs]
  exact bigSepM_union (map_disjoint_difference_r' inj' inj)

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_in_inj_inv_combine]
theorem r2a_in_inj_inv_combine (inj' inj : GMap Prov Int) :
    ⊢ r2a_in_inj_inv inj [] -∗ r2a_in_inj_inv inj' [] -∗ r2a_in_inj_inv (inj ∪ₘ inj') [] := by
  unfold r2a_in_inj_inv
  exact big_sepM_union_2 _ inj inj' (fun _ _ => inferInstance)

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_in_inj_inv_return]
theorem r2a_in_inj_inv_return (i : Nat) (p : Prov) (bi : GMap Int Int) (bs : GMap Int RecVal)
    (a : Int) (rem : List Prov) (inj : GMap Prov Int) (hp : rem[i]? = some p)
    (ha : inj !! p = some a) :
    ⊢ r2a_in_inj_inv inj rem -∗ p ↦∗h bs -∗ r2a_mem_map (PartialMap.map some (FiniteMap.kmap (a + ·) bi)) -∗
      ([∗map] _o ↦ av;v ∈ bi;bs, r2a_val_rel v av) -∗ r2a_in_inj_inv inj (rem.eraseIdx i) := by
  unfold r2a_in_inj_inv
  iintro hi hs hm hva
  ihave ⟨-,hk⟩ := bigSepM_lookup_acc_impl ha $$ hi
  iapply hk $$ [] [hs hm hva]
  · imodintro
    iintro %q %z %_ %hne (hq|h)
    · icases hq with %hq
      ileft
      ipureintro
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hq
      exact List.mem_eraseIdx_iff_getElem?.mpr
        ⟨j,fun he => hne (Option.some.inj (hj.symm.trans (he.symm ▸ hp))),hj⟩
    iright
    iexact h
  iright
  iexists bi,bs
  iframe

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_in_inj_inv_return0]
theorem r2a_in_inj_inv_return0 (p : Prov) (bi : GMap Int Int) (bs : GMap Int RecVal)
    (a : Int) (rem : List Prov) (inj : GMap Prov Int) (ha : inj !! p = some a) :
    ⊢ r2a_in_inj_inv inj (p::rem) -∗ p ↦∗h bs -∗ r2a_mem_map (PartialMap.map some (FiniteMap.kmap (a + ·) bi)) -∗
      ([∗map] _o ↦ av;v ∈ bi;bs, r2a_val_rel v av) -∗ r2a_in_inj_inv inj rem :=
  r2a_in_inj_inv_return 0 p bi bs a (p::rem) inj rfl ha

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_in_inj_init]
theorem r2a_in_inj_init : ⊢ r2a_shared_auth ∅ -∗ r2a_in_inj [] := by
  unfold r2a_in_inj r2a_in_inj_inv
  iintro h
  iexists ∅
  iframe
  iapply bigSepM_empty
  itrivial

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_in_inj_borrow]
theorem r2a_in_inj_borrow (p : Prov) (a : Int) (rem : List Prov) (hp : p ∉ rem) :
    ⊢ r2a_in_inj rem -∗ r2a_shared p a -∗
      ∃ (bi : GMap Int Int) (bs : GMap Int RecVal), r2a_in_inj (p::rem) ∗
        p ↦∗h bs ∗ r2a_mem_map (PartialMap.map some (FiniteMap.kmap (a + ·) bi)) ∗
        [∗map] _o ↦ av;v ∈ bi;bs, r2a_val_rel v av := by
  unfold r2a_in_inj
  iintro ⟨%inj,ha,hi⟩ hs
  ihave %he := r2a_shared_lookup p a inj $$ ha hs
  ihave ⟨%bi,%bs,hi,hb⟩ := r2a_in_inj_inv_borrow p a rem inj hp he $$ hi
  iexists bi,bs
  isplitr [hb]
  · iexists inj
    iframe
  iexact hb

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_in_inj_return]
theorem r2a_in_inj_return (i : Nat) (p : Prov) (bi : GMap Int Int) (bs : GMap Int RecVal)
    (a : Int) (rem : List Prov) (hp : rem[i]? = some p) :
    ⊢ r2a_in_inj rem -∗ r2a_shared p a -∗ p ↦∗h bs -∗ r2a_mem_map (PartialMap.map some (FiniteMap.kmap (a + ·) bi)) -∗
      ([∗map] _o ↦ av;v ∈ bi;bs, r2a_val_rel v av) -∗ r2a_in_inj (rem.eraseIdx i) := by
  unfold r2a_in_inj
  iintro ⟨%inj,ha,hi⟩ hs hb hm hv
  ihave %he := r2a_shared_lookup p a inj $$ ha hs
  iexists inj
  iframe ha
  iapply r2a_in_inj_inv_return i p bi bs a rem inj hp he $$ hi hb hm hv

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_in_inj_return0]
theorem r2a_in_inj_return0 (p : Prov) (bi : GMap Int Int) (bs : GMap Int RecVal)
    (a : Int) (rem : List Prov) :
    ⊢ r2a_in_inj (p::rem) -∗ r2a_shared p a -∗ p ↦∗h bs -∗ r2a_mem_map (PartialMap.map some (FiniteMap.kmap (a + ·) bi)) -∗
      ([∗map] _o ↦ av;v ∈ bi;bs, r2a_val_rel v av) -∗ r2a_in_inj rem :=
  r2a_in_inj_return 0 p bi bs a (p::rem) rfl

/-! ## Using shared blocks (597–692) -/

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_in_inj_lookup]
theorem r2a_in_inj_lookup (h : HeapState) (mem : GMap Int (Option Int)) (l : Loc)
    (a : Int) (v : RecVal) (rem : List Prov) (hl : h.h_heap !! l = some v) (hp : l.1 ∉ rem) :
    ⊢ r2a_heapUR_inv h -∗ r2a_memUR_inv mem -∗ r2a_in_inj rem -∗ r2a_shared l.1 a -∗
      ∃ av, ⌜mem !! (a + l.2) = some (some av)⌝ ∗ r2a_val_rel v av := by
  iintro hh hm hi hs
  ihave ⟨%bi,%bs,-,hb,hm',hv⟩ := r2a_in_inj_borrow l.1 a rem hp $$ hi hs
  ihave %hh' := heapUR_lookup_block1 r2a_heap h _ bs l v hl $$ hh hb
  ihave ⟨%av,%he,hv⟩ := bigSepM2_lookup_right (fun _ z v => r2a_val_rel v z) bi bs l.2 v hh' $$ hv
  have hl' : (PartialMap.map some (FiniteMap.kmap (a + ·) bi : GMap Int Int)) !!
      (a + l.2) = some (some av) := by
    rw [get?_map,lookup_kmap_at (a + ·),he]
    rfl
  ihave ha := bigSepM_lookup hl' $$ hm'
  ihave %he := memUR_lookup r2a_mem mem _ _ _ $$ hm ha
  iexists av
  iframe
  ipureintro
  exact he

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_in_inj_update]
theorem r2a_in_inj_update (h : HeapState) (mem : GMap Int (Option Int)) (l : Loc)
    (a : Int) (v : RecVal) (av : Int) (rem : List Prov) (hp : l.1 ∉ rem) (hl : heap_alive h l) :
    ⊢ r2a_heapUR_inv h -∗ r2a_memUR_inv mem -∗ r2a_in_inj rem -∗ r2a_shared l.1 a -∗
      r2a_val_rel v av ==∗ r2a_heapUR_inv (heap_update h l v) ∗
      r2a_memUR_inv (<[a + l.2 := some av]>mem) ∗ r2a_in_inj rem := by
  obtain ⟨old,hold⟩ := Option.isSome_iff_exists.mp hl
  iintro hh hm hi #hs hv
  ihave ⟨%bi,%bs,hi,hb,hm',#hvs⟩ := r2a_in_inj_borrow l.1 a rem hp $$ hi hs
  ihave %hh' := heapUR_lookup_block r2a_heap h _ _ bs $$ hh hb
  subst bs
  rw [h_block_lookup2] at hold
  ihave ⟨%o,%he,-⟩ := bigSepM2_lookup_right (fun _ z v => r2a_val_rel v z)
    bi _ l.2 old hold $$ hvs
  have hl' : (PartialMap.map some (FiniteMap.kmap (a + ·) bi : GMap Int Int)) !!
      (a + l.2) = some (some o) := by
    rw [get?_map,lookup_kmap_at (a + ·),he]
    rfl
  ihave ⟨ha,hk⟩ := bigSepM_insert_acc hl' $$ hm'
  imod heapUR_update_in_block r2a_heap v h l _ hl $$ hh hb with ⟨hh,hb⟩
  imod memUR_update r2a_mem (some av) mem _ _ $$ hm ha with ⟨hm,ha⟩
  ihave hm' := hk $$ %(some av) ha
  imodintro
  iframe hh hm
  iapply r2a_in_inj_return0 l.1 (<[l.2 := av]>bi) _ a rem $$ hi hs hb [hm'] [hv]
  · unfold r2a_mem_map
    rw [kmap_insert,LawfulPartialMap.map_insert]
    iexact hm'
  iapply bigSepM2_insert_elim (Φ := fun _ z v => r2a_val_rel v z) (i := l.2) $$ hv hvs

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_in_inj_share]
theorem r2a_in_inj_share (p : Prov) (a : Int) (rem : List Prov) (bi : GMap Int Int)
    (bs : GMap Int RecVal) (hp : p ∉ rem) :
    ⊢ r2a_in_inj rem -∗ p ↦∗h bs -∗ r2a_mem_map (PartialMap.map some (FiniteMap.kmap (a + ·) bi)) -∗
      ([∗map] _o ↦ av;v ∈ bi;bs, r2a_val_rel v av) ==∗ r2a_in_inj rem ∗ r2a_shared p a := by
  unfold r2a_in_inj
  iintro ⟨%inj,ha,hi⟩ hb hm hv
  cases he : inj !! p with
  | some a' =>
    ihave ⟨%bi',%bs',-,hb',-⟩ := r2a_in_inj_inv_borrow p a' rem inj hp he $$ hi
    ihave %h := heapUR_block_excl r2a_heap p bs bs' $$ hb hb'
    exact h.elim
  | none =>
    imod r2a_shared_alloc p a inj he $$ ha with ⟨ha,hs⟩
    imodintro
    iframe hs
    iexists <[p := a]>inj
    iframe ha
    unfold r2a_in_inj_inv
    iapply (bigSepM_insert he).mpr
    iframe hi
    iright
    iexists bi,bs
    iframe

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_in_inj_free]
theorem r2a_in_inj_free (h : HeapState) (l : Loc) (a : Int) (rem : List Prov) (n : Int)
    (hp : l.1 ∉ rem) (ho : l.2 = 0) (hr : heap_range h l n) :
    ⊢ r2a_heapUR_inv h -∗ r2a_shared l.1 a -∗ r2a_in_inj rem ==∗
      r2a_in_inj rem ∗ r2a_heapUR_inv (heap_free h l) ∗ r2a_mem_uninit a n := by
  iintro hh #hs hi
  ihave ⟨%bi,%bs,hi,hb,hm,hvs⟩ := r2a_in_inj_borrow l.1 a rem hp $$ hi hs
  ihave %he := heapUR_lookup_block r2a_heap h _ _ bs $$ hh hb
  subst bs
  imod heapUR_free r2a_heap l h _ $$ hh hb with ⟨hh,hb⟩
  ihave %hd := bigSepM2_dom (fun _ z v => r2a_val_rel v z) bi _ $$ hvs
  imodintro
  iframe hh
  isplitr [hm]
  · iapply r2a_in_inj_return0 l.1 ∅ ∅ a rem $$ hi hs hb [] []
    · unfold r2a_mem_map
      rw [kmap_empty,LawfulPartialMap.map_empty]
      iapply bigSepM_empty.mpr
      itrivial
    iapply (bigSepM2_empty _).mpr
    itrivial
  unfold r2a_mem_uninit
  rw [← show (seqZ 0 n).map (a + ·) = seqZ a n from fmap_add_seqZ0 a n,bigSepL_map]
  let Φ := fun (k : Int) (_ : RecVal) => iprop(∃ v, (a + k) ↦m (some v))
  iapply (big_sepM_zero_block n Φ).mp
  ihave hm' : ([∗map] k ↦ v ∈ bi, (a + k) ↦m (some v)) $$ [hm]
  · unfold r2a_mem_map
    iapply (big_sepM_kmap_intro (N := GMap Int) (a + ·) bi (fun k v => iprop(k ↦m (some v)))).mp
    rw [← IrisAdapter.bigSepM_fmap some (fun k v => iprop(k ↦m v))]
    iexact hm
  iapply big_sepM_impl_strong' (fun k v => iprop((a + k) ↦m (some v))) Φ bi (zero_block n) $$ hm'
  imodintro
  iintro %k %y hv %hy
  have hk : k ∈ (FiniteMap.dom_set (zero_block n) : GSet Int) := mem_dom_set.mpr
    (Option.isSome_iff_exists.mpr ⟨y,hy⟩)
  rw [← heap_range_dom_h_block1 h l n ho hr] at hk
  have hk' : PartialMap.dom bi k := by rw [hd]; exact mem_dom_set.mp hk
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hk'
  unfold Φ
  iexists z
  simp only [hz,Option.elim_some]
  iexact hv

end Injections

/-! ## Guard page, stack, arguments and partitions (695–751) -/

section Stack
local bi (UPred rec_to_asmUR)

@[rocq_alias dimsum.examples.rec_to_asm2.GUARD_PAGE_SIZE]
def GUARD_PAGE_SIZE : Int := 4096

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_guard_page]
def r2a_guard_page (gp : Int) : UPred rec_to_asmUR :=
  r2a_mem_map (FiniteMap.map_seqZ gp (List.replicate (locked Int.toNat GUARD_PAGE_SIZE) none))

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_stack]
def r2a_mem_stack (sp : Int) (ssz : Nat) : UPred rec_to_asmUR :=
  iprop(r2a_guard_page (sp - ssz - GUARD_PAGE_SIZE) ∗ r2a_mem_uninit (sp - ssz) ssz)

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_inv]
def r2a_mem_inv (sp : Int) (ssz : Nat) (mem : GMap Int (Option Int)) : UPred rec_to_asmUR :=
  iprop(r2a_mem_stack sp ssz ∗ r2a_memUR_inv mem)

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_heap_inv]
def r2a_heap_inv (h : HeapState) : UPred rec_to_asmUR :=
  iprop(r2a_heapUR_inv h ∗ r2a_in_inj [])

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_args]
def r2a_args (o : Nat) (vs : List RecVal) (rs : GMap Ident Int) : UPred rec_to_asmUR :=
  iprop([∗list] i ↦ v ∈ vs, ∃ r, ⌜args_registers[o + i]? = some r⌝ ∗ r2a_val_rel v (rs !!! r))

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_args_pure]
def r2a_args_pure (o : Nat) (vs : List Int) (rs : GMap Ident Int) : Prop :=
  ∀ i v, vs[i]? = some v → ∃ r, args_registers[o + i]? = some r ∧ rs !!! r = v

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_uninit_split]
theorem r2a_mem_uninit_split (n a l : Int) (hn : 0 ≤ n ∧ n ≤ l) :
    r2a_mem_uninit a l ⊣⊢ r2a_mem_uninit a n ∗ r2a_mem_uninit (a + n) (l - n) := by
  unfold r2a_mem_uninit
  conv => lhs; rw [show l = n + (l - n) by omega,seqZ_app a n (l - n) hn.1 (by omega)]
  exact bigSepL_append

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_uninit_alt1]
theorem r2a_mem_uninit_alt1 (a l : Int) (hl : 0 ≤ l) :
    ⊢ r2a_mem_uninit a l -∗ ∃ vs : List Int, ⌜vs.length = l.toNat⌝ ∗
      r2a_mem_map (FiniteMap.map_seqZ a (vs.map some)) := by
  conv => enter [1,1]; rw [← Int.toNat_of_nonneg hl]
  generalize l.toNat = n
  iintro hm
  iinduction n generalizing %a hm with
  | zero =>
    iexists []
    unfold r2a_mem_map
    rw [List.map_nil,map_seqZ_nil,bigSepM_empty.to_eq]
    isplit
    · ipureintro; rfl
    itrivial
  | succ n ih =>
    unfold r2a_mem_uninit
    rw [seqZ_cons a _ (by omega),show ((n+1 : Nat) : Int) - 1 = n by omega,bigSepL_cons.to_eq]
    icases hm with ⟨⟨%v,hv⟩,hs⟩
    ihave ⟨%vs,%he,hm⟩ := ih $$ %(a+1) hs
    iexists v::vs
    unfold r2a_mem_map
    rw [List.map_cons,map_seqZ_cons,
      (bigSepM_insert ((lookup_map_seqZ_None _ _ _).mpr (.inl (by omega)))).to_eq]
    iframe
    ipureintro
    simp [he]

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_uninit_alt2]
theorem r2a_mem_uninit_alt2 (a : Int) (vs : List Int) :
    ⊢ r2a_mem_map (FiniteMap.map_seqZ a (vs.map some)) -∗ r2a_mem_uninit a vs.length := by
  iintro hm
  iinduction vs generalizing %a hm with
  | nil =>
    unfold r2a_mem_uninit
    rw [List.length_nil,seqZ_nil _ _ (by omega),bigSepL_nil.to_eq]
    itrivial
  | cons v vs ih =>
    unfold r2a_mem_map
    rw [List.map_cons,map_seqZ_cons,
      (bigSepM_insert ((lookup_map_seqZ_None _ _ _).mpr (.inl (by omega)))).to_eq]
    icases hm with ⟨hv,hm⟩
    ihave hs := ih $$ %(a+1) hm
    unfold r2a_mem_uninit
    rw [List.length_cons,seqZ_cons a _ (by omega),
      show ((vs.length+1 : Nat) : Int) - 1 = vs.length by omega,bigSepL_cons.to_eq]
    iframe hs
    iexists v
    iexact hv

end Stack

section StackTrader
variable {PROP : Type _} [BI PROP] (W₁ W₂ : BiWeakEmbed (UPred rec_to_asmUR) PROP)
  [BIUpdate PROP] [BIAffine PROP] [BiWeakEmbedBUpd W₁] [BiWeakEmbedBUpd W₂]
local bi PROP

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_uninit_trade]
theorem r2a_mem_uninit_trade (a len : Int) (mem : GMap Int (Option Int)) :
    ⊢ memUR_trader W₁ W₂ r2a_mem r2a_mem -∗ ⌈memUR_inv r2a_mem mem @ᵂ W₂⌉ -∗
      ⌈r2a_mem_uninit a len @ᵂ W₂⌉ ==∗⌈W₁⌉
      memUR_trader W₁ W₂ r2a_mem r2a_mem ∗ ⌈memUR_inv r2a_mem mem @ᵂ W₂⌉ ∗
      ⌈r2a_mem_uninit a len @ᵂ W₁⌉ := by
  unfold r2a_mem_uninit
  rw [(weak_embed_big_sepL W₂ _ _).to_eq,(weak_embed_big_sepL W₁ _ _).to_eq]
  iintro ht hi hl
  imod big_sepL_impl_weak_bupd_frame W₁
    (fun _ k => iprop(⌈∃ v, k ↦m (some v) @ᵂ W₂⌉))
    (fun _ k => iprop(⌈∃ v, k ↦m (some v) @ᵂ W₁⌉)) (seqZ a len)
    iprop(memUR_trader W₁ W₂ r2a_mem r2a_mem ∗ ⌈memUR_inv r2a_mem mem @ᵂ W₂⌉) $$
    hl [] [$ht $hi] with ⟨$,ht,hi⟩
  · iintro !> %k %i %_ ⟨ht,hi⟩ ⟨%v,hv⟩
    imod memUR_trade_ptsto W₁ W₂ r2a_mem r2a_mem mem i (some v) $$ ht hi hv with ⟨$,$,$⟩
    itrivial
  iframe
  itrivial

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_stack_trade]
theorem r2a_mem_stack_trade (sp : Int) (ssz : Nat) (mem : GMap Int (Option Int)) :
    ⊢ memUR_trader W₁ W₂ r2a_mem r2a_mem -∗ ⌈memUR_inv r2a_mem mem @ᵂ W₂⌉ -∗
      ⌈r2a_mem_stack sp ssz @ᵂ W₂⌉ ==∗⌈W₁⌉
      memUR_trader W₁ W₂ r2a_mem r2a_mem ∗ ⌈memUR_inv r2a_mem mem @ᵂ W₂⌉ ∗
      ⌈r2a_mem_stack sp ssz @ᵂ W₁⌉ := by
  unfold r2a_mem_stack r2a_guard_page
  iintro ht hi ⟨hg,hs⟩
  imod memUR_trade_ptsto_big W₁ W₂ r2a_mem r2a_mem mem _ $$ ht hi hg with ⟨ht,hi,$⟩
  imod r2a_mem_uninit_trade W₁ W₂ _ _ mem $$ ht hi hs with h
  imodintro
  iexact h

end StackTrader

local bi (UPred rec_to_asmUR)

/-! ## Memory access and stack management (788–946) -/

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_guard_page_lookup]
theorem r2a_guard_page_lookup (a sp : Int) (ssz : Nat) (mem : GMap Int (Option Int))
    (ha : sp - ssz - GUARD_PAGE_SIZE ≤ a ∧ a < sp - ssz) :
    ⊢ r2a_mem_inv sp ssz mem -∗ ⌜mem !! a = some none⌝ := by
  unfold r2a_mem_inv r2a_mem_stack r2a_guard_page
  iintro ⟨⟨hg,-⟩,hm⟩
  ihave %hs := memUR_lookup_big r2a_mem _ _ _ $$ hm hg
  ipureintro
  refine lookup_weaken _ _ _ _ ?_ hs
  rw [lookup_map_seqZ_Some,List.getElem?_replicate,← lock Int.toNat]
  exact ⟨ha.1,ite_eq_left (by omega)⟩

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_lookup]
theorem r2a_mem_lookup (a : Int) (v : Option Int) (mem : GMap Int (Option Int)) (sp : Int) (ssz : Nat) :
    ⊢ r2a_mem_inv sp ssz mem -∗ a ↦m v -∗ ⌜mem !! a = some v⌝ := by
  unfold r2a_mem_inv
  iintro ⟨-,hm⟩ ha
  iapply memUR_lookup r2a_mem mem _ _ _ $$ hm ha

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_lookup_big]
theorem r2a_mem_lookup_big (sp : Int) (ssz : Nat) (m mem : GMap Int (Option Int)) :
    ⊢ r2a_mem_inv sp ssz mem -∗ r2a_mem_map m -∗ ⌜PartialMap.submap m mem⌝ := by
  unfold r2a_mem_inv
  iintro ⟨-,hm⟩ ha
  iapply memUR_lookup_big r2a_mem mem _ _ $$ hm ha

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_range]
theorem r2a_mem_range (a v : Int) (mem : GMap Int (Option Int)) (sp : Int) (ssz : Nat) :
    ⊢ r2a_mem_inv sp ssz mem -∗ a ↦m (some v) -∗ ⌜¬ (sp - ssz ≤ a ∧ a < sp)⌝ := by
  iintro hi ha
  by_cases h : sp - ssz - GUARD_PAGE_SIZE ≤ a ∧ a < sp
  · ihave %he := r2a_mem_lookup a (some v) mem sp ssz $$ hi ha
    by_cases h' : sp - ssz ≤ a
    · unfold r2a_mem_inv r2a_mem_stack r2a_mem_uninit
      icases hi with ⟨⟨-,hs⟩,-⟩
      have hl := (lookup_seqZ (sp - ssz) ssz (a - (sp - ssz)).toNat a).mpr (by omega)
      ihave ⟨%v',ha'⟩ := bigSepL_lookup hl $$ hs
      ihave %hf := memUR_ptsto_excl r2a_mem a _ _ $$ ha ha'
      exact hf.elim
    ihave %he' := r2a_guard_page_lookup a sp ssz mem (by omega) $$ hi
    simp [he] at he'
  ipureintro
  unfold GUARD_PAGE_SIZE at h
  omega

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_exists]
theorem r2a_mem_exists (n sp : Int) (ssz : Nat) (mem : GMap Int (Option Int))
    (hn : 0 < n ∧ n ≤ GUARD_PAGE_SIZE) :
    ⊢ r2a_mem_inv sp ssz mem -∗ ⌜∃ v, mem !! (sp - n) = some v⌝ := by
  iintro hi
  by_cases h : n ≤ ssz
  · unfold r2a_mem_inv r2a_mem_stack r2a_mem_uninit
    icases hi with ⟨⟨-,hs⟩,hm⟩
    have hl := (lookup_seqZ (sp - ssz) ssz ((ssz : Int) - n).toNat (sp - n)).mpr (by omega)
    ihave ⟨%v,ha⟩ := bigSepL_lookup hl $$ hs
    ihave %he := memUR_lookup r2a_mem mem _ _ _ $$ hm ha
    ipureintro
    exact ⟨_,he⟩
  ihave %he := r2a_guard_page_lookup (sp-n) sp ssz mem (by omega) $$ hi
  ipureintro
  exact ⟨_,he⟩

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_alloc]
theorem r2a_mem_alloc (n sp : Int) (ssz : Nat) (mem : GMap Int (Option Int)) (v : Int)
    (he : mem !! (sp - n) = some (some v)) (hn : 0 ≤ n ∧ n ≤ GUARD_PAGE_SIZE) :
    ⊢ r2a_mem_inv sp ssz mem ==∗ ⌜n ≤ (ssz : Int)⌝ ∗
      r2a_mem_inv (sp - n) (ssz - n.toNat) mem ∗ r2a_mem_uninit (sp - n) n := by
  iintro hi
  imodintro
  by_cases h : n ≤ ssz
  · unfold r2a_mem_inv r2a_mem_stack
    icases hi with ⟨⟨hg,hs⟩,hm⟩
    ihave ⟨hs,ht⟩ := (r2a_mem_uninit_split (ssz - n) (sp - ssz) ssz (by omega)).mp $$ hs
    rw [show sp - ssz + (ssz - n) = sp - n by omega,show (ssz : Int) - (ssz - n) = n by omega,
      show sp - n - ((ssz - n.toNat : Nat) : Int) = sp - ssz by omega,
      show ((ssz - n.toNat : Nat) : Int) = ssz - n by omega]
    iframe
    ipureintro
    exact h
  ihave %he' := r2a_guard_page_lookup (sp-n) sp ssz mem (by omega) $$ hi
  simp [he] at he'

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_update]
theorem r2a_mem_update (v' a : Int) (v : Option Int) (mem : GMap Int (Option Int)) (sp : Int) (ssz : Nat) :
    ⊢ r2a_mem_inv sp ssz mem -∗ a ↦m v ==∗
      r2a_mem_inv sp ssz (<[a := some v']>mem) ∗ a ↦m (some v') := by
  unfold r2a_mem_inv
  iintro ⟨hs,hm⟩ ha
  ihave %_ := memUR_lookup r2a_mem mem _ _ _ $$ hm ha
  imod memUR_update r2a_mem (some v') mem a v $$ hm ha with ⟨hm,ha⟩
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_update_big]
theorem r2a_mem_update_big (sp : Int) (ssz : Nat) (mem mo mo' : GMap Int (Option Int))
    (hd : (FiniteMap.dom_set mo : GSet Int) = FiniteMap.dom_set mo') :
    ⊢ r2a_mem_inv sp ssz mem -∗ r2a_mem_map mo ==∗
      r2a_mem_map mo' ∗ r2a_mem_inv sp ssz (mo' ∪ₘ mem) := by
  unfold r2a_mem_inv
  iintro ⟨hs,hm⟩ ho
  imod memUR_free_big r2a_mem mo mem $$ hm ho with hm
  have he : PartialMap.difference mem mo = PartialMap.difference mem mo' :=
    map_difference_eq_dom_L mem mo mo' hd
  have hdisj : mo' ##ₘ PartialMap.difference mem mo := by
    rw [he]
    exact map_disjoint_difference_r' _ _
  imod memUR_alloc_big r2a_mem mo' _ hdisj $$ hm with ⟨hm,ho⟩
  imodintro
  have hu : mo' ∪ₘ mem = mo' ∪ₘ PartialMap.difference mem mo' := map_difference_union_r _ _
  rw [he,← hu]
  iframe

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_delete]
theorem r2a_mem_delete (n : Int) (mem : GMap Int (Option Int)) (sp : Int) (ssz : Nat) (hn : 0 ≤ n) :
    ⊢ r2a_mem_inv sp ssz mem -∗ r2a_mem_uninit sp n ==∗
      r2a_mem_inv (sp + n) (ssz + n.toNat) mem := by
  unfold r2a_mem_inv r2a_mem_stack
  iintro ⟨⟨hg,hs⟩,hm⟩ ht
  imodintro
  rw [show sp + n - ((ssz + n.toNat : Nat) : Int) = sp - ssz by omega,
    show ((ssz + n.toNat : Nat) : Int) = ssz + n by omega]
  iframe hm hg
  iapply (r2a_mem_uninit_split ssz _ _ (by omega)).mpr
  rw [show sp - ssz + ssz = sp by omega,show (ssz : Int) + n - ssz = n by omega]
  iframe

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_delete_big]
theorem r2a_mem_delete_big (adrs : List Int) (mem : GMap Int (Option Int)) (sp sp' : Int)
    (ssz : Nat) (hsp : sp ≤ sp') (hall : ∀ a ∈ adrs, sp ≤ a ∧ a < sp')
    (hlen : adrs.length = (sp' - sp).toNat) :
    ⊢ r2a_mem_inv sp ssz mem -∗ ([∗list] a ∈ adrs, ∃ v, a ↦m (some v)) ==∗
      r2a_mem_inv sp' (ssz + (sp' - sp).toNat) mem := by
  iintro hi ha
  ihave %hd : ⌜adrs.Nodup⌝ $$ [ha]
  · rw [List.nodup_iff_eq_of_getElem_eq]
    iintro %i %j %hi %hj %he
    by_cases e : j = i
    · ipureintro; exact e.symm
    have hi' := List.getElem?_eq_getElem hi
    have hj' := (List.getElem?_eq_getElem hj).trans (congrArg some he.symm)
    icases (bigSepL_delete hi').mp $$ ha with ⟨⟨%v,hp⟩,hs⟩
    icases (bigSepL_delete hj').mp $$ hs with ⟨hq,-⟩
    ihave ⟨%w,hq⟩ := pure_imp_elim e $$ hq
    ihave %hf := memUR_ptsto_excl r2a_mem _ _ _ $$ hp hq
    exact hf.elim
  ihave %hs : ⌜∀ a, a ∈ adrs → a ∈ seqZ sp (sp' - sp)⌝ $$ [hi ha]
  · iintro %a %ha'
    ihave ⟨%v,hv⟩ := bigSepL_mem ha' $$ ha
    ihave %hr := r2a_mem_range a v mem sp ssz $$ hi hv
    ipureintro
    exact (elem_of_seqZ _ _ _).mpr (by have := hall a ha'; omega)
  have hp := submseteq_length_Permutation _ _ (NoDup_submseteq _ _ hd hs)
    (by rw [length_seqZ,hlen])
  ihave ha := (bigSepL_perm hp).mp $$ ha
  imod r2a_mem_delete (sp' - sp) mem sp ssz (by omega) $$ hi [ha] with hi
  · unfold r2a_mem_uninit
    iexact ha
  rw [show sp + (sp' - sp) = sp' by omega]
  imodintro
  iexact hi

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_swap_stack]
theorem r2a_mem_swap_stack (sp₁ : Int) (ssz₁ : Nat) (sp₂ : Int) (ssz₂ : Nat)
    (mem : GMap Int (Option Int)) :
    ⊢ r2a_mem_inv sp₁ ssz₁ mem -∗ r2a_mem_stack sp₂ ssz₂ -∗
      r2a_mem_inv sp₂ ssz₂ mem ∗ r2a_mem_stack sp₁ ssz₁ := by
  unfold r2a_mem_inv
  iintro ⟨hs,hm⟩ ht
  iframe

/-! ## Heap operations and shared allocations (949–1089) -/

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_heap_alloc]
theorem r2a_heap_alloc (h : HeapState) (l : Loc) (n : Int) (hf : heap_is_fresh h l) :
    ⊢ r2a_heap_inv h ==∗ r2a_heap_inv (heap_alloc h l n) ∗ l.1 ↦∗h zero_block n := by
  unfold r2a_heap_inv
  iintro ⟨hh,hi⟩
  imod heapUR_alloc r2a_heap h l n hf $$ hh with ⟨hh,hb⟩
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_heap_update]
theorem r2a_heap_update (h : HeapState) (l : Loc) (v v' : RecVal) :
    ⊢ r2a_heap_inv h -∗ l ↦h v ==∗ r2a_heap_inv (heap_update h l v') ∗ l ↦h v' := by
  unfold r2a_heap_inv
  iintro ⟨hh,hi⟩ hl
  imod heapUR_update r2a_heap v' h l v $$ hh hl with ⟨hh,hl⟩
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_heap_free]
theorem r2a_heap_free (h : HeapState) (l : Loc) (b : GMap Int RecVal) (_hp : is_ProvBlock l.1) :
    ⊢ r2a_heap_inv h -∗ l.1 ↦∗h b ==∗ r2a_heap_inv (heap_free h l) := by
  unfold r2a_heap_inv
  iintro ⟨hh,hi⟩ hb
  imod heapUR_free r2a_heap l h b $$ hh hb with ⟨hh,-⟩
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_heap_lookup_shared]
theorem r2a_heap_lookup_shared (h : HeapState) (l : Loc) (v : RecVal) (z : Int)
    (mem : GMap Int (Option Int)) (ss : Int) (ssz : Nat) (he : h.h_heap !! l = some v) :
    ⊢ r2a_heap_inv h -∗ r2a_mem_inv ss ssz mem -∗ r2a_shared l.1 z -∗
      ∃ av, ⌜mem !! (z + l.2) = some (some av)⌝ ∗ r2a_val_rel v av := by
  unfold r2a_heap_inv r2a_mem_inv
  iintro ⟨hh,hi⟩ ⟨-,hm⟩ hs
  iapply r2a_in_inj_lookup h mem l z v [] he (by simp) $$ hh hm hi hs

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_heap_alloc_shared]
theorem r2a_heap_alloc_shared (h : HeapState) (l : Loc) (a n : Int) (hf : heap_is_fresh h l) :
    ⊢ r2a_heap_inv h -∗ ([∗list] i ∈ seqZ a n, i ↦m (some 0)) ==∗
      r2a_shared l.1 a ∗ r2a_heap_inv (heap_alloc h l n) := by
  iintro hi ha
  imod r2a_heap_alloc h l n hf $$ hi with ⟨hi,hb⟩
  unfold r2a_heap_inv
  icases hi with ⟨hh,hi⟩
  imod r2a_in_inj_share l.1 a [] (PartialMap.map (fun _ => 0) (zero_block n))
    _ (by simp) $$ hi hb [ha] [] with ⟨hi,hs⟩
  · unfold r2a_mem_map
    rw [IrisAdapter.bigSepM_fmap,(big_sepM_kmap_intro (a + ·) _ _).to_eq,
      IrisAdapter.bigSepM_fmap,(big_sepM_zero_block n _).to_eq]
    rw [← show (seqZ 0 n).map (a + ·) = seqZ a n from fmap_add_seqZ0 a n,bigSepL_map]
    iexact ha
  · iapply (bigSepM2_map_left _ _ _ _).mpr
    iapply bigSepM_bigSepM2_diag _ _
    iapply bigSepM_intro (P := iprop(emp))
    intro k v he
    obtain ⟨rfl,_⟩ := (zero_block_lookup_Some _ _ _).mp he
    exact pure_intro (show (0 : Int) = 0 from rfl)
    itrivial
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_share]
theorem r2a_share (a : Int) (h : HeapState) (m : GMap Int (Option Int)) (p : Prov)
    (b : GMap Int RecVal) :
    ⊢ r2a_heap_inv h -∗ r2a_mem_map m -∗ p ↦∗h b -∗
      □ (∀ z v, ⌜b !! z = some v⌝ -∗
        ∃ av, ⌜m !! (a + z) = some (some av)⌝ ∗ r2a_val_rel v av) ==∗
      r2a_shared p a ∗ r2a_heap_inv h := by
  unfold r2a_heap_inv
  iintro ⟨hh,hi⟩ hm hb #hmap
  ihave %hd : ⌜∀ z v, b !! z = some v → ∃ av, m !! (a + z) = some (some av)⌝ $$ []
  · iintro %z %v %hz
    ihave ⟨%av,%he,-⟩ := hmap $$ %z %v %hz
    ipureintro
    exact ⟨_,he⟩
  let bi := map_imap (fun i _ => m !!! (a+i)) b
  have he (i : Int) (v : RecVal) (hi : b !! i = some v) :
      bi !! i = m !!! (a+i) := by
    unfold bi
    rw [map_lookup_imap,hi]
    rfl
  imod r2a_in_inj_share p a [] bi b (by simp) $$ hi hb [hm] [] with ⟨hi,hs⟩
  · have sub : PartialMap.submap
        (PartialMap.map some (FiniteMap.kmap (a + ·) bi : GMap Int Int)) m := by
      intro j y hj
      rw [get?_map,Option.map_eq_some_iff] at hj
      obtain ⟨x,hx,rfl⟩ := hj
      rw [lookup_kmap_Some (a + ·)] at hx
      obtain ⟨i,rfl,hx⟩ := hx
      unfold bi at hx
      rw [map_lookup_imap,Option.bind_eq_some_iff] at hx
      obtain ⟨v,hv,hx⟩ := hx
      obtain ⟨av,hav⟩ := hd i v hv
      rw [lookup_total_correct m _ _ hav] at hx
      cases hx
      exact hav
    iapply bigSepM_subseteq sub $$ hm
  · have dom : ∀ i, (bi !! i).isSome ↔ (b !! i).isSome := by
      intro i
      cases hb : b !! i with
      | none =>
        unfold bi
        rw [map_lookup_imap,hb]
        exact Iff.rfl
      | some v =>
        obtain ⟨x,hx⟩ := hd i v hb
        rw [he i v hb,lookup_total_correct m _ _ hx]
        exact Iff.rfl
    iapply bigSepM2_intro (fun _ av v => r2a_val_rel v av) bi b dom
    iintro !> %i %av %v %hi %hv
    ihave ⟨%x,%hx,hv⟩ := hmap $$ %i %v %hv
    rw [he i v hv,lookup_total_correct m _ _ hx] at hi
    cases hi
    iexact hv
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_heap_free_shared]
theorem r2a_heap_free_shared (h : HeapState) (l : Loc) (a n : Int)
    (_hp : is_ProvBlock l.1) (hl : l.2 = 0) (hr : heap_range h l n) :
    ⊢ r2a_heap_inv h -∗ r2a_shared l.1 a ==∗
      r2a_mem_uninit a n ∗ r2a_heap_inv (heap_free h l) := by
  unfold r2a_heap_inv
  iintro ⟨hh,hi⟩ hs
  imod r2a_in_inj_free h l a [] n (by simp) hl hr $$ hh hs hi with ⟨hi,hh,hm⟩
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_heap_free_list_shared]
theorem r2a_heap_free_list_shared (h : HeapState) (ls : List (Loc × Int)) (h' : HeapState)
    (adrs : List Int) (hf : heap_free_list ls h h') (hl : ∀ l ∈ ls.map Prod.fst, l.2 = 0) :
    ⊢ r2a_heap_inv h -∗ ([∗list] _k ↦ l;a ∈ ls.map Prod.fst;adrs, r2a_shared l.1 a) ==∗
      ([∗list] a ∈ (List.zipWith seqZ adrs (ls.map Prod.snd)).flatten, ∃ v, a ↦m (some v)) ∗
      r2a_heap_inv h' := by
  induction ls generalizing h adrs with
  | nil =>
    change h' = h at hf
    subst h'
    simp only [List.map_nil]
    iintro hh hs
    ihave %he := bigSepL2_nil_inv_left $$ hs
    subst adrs
    simp only [List.zipWith_nil_left,List.flatten_nil]
    imodintro
    iframe
    iapply bigSepL_nil.mpr
    itrivial
  | cons x ls ih =>
    obtain ⟨l,n⟩ := x
    obtain ⟨hp,hr,hf⟩ := hf
    simp only [List.map_cons] at hl ⊢
    cases adrs with
    | nil =>
      iintro - hs
      ihave %he := bigSepL2_nil_inv_right $$ hs
      cases he
    | cons a adrs =>
      rw [bigSepL2_cons.to_eq,List.zipWith_cons_cons,List.flatten_cons,bigSepL_append.to_eq]
      iintro hh ⟨hs,ht⟩
      imod r2a_heap_free_shared h l a n hp (hl l List.mem_cons_self) hr $$ hh hs with ⟨hm,hh⟩
      imod ih _ adrs hf (fun x hx => hl x (List.mem_cons_of_mem _ hx)) $$ hh ht with ⟨hn,hh⟩
      unfold r2a_mem_uninit
      imodintro
      iframe

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_heap_update_shared]
theorem r2a_heap_update_shared (h : HeapState) (l : Loc) (v : RecVal) (z : Int)
    (mem : GMap Int (Option Int)) (ss av : Int) (ssz : Nat) (hl : heap_alive h l) :
    ⊢ r2a_heap_inv h -∗ r2a_mem_inv ss ssz mem -∗ r2a_shared l.1 z -∗
      r2a_val_rel v av ==∗ r2a_heap_inv (heap_update h l v) ∗
      r2a_mem_inv ss ssz (<[z + l.2 := some av]>mem) := by
  unfold r2a_heap_inv r2a_mem_inv
  iintro ⟨hh,hi⟩ ⟨ht,hm⟩ hs hv
  imod r2a_in_inj_update h mem l z v av [] (by simp) hl $$ hh hm hi hs hv with ⟨hh,hm,hi⟩
  imodintro
  iframe

/-! ## Initial resources (1091–1142) -/

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_res_init']
theorem r2a_res_init' (f2i : GMap Ident Int) :
    satisfiable iprop(r2a_memUR_inv ∅ ∗ r2a_heapUR_inv ∅ ∗ r2a_shared_auth ∅ ∗ r2a_f2i_full f2i) := by
  let sh := HeapView.Auth (.own 1) (PartialMap.map toAgree (∅ : GMap Prov Int))
  refine satisfiable_init (sh,some (toAgree f2i),heapUR_init,memUR_init) _ ?_ ?_
  · exact ⟨HeapView.auth_one_valid,Agree.toAgree_valid,heapUR_init_valid,memUR_init_valid⟩
  rw [Prod.mk_split sh,(UPred.ownM_op _ _).to_eq,
    Prod.mk_split (some (toAgree f2i)),Prod.mk_op_snd,(UPred.ownM_op _ _).to_eq,
    Prod.mk_split heapUR_init,Prod.mk_op_snd,Prod.mk_op_snd,(UPred.ownM_op _ _).to_eq]
  change (r2a_shared_auth_raw ∅ ∗ r2a_f2i_full f2i ∗ bi_own r2a_heap heapUR_init ∗
    bi_own r2a_mem memUR_init) ⊢ _
  iintro ⟨ha,hf,hh,hm⟩
  imodintro
  ihave hh := heapUR_init_own r2a_heap $$ hh
  ihave hm := memUR_init_own r2a_mem $$ hm
  unfold r2a_shared_auth
  rw [bigSepM_empty.to_eq]
  iframe

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_res_init]
theorem r2a_res_init (mem : GMap Int (Option Int)) (h : HeapState) (f2i : GMap Ident Int) :
    satisfiable iprop(r2a_memUR_inv mem ∗ ([∗map] a ↦ v ∈ mem, a ↦m v) ∗
      r2a_heap_inv h ∗ ([∗map] p ↦ b ∈ h_blocks h, p ↦∗h b) ∗ r2a_f2i_full f2i) := by
  refine satisfiable_bmono _ _ (r2a_res_init' f2i) ?_
  iintro ⟨hm,hh,ha,hf⟩
  ihave hi := r2a_in_inj_init $$ ha
  imod memUR_alloc_big r2a_mem mem ∅ (disjoint_empty_right _) $$ hm with ⟨hm,hm'⟩
  rw [map_union_empty]
  imod heapUR_alloc_blocks r2a_heap (h_blocks h) ∅ LawfulSet.disjoint_empty_right $$ hh
    with ⟨hh,hb⟩
  rw [Std.LawfulRightIdentity.right_id (op := heap_merge),heap_from_blocks_h_blocks]
  unfold r2a_heap_inv
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_stack_mem]
def r2a_mem_stack_mem (sp : Int) (ssz : Nat) : GMap Int (Option Int) :=
  FiniteMap.map_seqZ (sp - ssz - GUARD_PAGE_SIZE)
    (List.replicate (locked Int.toNat GUARD_PAGE_SIZE) none) ∪ₘ
  FiniteMap.map_seqZ (sp - ssz) ((List.replicate ssz 0).map some)

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_mem_stack_init]
theorem r2a_mem_stack_init (ssz : Nat) (sp : Int) :
    ⊢ r2a_mem_map (r2a_mem_stack_mem sp ssz) -∗ r2a_mem_stack sp ssz := by
  have hd : (FiniteMap.map_seqZ (sp - ssz - GUARD_PAGE_SIZE)
        (List.replicate (locked Int.toNat GUARD_PAGE_SIZE) none) : GMap Int (Option Int)) ##ₘ
      FiniteMap.map_seqZ (sp - ssz) ((List.replicate ssz 0).map some) := by
    intro k h
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp h.2
    rw [lookup_map_seqZ_Some,List.getElem?_replicate,← lock Int.toNat] at hx
    rw [lookup_map_seqZ_Some] at hy
    split at hx
    · unfold GUARD_PAGE_SIZE at *
      omega
    cases hx.2
  unfold r2a_mem_stack_mem r2a_mem_stack r2a_guard_page
  rw [(r2a_mem_map_union _ _ hd).to_eq]
  iintro ⟨hg,hs⟩
  iframe hg
  have he := r2a_mem_uninit_alt2 (sp - ssz) (List.replicate ssz 0)
  rw [List.length_replicate] at he
  iapply he $$ hs

/-! ## Passing arguments (1144–1208) -/

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_args_nil]
theorem r2a_args_nil (o : Nat) (rs : GMap Ident Int) : r2a_args o [] rs ⊣⊢ True := by
  unfold r2a_args
  rw [bigSepL_nil.to_eq]
  constructor <;> iintro - <;> itrivial

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_args_cons1]
theorem r2a_args_cons1 (o : Nat) (v : RecVal) (vs : List RecVal) (rs : GMap Ident Int) :
    r2a_args o (v::vs) rs ⊣⊢
      (∃ r, ⌜args_registers[o]? = some r⌝ ∗ r2a_val_rel v (rs !!! r)) ∗
      r2a_args (o+1) vs rs := by
  unfold r2a_args
  rw [bigSepL_cons.to_eq]
  simp only [Nat.succ_add,Nat.add_succ]
  apply sep_congr_left
  rw [Nat.add_zero]
  constructor <;> iIntros! <;> iSplit!

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_args_cons]
theorem r2a_args_cons (o : Nat) (v : RecVal) (vs : List RecVal) (rs : GMap Ident Int)
    (r : Ident) (hr : args_registers[o]? = some r) :
    r2a_args o (v::vs) rs ⊣⊢ r2a_val_rel v (rs !!! r) ∗ r2a_args (o+1) vs rs := by
  rw [(r2a_args_cons1 o v vs rs).to_eq]
  constructor <;> iIntros! <;> iSplit!

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_args_pure_mono]
theorem r2a_args_pure_mono (o : Nat) (avs : List Int) (rs rs' : GMap Ident Int)
    (hrs : map_preserved args_registers rs rs') (ha : r2a_args_pure o avs rs) :
    r2a_args_pure o avs rs' := by
  intro i v hi
  obtain ⟨r,hr,hv⟩ := ha i v hi
  exact ⟨r,hr,(map_preserved_elem_of_eq r _ _ _ (List.mem_iff_getElem?.mpr ⟨_,hr⟩) hrs).symm.trans hv⟩

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_args_mono]
theorem r2a_args_mono (o : Nat) (vs : List RecVal) (rs rs' : GMap Ident Int)
    (hpre : map_preserved (args_registers.drop o) rs rs') :
    ⊢ r2a_args o vs rs -∗ r2a_args o vs rs' := by
  unfold r2a_args
  iintro ha
  iapply bigSepL_impl $$ ha
  iintro !> %i %v %_ ⟨%r,%hr,hv⟩
  iexists r
  have he := map_preserved_elem_of_eq r (args_registers.drop o) rs rs'
    (List.mem_iff_getElem?.mpr ⟨i,by rw [List.getElem?_drop]; exact hr⟩) hpre
  rw [he]
  iframe
  ipureintro
  exact hr

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_args_intro]
theorem r2a_args_intro (o : Nat) (vs : List RecVal) (avs : List Int) (rs : GMap Ident Int)
    (hp : r2a_args_pure o avs rs) :
    ⊢ ([∗list] _i ↦ v;av ∈ vs;avs, r2a_val_rel v av) -∗ r2a_args o vs rs := by
  iintro hs
  iinduction vs generalizing %avs %o %hp hs with
  | nil =>
    rw [(r2a_args_nil _ _).to_eq]
    itrivial
  | cons v vs ih =>
    icases bigSepL2_cons_inv_left.mp $$ hs with ⟨%av,%avs',%he,hv,hs⟩
    subst avs
    obtain ⟨r,hr,hv'⟩ := hp 0 av rfl
    have hp' : r2a_args_pure (o+1) avs' rs := by
      intro i x hx
      simpa only [Nat.succ_add,Nat.add_succ] using hp (i+1) x hx
    rw [(r2a_args_cons o v vs rs r hr).to_eq,hv']
    iframe hv
    iapply ih $$ %avs' %(o+1) %hp' hs

@[rocq_alias dimsum.examples.rec_to_asm2.r2a_args_elim]
theorem r2a_args_elim (o : Nat) (vs : List RecVal) (rs : GMap Ident Int) :
    ⊢ r2a_args o vs rs -∗ ∃ avs, ⌜r2a_args_pure o avs rs⌝ ∗
      [∗list] _i ↦ v;av ∈ vs;avs, r2a_val_rel v av := by
  iintro hs
  iinduction vs generalizing %o hs with
  | nil =>
    iexists []
    isplit
    · ipureintro
      simp [r2a_args_pure]
    iapply bigSepL2_nil.mpr
    itrivial
  | cons v vs ih =>
    rw [(r2a_args_cons1 _ _ _ _).to_eq]
    icases hs with ⟨⟨%r,%hr,#hv⟩,hs⟩
    ihave ⟨%avs,%hp,hs⟩ := ih $$ %(o+1) hs
    iexists (rs !!! r)::avs
    rw [bigSepL2_cons.to_eq]
    iframe hv hs
    ipureintro
    intro i x hi
    cases i with
    | zero => exact ⟨r,hr,Option.some.inj hi⟩
    | succ i => simpa only [Nat.succ_add,Nat.add_succ] using hp i x hi

/-! ## Wrapper state and preposts (1210–1319) -/

@[rocq_alias dimsum.examples.rec_to_asm2.rec_to_asm_stack_item]
structure RecToAsmStackItem where
  R2AI ::
  r2as_extern : Bool
  r2as_ret : Int
  r2as_regs : GMap Ident Int

attribute [rocq_alias dimsum.examples.rec_to_asm2.R2AI] RecToAsmStackItem.R2AI
attribute [rocq_alias dimsum.examples.rec_to_asm2.r2as_extern] RecToAsmStackItem.r2as_extern
attribute [rocq_alias dimsum.examples.rec_to_asm2.r2as_ret] RecToAsmStackItem.r2as_ret
attribute [rocq_alias dimsum.examples.rec_to_asm2.r2as_regs] RecToAsmStackItem.r2as_regs
export RecToAsmStackItem (R2AI r2as_extern r2as_ret r2as_regs)

@[rocq_alias dimsum.examples.rec_to_asm2.rec_to_asm_state]
structure RecToAsmState where
  R2A ::
  r2a_calls : List RecToAsmStackItem
  r2a_last_regs : GMap Ident Int

attribute [rocq_alias dimsum.examples.rec_to_asm2.R2A] RecToAsmState.R2A
attribute [rocq_alias dimsum.examples.rec_to_asm2.r2a_calls] RecToAsmState.r2a_calls
attribute [rocq_alias dimsum.examples.rec_to_asm2.r2a_last_regs] RecToAsmState.r2a_last_regs
export RecToAsmState (R2A r2a_calls r2a_last_regs)

@[rocq_alias dimsum.examples.rec_to_asm2.rec_to_asm_state_inhabited]
instance rec_to_asm_state_inhabited : Inhabited RecToAsmState := ⟨R2A [] ∅⟩

@[rocq_alias dimsum.examples.rec_to_asm2.rec_to_asm_pre]
def rec_to_asm_pre (ins : GSet Int) (e : AsmEvent) (s : RecToAsmState) :
    Prepost.{0,0,0} (RecEvent × RecToAsmState) rec_to_asmUR :=
  match e with
  | EAJump rs mem =>
    pp_quant fun b : Bool =>
    pp_quant fun h : HeapState =>
    pp_quant fun ssz : Nat =>
    pp_quant fun vs : List RecVal =>
    pp_quant fun avs : List Int =>
    pp_star iprop(r2a_mem_inv (rs !!! Ident.ofString "SP") ssz mem ∗ r2a_heap_inv h ∗
      [∗list] _i ↦ v;av ∈ vs;avs, r2a_val_rel v av) <|
    if b then
      pp_quant fun f : Ident =>
      pp_prop (r2a_args_pure 0 avs rs) <|
      pp_prop ((rs !!! Ident.ofString "PC") ∈ ins) <|
      pp_star (r2a_f2i_incl (<[f := (rs !!! Ident.ofString "PC")]>∅) ∅) <|
      pp_prop ((rs !!! Ident.ofString "R30") ∉ ins) <|
      pp_end (ERCall f vs h (), R2A (R2AI false (rs !!! Ident.ofString "R30") rs :: s.r2a_calls) rs)
    else
      pp_quant fun v : RecVal =>
      pp_quant fun av : Int =>
      pp_prop (vs = [v] ∧ avs = [av]) <|
      pp_quant fun rsold : GMap Ident Int =>
      pp_quant fun cs' : List RecToAsmStackItem =>
      pp_prop (s.r2a_calls = R2AI true (rs !!! Ident.ofString "PC") rsold :: cs') <|
      pp_prop (r2a_regs_ret rs rsold av) <|
      pp_end (ERReturn v h (), R2A cs' rs)
  | _ => pp_prop False (pp_quant fun e => pp_end e)

@[rocq_alias dimsum.examples.rec_to_asm2.rec_to_asm_post]
def rec_to_asm_post (ins : GSet Int) (e : RecEvent) (s : RecToAsmState) :
    Prepost.{0,0,0} (AsmEvent × RecToAsmState) rec_to_asmUR :=
  pp_quant fun rs : GMap Ident Int =>
  pp_quant fun mem : GMap Int (Option Int) =>
  pp_quant fun ssz : Nat =>
  pp_quant fun avs : List Int =>
  pp_star iprop(r2a_mem_inv (rs !!! Ident.ofString "SP") ssz mem ∗ r2a_heap_inv (heap_of_event e) ∗
    [∗list] _i ↦ v;av ∈ vals_of_event e;avs, r2a_val_rel v av) <|
  match e with
  | ERCall f _ _ _ =>
    pp_prop (r2a_args_pure 0 avs rs) <|
    pp_prop ((rs !!! Ident.ofString "PC") ∉ ins) <|
    pp_star (r2a_f2i_incl (<[f := (rs !!! Ident.ofString "PC")]>∅) ∅) <|
    pp_prop ((rs !!! Ident.ofString "R30") ∈ ins) <|
    pp_prop (map_scramble touched_registers s.r2a_last_regs rs) <|
    pp_end (EAJump rs mem, R2A (R2AI true (rs !!! Ident.ofString "R30") rs :: s.r2a_calls) s.r2a_last_regs)
  | ERReturn _ _ _ =>
    pp_quant fun rsold : GMap Ident Int =>
    pp_quant fun cs' : List RecToAsmStackItem =>
    pp_prop (s.r2a_calls = R2AI false (rs !!! Ident.ofString "PC") rsold :: cs') <|
    pp_prop (r2a_regs_ret rs rsold (avs[0]?.getD default)) <|
    pp_prop (map_scramble touched_registers s.r2a_last_regs rs) <|
    pp_end (EAJump rs mem, R2A cs' s.r2a_last_regs)

universe s

@[rocq_alias dimsum.examples.rec_to_asm2.rec_to_asm_trans]
abbrev rec_to_asm_trans (ins : GSet Int) (_f2i : GMap Ident Int)
    (m : ModTrans.{s,0} rec_event) : ModTrans.{s,0} asm_event :=
  prepost_trans.{0,0,0,0,0,s,0} (rec_to_asm_pre ins) (rec_to_asm_post ins) m

@[rocq_alias dimsum.examples.rec_to_asm2.rec_to_asm]
abbrev rec_to_asm (ins : GSet Int) (f2i : GMap Ident Int) (mo : GMap Int (Option Int))
    (h₀ : GMap Prov (GMap Int RecVal)) (m : Module.{s,0} rec_event) : Module.{s,0} asm_event :=
  ⟨rec_to_asm_trans ins f2i m.m_trans,
    ((SMFilter,m.m_init),((PPOutside,R2A [] ∅),uPred_shrink iprop(
      r2a_mem_map mo ∗ ([∗map] p ↦ b ∈ h₀, p ↦∗h b) ∗ r2a_f2i_incl f2i ins)))⟩

@[rocq_alias dimsum.examples.rec_to_asm2.rec_to_asm_trefines]
theorem rec_to_asm_trefines (mo : GMap Int (Option Int)) (m m' : Module.{s,0} rec_event)
    (ins : GSet Int) (f2i : GMap Ident Int) (h₀ : GMap Prov (GMap Int RecVal))
    [VisNoAng m.m_trans] (ht : trefines m m') :
    trefines (rec_to_asm ins f2i mo h₀ m) (rec_to_asm ins f2i mo h₀ m') :=
  prepost_mod_trefines.{0,0,0,0,0,s,0} (rec_to_asm_pre ins) (rec_to_asm_post ins)
    m m' (R2A [] ∅)
    iprop(r2a_mem_map mo ∗ ([∗map] p ↦ b ∈ h₀, p ↦∗h b) ∗ r2a_f2i_incl f2i ins) ht

/-! ## Horizontal composition (1321–1500) -/

@[rocq_alias dimsum.examples.rec_to_asm2.rec_to_asm_combine_stacks]
inductive rec_to_asm_combine_stacks (ins₁ ins₂ : GSet Int) :
    SeqProductCase → List SeqProductCase →
    List RecToAsmStackItem → List RecToAsmStackItem → List RecToAsmStackItem → Prop where
  | RAC_nil : rec_to_asm_combine_stacks ins₁ ins₂ none [] [] [] []
  | RAC_cons {s s' : SeqProductCase} {ret : Int} {rs : GMap Ident Int}
      {ics cs cs₁ cs₂ cs' cs₁' cs₂'} :
      rec_to_asm_combine_stacks ins₁ ins₂ s ics cs cs₁ cs₂ →
      s ≠ s' →
      cs' = (match s, s' with
        | none, _ => R2AI false ret rs :: cs
        | _, none => R2AI true ret rs :: cs
        | _, _ => cs) →
      cs₁' = (match s, s' with
        | some SPLeft, _ => R2AI true ret rs :: cs₁
        | _, some SPLeft => R2AI false ret rs :: cs₁
        | _, _ => cs₁) →
      cs₂' = (match s, s' with
        | some SPRight, _ => R2AI true ret rs :: cs₂
        | _, some SPRight => R2AI false ret rs :: cs₂
        | _, _ => cs₂) →
      (match s with
        | none => ret ∉ ins₁ ∧ ret ∉ ins₂
        | some SPLeft => ret ∈ ins₁
        | some SPRight => ret ∈ ins₂) →
      rec_to_asm_combine_stacks ins₁ ins₂ s' (s :: ics) cs' cs₁' cs₂'

attribute [rocq_alias dimsum.examples.rec_to_asm2.RAC_nil] rec_to_asm_combine_stacks.RAC_nil
attribute [rocq_alias dimsum.examples.rec_to_asm2.RAC_cons] rec_to_asm_combine_stacks.RAC_cons
export rec_to_asm_combine_stacks (RAC_nil RAC_cons)

section Combine

-- rec_to_asm2.v:1346–1353. The two register predicates can determine
-- outstanding witnesses. Chain scrambles only once the endpoints are fixed.
private theorem scramble_chain {r : List Ident} {a b c : GMap Ident Int}
    (hab : map_scramble r a b) (hbc : map_scramble r b c) :
    map_scramble r a c := Trans.trans hab hbc

open Lean Meta Elab Tactic in
local elab "r2a_split_go" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  if t.isAppOf ``r2a_regs_ret || t.isAppOf ``r2a_args_pure then
    return ← evalTactic (← `(tactic| assumption))
  unless t.isAppOf ``map_scramble && !t.hasExprMVar do failure
  evalTactic (← `(tactic| solve | apply scramble_chain <;> assumption))

local macro "r2a_split!" : tactic => `(tactic| split_tac r2a_split_go)

private def combineInv (ins₁ ins₂ : GSet Int) (f2i₁ f2i₂ : GMap Ident Int)
    (ips : SeqProductCase) (s₁ s₂ s : RecToAsmState) (x₁ x₂ x : UPred rec_to_asmUR)
    (a : Option SeqProductSide) (ics : List SeqProductCase) : Prop :=
  rec_to_asm_combine_stacks ins₁ ins₂ ips ics s.r2a_calls s₁.r2a_calls s₂.r2a_calls ∧
  a = none ∧
  ((ips = none ∧ (x ⊣⊢ x₁ ∗ x₂ ∗ r2a_f2i_incl f2i₁ ins₁ ∗ r2a_f2i_incl f2i₂ ins₂)) ∨
   (ips = some SPLeft ∧ x₁ = iprop(x ∗ x₂ ∗ r2a_f2i_incl f2i₁ ins₁ ∗ r2a_f2i_incl f2i₂ ins₂) ∧
    map_scramble touched_registers s.r2a_last_regs s₁.r2a_last_regs) ∨
   (ips = some SPRight ∧ x₂ = iprop(x ∗ x₁ ∗ r2a_f2i_incl f2i₁ ins₁ ∗ r2a_f2i_incl f2i₂ ins₂) ∧
    map_scramble touched_registers s.r2a_last_regs s₂.r2a_last_regs))

variable {ins₁ ins₂ : GSet Int} {fns₁ fns₂ : GSet Ident} {f2i₁ f2i₂ : GMap Ident Int}

private theorem popEnv {ret : Int} {rs : GMap Ident Int} {ics cs cs₁ cs₂}
    (h : rec_to_asm_combine_stacks ins₁ ins₂ none ics (R2AI true ret rs :: cs) cs₁ cs₂) :
    (∃ ics' cs₁', ics = (some SPLeft) :: ics' ∧ cs₁ = R2AI true ret rs :: cs₁' ∧
      ret ∈ ins₁ ∧ rec_to_asm_combine_stacks ins₁ ins₂ (some SPLeft) ics' cs cs₁' cs₂) ∨
    (∃ ics' cs₂', ics = (some SPRight) :: ics' ∧ cs₂ = R2AI true ret rs :: cs₂' ∧
      ret ∈ ins₂ ∧ rec_to_asm_combine_stacks ins₁ ins₂ (some SPRight) ics' cs cs₁ cs₂') := by
  cases h with
  | RAC_cons h hn e e₁ e₂ hm =>
    rename_i side _ _ _ _ _ _
    rcases side with _ | ⟨_|_⟩
    · exact (hn rfl).elim
    · cases e; cases e₁; cases e₂
      exact .inl ⟨_,_,rfl,rfl,hm,h⟩
    · cases e; cases e₁; cases e₂
      exact .inr ⟨_,_,rfl,rfl,hm,h⟩

private theorem popLeft {ret : Int} {rs : GMap Ident Int} {ics cs cs₁ cs₂}
    (h : rec_to_asm_combine_stacks ins₁ ins₂ (some SPLeft) ics cs (R2AI false ret rs :: cs₁) cs₂) :
    (∃ ics' cs', ics = none :: ics' ∧ cs = R2AI false ret rs :: cs' ∧
      (ret ∉ ins₁ ∧ ret ∉ ins₂) ∧ rec_to_asm_combine_stacks ins₁ ins₂ none ics' cs' cs₁ cs₂) ∨
    (∃ ics' cs₂', ics = (some SPRight) :: ics' ∧ cs₂ = R2AI true ret rs :: cs₂' ∧
      ret ∈ ins₂ ∧ rec_to_asm_combine_stacks ins₁ ins₂ (some SPRight) ics' cs cs₁ cs₂') := by
  cases h with
  | RAC_cons h hn e e₁ e₂ hm =>
    rename_i side _ _ _ _ _ _
    rcases side with _ | ⟨_|_⟩
    · cases e; cases e₁; cases e₂
      exact .inl ⟨_,_,rfl,rfl,hm,h⟩
    · exact (hn rfl).elim
    · cases e; cases e₁; cases e₂
      exact .inr ⟨_,_,rfl,rfl,hm,h⟩

private theorem popRight {ret : Int} {rs : GMap Ident Int} {ics cs cs₁ cs₂}
    (h : rec_to_asm_combine_stacks ins₁ ins₂ (some SPRight) ics cs cs₁ (R2AI false ret rs :: cs₂)) :
    (∃ ics' cs', ics = none :: ics' ∧ cs = R2AI false ret rs :: cs' ∧
      (ret ∉ ins₁ ∧ ret ∉ ins₂) ∧ rec_to_asm_combine_stacks ins₁ ins₂ none ics' cs' cs₁ cs₂) ∨
    (∃ ics' cs₁', ics = (some SPLeft) :: ics' ∧ cs₁ = R2AI true ret rs :: cs₁' ∧
      ret ∈ ins₁ ∧ rec_to_asm_combine_stacks ins₁ ins₂ (some SPLeft) ics' cs cs₁' cs₂) := by
  cases h with
  | RAC_cons h hn e e₁ e₂ hm =>
    rename_i side _ _ _ _ _ _
    rcases side with _ | ⟨_|_⟩
    · cases e; cases e₁; cases e₂
      exact .inl ⟨_,_,rfl,rfl,hm,h⟩
    · cases e; cases e₁; cases e₂
      exact .inr ⟨_,_,rfl,rfl,hm,h⟩
    · exact (hn rfl).elim

private theorem enterLeft (hd : ins₁ ## ins₂)
    (hw : f2i_fns_ins_wf f2i₁ fns₁ ins₁) :
    ∀ s₁ s₂ s x₁ x₂ x a ics e a' e' ok,
      combineInv ins₁ ins₂ f2i₁ f2i₂ none s₁ s₂ s x₁ x₂ x a ics →
      asm_link_filter ins₁ ins₂ none a e (some SPLeft) a' e' ok →
      pp_to_all (rec_to_asm_pre (ins₁ ∪ ins₂) e' s) (fun r y =>
        ∀ x', satisfiable iprop(x ∗ y ∗ x') → ok ∧
        pp_to_ex (rec_to_asm_pre ins₁ e' s₁) (fun r' y' => ∃ e₀ ics' x₁' ok',
          satisfiable iprop(x₁ ∗ y' ∗ x₁') ∧ r.1 = r'.1 ∧
          rec_link_filter fns₁ fns₂ none ics e₀ (some SPLeft) ics' r.1 ok' ∧
          (ok' → combineInv ins₁ ins₂ f2i₁ f2i₂ (some SPLeft) r'.2 s₂ r.2
            x₁' x₂ x' a' ics'))) := by
  rintro ⟨cs₁,lr₁⟩ ⟨cs₂,lr₂⟩ ⟨cs,lr⟩ x₁ x₂ x a ics e a' e' ok hi hr
  simp only [combineInv,reduceCtorEq,true_and,false_and,or_false] at hi
  obtain ⟨hst,rfl,hx⟩ := hi
  obtain ⟨rfl,rfl,hr⟩ := hr
  cases e' with
  | EASyscallCall => cases hr.2.2.1
  | EASyscallRet => cases hr.1
  | EAJump rs mem =>
    obtain ⟨_,rfl,hpc,_⟩ := hr
    have pc : (rs !!! Ident.ofString "PC") ∈ ins₁ := by
      split at hpc
      · assumption
      split at hpc <;> contradiction
    intro b h ssz vs avs
    apply (pp_to_all_forall _ _).mpr
    intro r y hry x' hs
    refine ⟨rfl,b,h,ssz,vs,avs,?_⟩
    revert r y hry x' hs
    apply pp_to_all_forall_2
    cases b <;> simp only [pp_to_all,pp_to_ex,reduceCtorEq,↓reduceIte]
    · rintro v av ⟨rfl,rfl⟩ rsold cs' rfl hret x' hs
      rcases popEnv hst with ⟨ics',tail,hics,htail,_,hs'⟩|⟨_,_,_,_,hbad,_⟩
      rw [hx.to_eq] at hs
      refine ⟨v,av,⟨rfl,rfl⟩,rsold,tail,htail,hret,ERReturn v h (),ics',
        iprop(x' ∗ x₂ ∗ r2a_f2i_incl f2i₁ ins₁ ∗ r2a_f2i_incl f2i₂ ins₂),true,?_,rfl,
        ⟨rfl,rfl,hics,by decide⟩,fun _ => ⟨hs',rfl,.inr (.inl ⟨rfl,rfl,map_scramble_eq _ _⟩)⟩⟩
      · iSatMono hs
        iintro ⟨⟨h₁,h₂,ht⟩,hy,hx⟩
        iframe
      exact (hd _ ⟨pc,hbad⟩).elim
    · intro f hargs _ hret x' hs
      rw [hx.to_eq] at hs
      have hm : f ∈ fns₁ := by
        iSatStart hs
        iintro ⟨⟨-,-,ht₁,ht₂⟩,⟨-,hs,-⟩,-⟩
        ihave %hm := f2i_fns_ins_wf_in_ins f2i₁ fns₁ ins₁ f _ hw pc $$ ht₁ hs
        iSatStop
        exact hm
      have hr₁ : (rs !!! Ident.ofString "R30") ∉ ins₁ := fun h => hret (mem_union.mpr (.inl h))
      have hr₂ : (rs !!! Ident.ofString "R30") ∉ ins₂ := fun h => hret (mem_union.mpr (.inr h))
      refine ⟨f,hargs,pc,hr₁,ERCall f vs h (),none::ics,
        iprop(x' ∗ x₂ ∗ r2a_f2i_incl f2i₁ ins₁ ∗ r2a_f2i_incl f2i₂ ins₂),true,?_,rfl,
        ⟨rfl,rfl,?_,rfl,by decide⟩,
        fun _ => ⟨?_,rfl,.inr (.inl ⟨rfl,rfl,map_scramble_eq _ _⟩)⟩⟩
      · iSatMono hs
        iintro ⟨⟨h₁,h₂,ht⟩,hy,hx⟩
        iframe
      · simp [hm]
      exact RAC_cons (ret := (rs !!! Ident.ofString "R30")) (rs := rs) hst (by decide) rfl rfl rfl ⟨hr₁,hr₂⟩

private theorem enterRight (hd : ins₁ ## ins₂) (hf : fns₁ ## fns₂)
    (hw : f2i_fns_ins_wf f2i₂ fns₂ ins₂) :
    ∀ s₁ s₂ s x₁ x₂ x a ics e a' e' ok,
      combineInv ins₁ ins₂ f2i₁ f2i₂ none s₁ s₂ s x₁ x₂ x a ics →
      asm_link_filter ins₁ ins₂ none a e (some SPRight) a' e' ok →
      pp_to_all (rec_to_asm_pre (ins₁ ∪ ins₂) e' s) (fun r y =>
        ∀ x', satisfiable iprop(x ∗ y ∗ x') → ok ∧
        pp_to_ex (rec_to_asm_pre ins₂ e' s₂) (fun r' y' => ∃ e₀ ics' x₂' ok',
          satisfiable iprop(x₂ ∗ y' ∗ x₂') ∧ r.1 = r'.1 ∧
          rec_link_filter fns₁ fns₂ none ics e₀ (some SPRight) ics' r.1 ok' ∧
          (ok' → combineInv ins₁ ins₂ f2i₁ f2i₂ (some SPRight) s₁ r'.2 r.2
            x₁ x₂' x' a' ics'))) := by
  rintro ⟨cs₁,lr₁⟩ ⟨cs₂,lr₂⟩ ⟨cs,lr⟩ x₁ x₂ x a ics e a' e' ok hi hr
  simp only [combineInv,reduceCtorEq,true_and,false_and,or_false] at hi
  obtain ⟨hst,rfl,hx⟩ := hi
  obtain ⟨rfl,rfl,hr⟩ := hr
  cases e' with
  | EASyscallCall => cases hr.2.2.1
  | EASyscallRet => cases hr.1
  | EAJump rs mem =>
    obtain ⟨_,rfl,hpc,_⟩ := hr
    have pc : (rs !!! Ident.ofString "PC") ∈ ins₂ := by
      split at hpc
      · contradiction
      split at hpc <;> first | assumption | contradiction
    intro b h ssz vs avs
    apply (pp_to_all_forall _ _).mpr
    intro r y hry x' hs
    refine ⟨rfl,b,h,ssz,vs,avs,?_⟩
    revert r y hry x' hs
    apply pp_to_all_forall_2
    cases b <;> simp only [pp_to_all,pp_to_ex,reduceCtorEq,↓reduceIte]
    · rintro v av ⟨rfl,rfl⟩ rsold cs' rfl hret x' hs
      rcases popEnv hst with ⟨_,_,_,_,hbad,_⟩|⟨ics',tail,hics,htail,_,hs'⟩
      · exact (hd _ ⟨hbad,pc⟩).elim
      rw [hx.to_eq] at hs
      refine ⟨v,av,⟨rfl,rfl⟩,rsold,tail,htail,hret,ERReturn v h (),ics',
        iprop(x' ∗ x₁ ∗ r2a_f2i_incl f2i₁ ins₁ ∗ r2a_f2i_incl f2i₂ ins₂),true,?_,rfl,
        ⟨rfl,rfl,hics,by decide⟩,fun _ => ⟨hs',rfl,.inr (.inr ⟨rfl,rfl,map_scramble_eq _ _⟩)⟩⟩
      · iSatMono hs
        iintro ⟨⟨h₁,h₂,ht⟩,hy,hx⟩
        iframe
    · intro f hargs _ hret x' hs
      rw [hx.to_eq] at hs
      have hm : f ∈ fns₂ := by
        iSatStart hs
        iintro ⟨⟨-,-,ht₁,ht₂⟩,⟨-,hs,-⟩,-⟩
        ihave %hm := f2i_fns_ins_wf_in_ins f2i₂ fns₂ ins₂ f _ hw pc $$ ht₂ hs
        iSatStop
        exact hm
      have hr₁ : (rs !!! Ident.ofString "R30") ∉ ins₁ := fun h => hret (mem_union.mpr (.inl h))
      have hr₂ : (rs !!! Ident.ofString "R30") ∉ ins₂ := fun h => hret (mem_union.mpr (.inr h))
      refine ⟨f,hargs,pc,hr₂,ERCall f vs h (),none::ics,
        iprop(x' ∗ x₁ ∗ r2a_f2i_incl f2i₁ ins₁ ∗ r2a_f2i_incl f2i₂ ins₂),true,?_,rfl,
        ⟨rfl,rfl,?_,rfl,by decide⟩,
        fun _ => ⟨?_,rfl,.inr (.inr ⟨rfl,rfl,map_scramble_eq _ _⟩)⟩⟩
      · iSatMono hs
        iintro ⟨⟨h₁,h₂,ht⟩,hy,hx⟩
        iframe
      · have hn : f ∉ fns₁ := fun h => hf _ ⟨h,hm⟩
        simp [hn,hm]
      exact RAC_cons (ret := (rs !!! Ident.ofString "R30")) (rs := rs) hst (by decide) rfl rfl rfl ⟨hr₁,hr₂⟩

private theorem crossLeftRight (hd : ins₁ ## ins₂) (hf : fns₁ ## fns₂)
    (hw : f2i_fns_ins_wf f2i₂ fns₂ ins₂) :
    ∀ s₁ s₂ s x₁ x₂ x a ics e ok,
      combineInv ins₁ ins₂ f2i₁ f2i₂ (some SPLeft) s₁ s₂ s x₁ x₂ x a ics →
      pp_to_all (rec_to_asm_post ins₁ e s₁) (fun r y => ∀ a' e' x',
        satisfiable iprop(x' ∗ y ∗ x₁) →
        asm_link_filter ins₁ ins₂ (some SPLeft) a r.1 (some SPRight) a' e' ok →
        ok ∧ pp_to_ex (rec_to_asm_pre ins₂ e' s₂) (fun r' y' => ∃ ics' x₂' ok',
          satisfiable iprop(x₂ ∗ y' ∗ x₂') ∧
          rec_link_filter fns₁ fns₂ (some SPLeft) ics e (some SPRight) ics' r'.1 ok' ∧
          (ok' → combineInv ins₁ ins₂ f2i₁ f2i₂ (some SPRight) r.2 r'.2 s
            x' x₂' x a' ics'))) := by
  rintro ⟨cs₁,lr₁⟩ ⟨cs₂,lr₂⟩ ⟨cs,lr⟩ x₁ x₂ x a ics e ok hi
  simp only [combineInv,reduceCtorEq,Option.some.injEq,true_and,false_and,or_false,false_or] at hi
  obtain ⟨hst,rfl,hx,hmap⟩ := hi
  subst x₁
  cases e with
  | ERCall f vs h ς =>
    cases ς
    simp only [rec_to_asm_post,heap_of_event,vals_of_event,pp_to_all,asm_link_filter]
    rintro rs mem ssz avs hargs _ hr hsc _ _ x' hs ⟨rfl,rfl,_,rfl,hpc,_⟩
    have pc : (rs !!! Ident.ofString "PC") ∈ ins₂ := by
      split at hpc
      · contradiction
      split at hpc <;> first | assumption | contradiction
    have hm : f ∈ fns₂ := by
      iSatStart hs
      iintro ⟨-,⟨-,hs,-⟩,-,-,ht₁,ht₂⟩
      ihave %hm := f2i_fns_ins_wf_in_ins f2i₂ fns₂ ins₂ f _ hw pc $$ ht₂ hs
      iSatStop
      exact hm
    have hr' : (rs !!! Ident.ofString "R30") ∉ ins₂ := fun h => hd _ ⟨hr,h⟩
    refine ⟨rfl,true,h,ssz,vs,avs,f,hargs,pc,hr',some SPLeft::ics,
      iprop(x ∗ x' ∗ r2a_f2i_incl f2i₁ ins₁ ∗ r2a_f2i_incl f2i₂ ins₂),true,?_,
      ⟨rfl,rfl,?_,rfl,by decide⟩,fun _ => ⟨?_,rfl,.inr (.inr ⟨rfl,rfl,by r2a_split!⟩)⟩⟩
    · iSatMono hs
      iintro ⟨hx,hy,hx',hz,ht⟩
      iframe
    · have hn : f ∉ fns₁ := fun h => hf _ ⟨h,hm⟩
      simp [hn,hm]
    exact RAC_cons (ret := (rs !!! Ident.ofString "R30")) (rs := rs) hst (by decide) rfl rfl rfl hr
  | ERReturn v h ς =>
    cases ς
    simp only [rec_to_asm_post,heap_of_event,vals_of_event,pp_to_all,asm_link_filter]
    rintro rs mem ssz avs old cs' rfl hret hsc _ _ x' hs ⟨rfl,rfl,_,rfl,hpc,_⟩
    have pc : (rs !!! Ident.ofString "PC") ∈ ins₂ := by
      split at hpc
      · contradiction
      split at hpc <;> first | assumption | contradiction
    rcases popLeft hst with ⟨_,_,_,_,hbad,_⟩|⟨ics',tail,hics,htail,_,hst'⟩
    · exact (hbad.2 pc).elim
    let av := avs[0]?.getD default
    refine ⟨rfl,false,h,ssz,[v],[av],v,av,⟨rfl,rfl⟩,old,tail,htail,hret,ics',
      iprop(x ∗ x' ∗ r2a_f2i_incl f2i₁ ins₁ ∗ r2a_f2i_incl f2i₂ ins₂),true,?_,
      ⟨rfl,rfl,hics,by decide⟩,fun _ => ⟨hst',rfl,.inr (.inr ⟨rfl,rfl,by r2a_split!⟩)⟩⟩
    iSatMono hs
    iintro ⟨hx,⟨⟨hm,hh,hvs⟩,-⟩,hx',hz,ht⟩
    icases bigSepL2_cons_inv_left.mp $$ hvs with ⟨%a,%as',%he,hv,-⟩
    subst avs
    rw [bigSepL2_cons.to_eq,bigSepL2_nil.to_eq]
    simp only [av,List.getElem?_cons_zero,Option.getD_some]
    iframe

private theorem routedOutside {pc : Int}
    (he : none = (if pc ∈ ins₁ then some SPLeft else if pc ∈ ins₂ then some SPRight else none)) :
    pc ∉ ins₁ ∪ ins₂ := by
  split at he
  · contradiction
  split at he
  · contradiction
  exact fun h => (mem_union.mp h).elim (by assumption) (by assumption)

private theorem leaveLeft (hw₁ : f2i_fns_ins_wf f2i₁ fns₁ ins₁)
    (hw₂ : f2i_fns_ins_wf f2i₂ fns₂ ins₂) :
    ∀ s₁ s₂ s x₁ x₂ x a ics e ok,
      combineInv ins₁ ins₂ f2i₁ f2i₂ (some SPLeft) s₁ s₂ s x₁ x₂ x a ics →
      pp_to_all (rec_to_asm_post ins₁ e s₁) (fun r y => ∀ a' e' x',
        satisfiable iprop(x' ∗ y ∗ x₁) →
        asm_link_filter ins₁ ins₂ (some SPLeft) a r.1 none a' e' ok →
        ∃ e'' ics' ok',
          rec_link_filter fns₁ fns₂ (some SPLeft) ics e none ics' e'' ok' ∧ ok ∧ ok' ∧
          pp_to_ex (rec_to_asm_post (ins₁ ∪ ins₂) e'' s) (fun r' y' => ∃ x'',
            satisfiable iprop(x'' ∗ y' ∗ x) ∧ r'.1 = e' ∧
            combineInv ins₁ ins₂ f2i₁ f2i₂ none r.2 s₂ r'.2
              x' x₂ x'' a' ics')) := by
  rintro ⟨cs₁,lr₁⟩ ⟨cs₂,lr₂⟩ ⟨cs,lr⟩ x₁ x₂ x a ics e ok hi
  simp only [combineInv,reduceCtorEq,Option.some.injEq,true_and,false_and,or_false,false_or] at hi
  obtain ⟨hst,rfl,hx,hmap⟩ := hi
  subst x₁
  cases e with
  | ERCall f vs h ς =>
    cases ς
    simp only [rec_to_asm_post,heap_of_event,vals_of_event,pp_to_all,asm_link_filter]
    rintro rs mem ssz avs hargs _ hr hsc _ _ x' hs ⟨rfl,rfl,_,rfl,hpc,_⟩
    have pc : (rs !!! Ident.ofString "PC") ∉ ins₁ ∪ ins₂ := routedOutside hpc
    have hm : f ∉ fns₁ ∪ fns₂ := by
      have hn₁ : (rs !!! Ident.ofString "PC") ∉ ins₁ := fun h => pc (mem_union.mpr (.inl h))
      have hn₂ : (rs !!! Ident.ofString "PC") ∉ ins₂ := fun h => pc (mem_union.mpr (.inr h))
      iSatStart hs
      iintro ⟨-,⟨-,#hs,-⟩,-,-,ht₁,ht₂⟩
      ihave %hm₁ := f2i_fns_ins_wf_not_in_ins f2i₁ fns₁ ins₁ f _ hw₁ hn₁ $$ ht₁ hs
      ihave %hm₂ := f2i_fns_ins_wf_not_in_ins f2i₂ fns₂ ins₂ f _ hw₂ hn₂ $$ ht₂ hs
      iSatStop
      exact fun h => (mem_union.mp h).elim hm₁ hm₂
    refine ⟨ERCall f vs h (),some SPLeft::ics,true,⟨rfl,rfl,?_,rfl,by decide⟩,rfl,rfl,
      rs,mem,ssz,?_⟩
    · split
      · exact (hm (mem_union.mpr (.inl (by assumption)))).elim
      split
      · exact (hm (mem_union.mpr (.inr (by assumption)))).elim
      rfl
    simp only [pp_to_ex]
    r2a_split!
    · exact mem_union.mpr (.inl hr)
    case w => exact iprop(x' ∗ x₂ ∗ r2a_f2i_incl f2i₁ ins₁ ∗ r2a_f2i_incl f2i₂ ins₂)
    · iSatMono hs
      iintro ⟨hx,hy,hx',hz,ht⟩
      iframe
    exact ⟨RAC_cons (ret := (rs !!! Ident.ofString "R30")) (rs := rs) hst (by decide) rfl rfl rfl hr,
      rfl,.inl ⟨rfl,.rfl⟩⟩
  | ERReturn v h ς =>
    cases ς
    simp only [rec_to_asm_post,heap_of_event,vals_of_event,pp_to_all,asm_link_filter]
    rintro rs mem ssz avs old cs' rfl hret hsc _ _ x' hs ⟨rfl,rfl,_,rfl,hpc,_⟩
    have pc : (rs !!! Ident.ofString "PC") ∉ ins₁ ∪ ins₂ := routedOutside hpc
    rcases popLeft hst with ⟨ics',tail,hics,htail,_,hst'⟩|⟨_,_,_,_,hbad,_⟩
    · refine ⟨ERReturn v h (),ics',true,⟨rfl,rfl,hics,by decide⟩,rfl,rfl,
        rs,mem,ssz,avs,?_⟩
      simp only [pp_to_ex]
      r2a_split!
      · exact htail
      case w => exact iprop(x' ∗ x₂ ∗ r2a_f2i_incl f2i₁ ins₁ ∗ r2a_f2i_incl f2i₂ ins₂)
      · iSatMono hs
        iintro ⟨hx,hy,hx',hz,ht⟩
        iframe
      exact ⟨hst',rfl,.inl ⟨rfl,.rfl⟩⟩
    exact (pc (mem_union.mpr (.inr hbad))).elim

private theorem crossRightLeft (hd : ins₁ ## ins₂)
    (hw : f2i_fns_ins_wf f2i₁ fns₁ ins₁) :
    ∀ s₁ s₂ s x₁ x₂ x a ics e ok,
      combineInv ins₁ ins₂ f2i₁ f2i₂ (some SPRight) s₁ s₂ s x₁ x₂ x a ics →
      pp_to_all (rec_to_asm_post ins₂ e s₂) (fun r y => ∀ a' e' x',
        satisfiable iprop(x' ∗ y ∗ x₂) →
        asm_link_filter ins₁ ins₂ (some SPRight) a r.1 (some SPLeft) a' e' ok →
        ok ∧ pp_to_ex (rec_to_asm_pre ins₁ e' s₁) (fun r' y' => ∃ ics' x₁' ok',
          satisfiable iprop(x₁ ∗ y' ∗ x₁') ∧
          rec_link_filter fns₁ fns₂ (some SPRight) ics e (some SPLeft) ics' r'.1 ok' ∧
          (ok' → combineInv ins₁ ins₂ f2i₁ f2i₂ (some SPLeft) r'.2 r.2 s
            x₁' x' x a' ics'))) := by
  rintro ⟨cs₁,lr₁⟩ ⟨cs₂,lr₂⟩ ⟨cs,lr⟩ x₁ x₂ x a ics e ok hi
  simp only [combineInv,reduceCtorEq,Option.some.injEq,true_and,false_and,false_or] at hi
  obtain ⟨hst,rfl,hx,hmap⟩ := hi
  subst x₂
  cases e with
  | ERCall f vs h ς =>
    cases ς
    simp only [rec_to_asm_post,heap_of_event,vals_of_event,pp_to_all,asm_link_filter]
    rintro rs mem ssz avs hargs _ hr hsc _ _ x' hs ⟨rfl,rfl,_,rfl,hpc,_⟩
    have pc : (rs !!! Ident.ofString "PC") ∈ ins₁ := by
      split at hpc
      · assumption
      contradiction
    have hm : f ∈ fns₁ := by
      iSatStart hs
      iintro ⟨-,⟨-,hs,-⟩,-,-,ht₁,ht₂⟩
      ihave %hm := f2i_fns_ins_wf_in_ins f2i₁ fns₁ ins₁ f _ hw pc $$ ht₁ hs
      iSatStop
      exact hm
    have hr' : (rs !!! Ident.ofString "R30") ∉ ins₁ := fun h => hd _ ⟨h,hr⟩
    refine ⟨rfl,true,h,ssz,vs,avs,f,hargs,pc,hr',some SPRight::ics,
      iprop(x ∗ x' ∗ r2a_f2i_incl f2i₁ ins₁ ∗ r2a_f2i_incl f2i₂ ins₂),true,?_,
      ⟨rfl,rfl,?_,rfl,by decide⟩,fun _ => ⟨?_,rfl,.inr (.inl ⟨rfl,rfl,by r2a_split!⟩)⟩⟩
    · iSatMono hs
      iintro ⟨hx,hy,hx',hz,ht⟩
      iframe
    · simp [hm]
    exact RAC_cons (ret := (rs !!! Ident.ofString "R30")) (rs := rs) hst (by decide) rfl rfl rfl hr
  | ERReturn v h ς =>
    cases ς
    simp only [rec_to_asm_post,heap_of_event,vals_of_event,pp_to_all,asm_link_filter]
    rintro rs mem ssz avs old cs' rfl hret hsc _ _ x' hs ⟨rfl,rfl,_,rfl,hpc,_⟩
    have pc : (rs !!! Ident.ofString "PC") ∈ ins₁ := by
      split at hpc
      · assumption
      split at hpc <;> contradiction
    rcases popRight hst with ⟨_,_,_,_,hbad,_⟩|⟨ics',tail,hics,htail,_,hst'⟩
    · exact (hbad.1 pc).elim
    let av := avs[0]?.getD default
    refine ⟨rfl,false,h,ssz,[v],[av],v,av,⟨rfl,rfl⟩,old,tail,htail,hret,ics',
      iprop(x ∗ x' ∗ r2a_f2i_incl f2i₁ ins₁ ∗ r2a_f2i_incl f2i₂ ins₂),true,?_,
      ⟨rfl,rfl,hics,by decide⟩,fun _ => ⟨hst',rfl,.inr (.inl ⟨rfl,rfl,by r2a_split!⟩)⟩⟩
    iSatMono hs
    iintro ⟨hx,⟨⟨hm,hh,hvs⟩,-⟩,hx',hz,ht⟩
    icases bigSepL2_cons_inv_left.mp $$ hvs with ⟨%a,%as',%he,hv,-⟩
    subst avs
    rw [bigSepL2_cons.to_eq,bigSepL2_nil.to_eq]
    simp only [av,List.getElem?_cons_zero,Option.getD_some]
    iframe

private theorem leaveRight (hw₁ : f2i_fns_ins_wf f2i₁ fns₁ ins₁)
    (hw₂ : f2i_fns_ins_wf f2i₂ fns₂ ins₂) :
    ∀ s₁ s₂ s x₁ x₂ x a ics e ok,
      combineInv ins₁ ins₂ f2i₁ f2i₂ (some SPRight) s₁ s₂ s x₁ x₂ x a ics →
      pp_to_all (rec_to_asm_post ins₂ e s₂) (fun r y => ∀ a' e' x',
        satisfiable iprop(x' ∗ y ∗ x₂) →
        asm_link_filter ins₁ ins₂ (some SPRight) a r.1 none a' e' ok →
        ∃ e'' ics' ok',
          rec_link_filter fns₁ fns₂ (some SPRight) ics e none ics' e'' ok' ∧ ok ∧ ok' ∧
          pp_to_ex (rec_to_asm_post (ins₁ ∪ ins₂) e'' s) (fun r' y' => ∃ x'',
            satisfiable iprop(x'' ∗ y' ∗ x) ∧ r'.1 = e' ∧
            combineInv ins₁ ins₂ f2i₁ f2i₂ none s₁ r.2 r'.2
              x₁ x' x'' a' ics')) := by
  rintro ⟨cs₁,lr₁⟩ ⟨cs₂,lr₂⟩ ⟨cs,lr⟩ x₁ x₂ x a ics e ok hi
  simp only [combineInv,reduceCtorEq,Option.some.injEq,true_and,false_and,false_or] at hi
  obtain ⟨hst,rfl,hx,hmap⟩ := hi
  subst x₂
  cases e with
  | ERCall f vs h ς =>
    cases ς
    simp only [rec_to_asm_post,heap_of_event,vals_of_event,pp_to_all,asm_link_filter]
    rintro rs mem ssz avs hargs _ hr hsc _ _ x' hs ⟨rfl,rfl,_,rfl,hpc,_⟩
    have pc : (rs !!! Ident.ofString "PC") ∉ ins₁ ∪ ins₂ := routedOutside hpc
    have hm : f ∉ fns₁ ∪ fns₂ := by
      have hn₁ : (rs !!! Ident.ofString "PC") ∉ ins₁ := fun h => pc (mem_union.mpr (.inl h))
      have hn₂ : (rs !!! Ident.ofString "PC") ∉ ins₂ := fun h => pc (mem_union.mpr (.inr h))
      iSatStart hs
      iintro ⟨-,⟨-,#hs,-⟩,-,-,ht₁,ht₂⟩
      ihave %hm₁ := f2i_fns_ins_wf_not_in_ins f2i₁ fns₁ ins₁ f _ hw₁ hn₁ $$ ht₁ hs
      ihave %hm₂ := f2i_fns_ins_wf_not_in_ins f2i₂ fns₂ ins₂ f _ hw₂ hn₂ $$ ht₂ hs
      iSatStop
      exact fun h => (mem_union.mp h).elim hm₁ hm₂
    refine ⟨ERCall f vs h (),some SPRight::ics,true,⟨rfl,rfl,?_,rfl,by decide⟩,rfl,rfl,
      rs,mem,ssz,?_⟩
    · split
      · exact (hm (mem_union.mpr (.inl (by assumption)))).elim
      split
      · exact (hm (mem_union.mpr (.inr (by assumption)))).elim
      rfl
    simp only [pp_to_ex]
    r2a_split!
    · exact mem_union.mpr (.inr hr)
    case w => exact iprop(x₁ ∗ x' ∗ r2a_f2i_incl f2i₁ ins₁ ∗ r2a_f2i_incl f2i₂ ins₂)
    · iSatMono hs
      iintro ⟨hx,hy,hx',hz,ht⟩
      iframe
    exact ⟨RAC_cons (ret := (rs !!! Ident.ofString "R30")) (rs := rs) hst (by decide) rfl rfl rfl hr,
      rfl,.inl ⟨rfl,.rfl⟩⟩
  | ERReturn v h ς =>
    cases ς
    simp only [rec_to_asm_post,heap_of_event,vals_of_event,pp_to_all,asm_link_filter]
    rintro rs mem ssz avs old cs' rfl hret hsc _ _ x' hs ⟨rfl,rfl,_,rfl,hpc,_⟩
    have pc : (rs !!! Ident.ofString "PC") ∉ ins₁ ∪ ins₂ := routedOutside hpc
    rcases popRight hst with ⟨ics',tail,hics,htail,_,hst'⟩|⟨_,_,_,_,hbad,_⟩
    · refine ⟨ERReturn v h (),ics',true,⟨rfl,rfl,hics,by decide⟩,rfl,rfl,
        rs,mem,ssz,avs,?_⟩
      simp only [pp_to_ex]
      r2a_split!
      · exact htail
      case w => exact iprop(x₁ ∗ x' ∗ r2a_f2i_incl f2i₁ ins₁ ∗ r2a_f2i_incl f2i₂ ins₂)
      · iSatMono hs
        iintro ⟨hx,hy,hx',hz,ht⟩
        iframe
      exact ⟨hst',rfl,.inl ⟨rfl,.rfl⟩⟩
    exact (pc (mem_union.mpr (.inl hbad))).elim

end Combine

@[rocq_alias dimsum.examples.rec_to_asm2.rec_to_asm_combine]
theorem rec_to_asm_combine (ins₁ ins₂ : GSet Int) (fns₁ fns₂ : GSet Ident)
    (f2i₁ f2i₂ : GMap Ident Int) (mo₁ mo₂ : GMap Int (Option Int))
    (h₀₁ h₀₂ : GMap Prov (GMap Int RecVal)) (m₁ m₂ : Module.{s,0} rec_event)
    [VisNoAng m₁.m_trans] [VisNoAng m₂.m_trans]
    (hdi : ins₁ ## ins₂) (hdf : fns₁ ## fns₂) (hdm : mo₁ ##ₘ mo₂) (hdh : h₀₁ ##ₘ h₀₂)
    (hw₁ : f2i_fns_ins_wf f2i₁ fns₁ ins₁) (hw₂ : f2i_fns_ins_wf f2i₂ fns₂ ins₂)
    (hag : map_agree f2i₁ f2i₂)
    (hi₁ : map_Forall (fun f i => i ∉ ins₂ ∨ f2i₂ !! f = some i) f2i₁)
    (hi₂ : map_Forall (fun f i => i ∉ ins₁ ∨ f2i₁ !! f = some i) f2i₂) :
    trefines (asm_link ins₁ ins₂ (rec_to_asm ins₁ f2i₁ mo₁ h₀₁ m₁) (rec_to_asm ins₂ f2i₂ mo₂ h₀₂ m₂))
      (rec_to_asm (ins₁ ∪ ins₂) (f2i₁ ∪ₘ f2i₂) (mo₁ ∪ₘ mo₂) (h₀₁ ∪ₘ h₀₂)
        (rec_link fns₁ fns₂ m₁ m₂)) := by
  refine prepost_link.{0,0,0,0,0,s,0,0,0,0,0} (combineInv ins₁ ins₂ f2i₁ f2i₂)
    (rec_to_asm_pre ins₁) (rec_to_asm_post ins₁) (rec_to_asm_pre ins₂) (rec_to_asm_post ins₂)
    (rec_to_asm_pre (ins₁ ∪ ins₂)) (rec_to_asm_post (ins₁ ∪ ins₂))
    (asm_link_filter ins₁ ins₂) (rec_link_filter fns₁ fns₂) m₁ m₂
    (R2A [] ∅) (R2A [] ∅)
    iprop(r2a_mem_map mo₁ ∗ ([∗map] p ↦ b ∈ h₀₁, p ↦∗h b) ∗ r2a_f2i_incl f2i₁ ins₁)
    iprop(r2a_mem_map mo₂ ∗ ([∗map] p ↦ b ∈ h₀₂, p ↦∗h b) ∗ r2a_f2i_incl f2i₂ ins₂)
    iprop(r2a_mem_map (mo₁ ∪ₘ mo₂) ∗ ([∗map] p ↦ b ∈ h₀₁ ∪ₘ h₀₂, p ↦∗h b) ∗
      r2a_f2i_incl (f2i₁ ∪ₘ f2i₂) (ins₁ ∪ ins₂))
    none [] (R2A [] ∅) ?_ ?_
    (enterLeft hdi hw₁) (enterRight hdi hdf hw₂)
    (crossLeftRight hdi hdf hw₂) (leaveLeft hw₁ hw₂)
    (crossRightLeft hdi hw₁) (leaveRight hw₁ hw₂)
  · intro p a e p' a' e' ok hr
    cases e <;> simp only [asm_link_filter] at hr <;> grind
  refine ⟨RAC_nil,rfl,.inl ⟨rfl,?_⟩⟩
  have ht := r2a_f2i_incl_union f2i₁ f2i₂ ins₁ ins₂ (map_agree_spec.mpr (map_agree_spec.mp hag))
    (fun i f hm he => (hi₂ f i he).resolve_left (not_not_intro hm))
    (fun i f hm he => (hi₁ f i he).resolve_left (not_not_intro hm))
  have hh : ([∗map] p ↦ b ∈ h₀₁ ∪ₘ h₀₂, p ↦∗h b) ⊣⊢
      ([∗map] p ↦ b ∈ h₀₁, p ↦∗h b) ∗ [∗map] p ↦ b ∈ h₀₂, p ↦∗h b := bigSepM_union hdh
  rw [(r2a_mem_map_union _ _ hdm).to_eq,hh.to_eq,ht.to_eq]
  constructor
  · iintro ⟨⟨hm₁,hm₂⟩,⟨hh₁,hh₂⟩,#hf₁,#hf₂⟩
    iframe hm₁ hm₂ hh₁ hh₂ hf₁ hf₂
  iintro ⟨⟨hm₁,hh₁,#hf₁⟩,⟨hm₂,hh₂,#hf₂⟩,-⟩
  iframe hm₁ hm₂ hh₁ hh₂ hf₁ hf₂

/-! ## Simulation at calls and returns (1502–1712) -/

section Simulation

private abbrev R2AWrapped :=
  (SeqMapCase.{s,0} rec_event × RecState.{s}) ×
    (@PPCase.{0,0,s} RecEvent AsmEvent × RecToAsmState) × uPred_small rec_to_asmUR

-- The relation on waiting configurations used by tsim_remember_call (1565–1579).
private def r2aSuspended (INV : UPred rec_to_asmUR) (ins : GMap Int asm_instr) (fns : GMap Ident FnDef)
    (f2i : GMap Ident Int) (d : Nat) (b : Bool)
    (x y : AsmState.{s} × R2AWrapped.{s}) : Prop :=
  ∃ K rr₁ rr₂,
    y.1.asm_cur_instr = AWaiting ∧ y.1.asm_instrs = ins ∧
    y.2.1.2.st_expr = expr_fill K (Waiting (decide (d ≠ 0))) ∧ y.2.1.2.st_fns = fns ∧
    y.2.2.1.1 = PPOutside ∧ y.2.1.1 = SMFilter ∧ (d = 0 ↔ y.2.2.1.2.r2a_calls = []) ∧
    x.2.2.2 = uPred_shrink rr₁ ∧ y.2.2.2 = uPred_shrink rr₂ ∧
    (∃ rr₂' : UPred rec_to_asmUR, rr₂ ⊣⊢ INV ∗ r2a_f2i_incl f2i (FiniteMap.dom_set ins) ∗ rr₂') ∧
    if b then y.2.1.2.st_expr = x.2.1.2.st_expr ∧
      y.2.2.1.2.r2a_calls = x.2.2.1.2.r2a_calls ∧ rr₁ = rr₂
    else True

-- The paired return relation (1580–1597).
private def r2aResumed (ins : GMap Int asm_instr) (i₁ : AsmState.{s}) (t₁ : R2AWrapped.{s})
    (i₂ : AsmState.{s}) (t₂ : R2AWrapped.{s}) : Prop :=
  ∃ i K av v pc lr' ssz rr₁ rr₂,
    t₁.2.2 = uPred_shrink rr₁ ∧ t₂.2.2 = uPred_shrink rr₂ ∧
    i₂.asm_regs !!! Ident.ofString "PC" = pc ∧ ins !! pc = some i ∧
    satisfiable iprop(r2a_mem_inv (i₂.asm_regs !!! Ident.ofString "SP") ssz i₂.asm_mem ∗
      r2a_heap_inv t₂.1.2.st_heap ∗ r2a_val_rel v av ∗ rr₁ ∗ rr₂) ∧
    r2a_regs_ret i₂.asm_regs lr' av ∧ i₂.asm_cur_instr = ARunning [] ∧
    i₁.asm_instrs = i₂.asm_instrs ∧ t₂.1.1 = SMProg ∧
    t₁.1.2.st_expr = expr_fill K (Waiting true) ∧ t₂.1.2.st_expr = expr_fill K (Val v) ∧
    t₁.1.2.st_fns = t₂.1.2.st_fns ∧ t₂.2.1.1 = PPInside ∧
    t₁.2.1.2.r2a_calls = R2AI true pc lr' :: t₂.2.1.2.r2a_calls ∧
    t₂.2.1.2.r2a_last_regs = i₂.asm_regs

@[instance_reducible] private def r2aSuspendedTrans (INV : UPred rec_to_asmUR) (ins : GMap Int asm_instr) (fns : GMap Ident FnDef)
    (f2i : GMap Ident Int) (d : Nat) (b : Bool) :
    let L := r2aSuspended.{s} INV ins fns f2i d b
    Trans L L L := by
  constructor
  rintro x y z ⟨_,a,b',_,_,_,_,_,_,_,hx,hy,_,he⟩
    ⟨K,c,r,hi,hins,hw,hfs,ht,hf,hd,hy',hz,hr,he'⟩
  cases (uPred_shrink_inj rec_to_asmUR).inj _ _ (hy.symm.trans hy')
  refine ⟨K,a,r,hi,hins,hw,hfs,ht,hf,hd,hx,hz,hr,?_⟩
  cases b
  · trivial
  exact ⟨he'.1.trans he.1,he'.2.1.trans he.2.1,he.2.2.trans he'.2.2⟩

-- The inner loop shares the function hypothesis between local and external calls (1614–1638).
private def r2aBody (INV : UPred rec_to_asmUR) (ins : GMap Int asm_instr) (fns : GMap Ident FnDef)
    (f2i : GMap Ident Int) (n : Ordinal.{s}) (i : AsmState.{s}) (t : R2AWrapped.{s}) : Prop :=
  ∃ K pc code f fn vs r' ssz rr,
    t.2.2 = uPred_shrink rr ∧ i.asm_regs !!! Ident.ofString "PC" = pc ∧
    ins !! pc = some code ∧ fns !! f = some fn ∧ i.asm_instrs = ins ∧ t.1.2.st_fns = fns ∧
    satisfiable iprop(r2a_mem_inv (i.asm_regs !!! Ident.ofString "SP") ssz i.asm_mem ∗
      r2a_heap_inv t.1.2.st_heap ∗ r2a_f2i_incl f2i (FiniteMap.dom_set ins) ∗
      r2a_f2i_incl (<[f := pc]>∅) ∅ ∗ r2a_args 0 vs i.asm_regs ∗ INV ∗ r' ∗ rr) ∧
    i.asm_cur_instr = ARunning [] ∧
    t.1.2.st_expr = expr_fill K (AllocA fn.fd_vars (subst_static f fn.fd_static_vars
      (static_labels f (fn.fd_static_vars.map Prod.snd) ()) (subst_l fn.fd_args vs fn.fd_body))) ∧
    map_scramble touched_registers t.2.1.2.r2a_last_regs i.asm_regs ∧
    vs.length = fn.fd_args.length ∧ t.2.1.1 = PPInside ∧ t.1.1 = SMProg ∧
    ∀ rs' mem' ssz' av v h' lr' rf',
      rs' !!! Ident.ofString "PC" = i.asm_regs !!! Ident.ofString "R30" →
      satisfiable iprop(r2a_mem_inv (rs' !!! Ident.ofString "SP") ssz' mem' ∗
        r2a_heap_inv h' ∗ r2a_f2i_incl f2i (FiniteMap.dom_set ins) ∗
        r2a_val_rel v av ∗ INV ∗ r' ∗ rf') →
      r2a_regs_ret rs' i.asm_regs av →
      map_scramble touched_registers lr' rs' →
      (⟨ARunning [],rs',mem',ins⟩ : AsmState) ⪯{asm_trans, rec_to_asm_trans (FiniteMap.dom_set ins) f2i rec_trans, n, true}
        ((SMProg,Rec (expr_fill K (Val v)) h' () fns),
          ((PPInside,R2A t.2.1.2.r2a_calls lr'),uPred_shrink rf'))

private theorem r2aBodyMono (INV : UPred rec_to_asmUR) (ins : GMap Int asm_instr) (fns : GMap Ident FnDef)
    (f2i : GMap Ident Int) (n n' : Ordinal.{s}) (i : AsmState.{s}) (t : R2AWrapped.{s})
    (hn : oS n' ⊆ n) (hb : r2aBody INV ins fns f2i n i t) :
    r2aBody INV ins fns f2i n' i t := by
  obtain ⟨K,pc,c,f,fn,vs,r,ssz,rr,hr,hpc,hc,hf,hi,hfs,hs,ha,he,hm,hl,ht,hm',hk⟩ := hb
  refine ⟨K,pc,c,f,fn,vs,r,ssz,rr,hr,hpc,hc,hf,hi,hfs,hs,ha,he,hm,hl,ht,hm',?_⟩
  intro rs mem sz av v h lr rf hp hsat hret hsc
  exact tsim_mono _ _ _ _ _ _ (hk rs mem sz av v h lr rf hp hsat hret hsc) (o_le.trans (o_le_S _) hn)

@[rocq_alias dimsum.examples.rec_to_asm2.rec_to_asm_proof]
theorem rec_to_asm_proof (INV : UPred rec_to_asmUR) (ins : GMap Int asm_instr) (fns : GMap Ident FnDef)
    (ins_dom : GSet Int) (f2i : GMap Ident Int) (mo : GMap Int (Option Int))
    (h₀ : GMap Prov (GMap Int RecVal)) (hdom : ins_dom = FiniteMap.dom_set ins)
    (hw : f2i_fns_ins_wf f2i (FiniteMap.dom_set fns) ins_dom)
    (hinit : ∀ mem sp ssz h,
      ⊢ r2a_mem_inv sp ssz mem -∗ r2a_heap_inv h -∗ r2a_mem_map mo -∗
        r2a_f2i_incl f2i ins_dom -∗ ([∗map] p ↦ b ∈ h₀, p ↦∗h b) ==∗
        INV ∗ r2a_mem_inv sp ssz mem ∗ r2a_heap_inv h)
    (hfn : ∀ (n : Ordinal.{s}) i rs mem K f fn vs h cs pc ssz rf rc lr,
      (rs !!! Ident.ofString "PC") = pc → ins !! pc = some i → fns !! f = some fn → f2i !! f = some pc →
      satisfiable iprop(r2a_mem_inv (rs !!! Ident.ofString "SP") ssz mem ∗ r2a_heap_inv h ∗
        r2a_f2i_incl f2i ins_dom ∗ r2a_args 0 vs rs ∗ INV ∗ rf ∗ rc) →
      vs.length = fn.fd_args.length →
      map_scramble touched_registers lr rs →
      (∀ K' rs' mem' f' es vs' pc' ssz' h' lr' rf' r',
        List.Forall₂ (fun e v => e = Val v) es vs' →
        (rs' !!! Ident.ofString "PC") = pc' →
        satisfiable iprop(r2a_mem_inv (rs' !!! Ident.ofString "SP") ssz' mem' ∗ r2a_heap_inv h' ∗
          r2a_args 0 vs' rs' ∗ r2a_f2i_incl (<[f' := pc']>∅) ∅ ∗
          r2a_f2i_incl f2i ins_dom ∗ INV ∗ rf' ∗ r') →
        (ins !! (rs' !!! Ident.ofString "R30")).isSome →
        map_scramble touched_registers lr' rs' →
        (∀ rs'' ssz'' mem'' av v h'' rf'' lr'',
          (rs'' !!! Ident.ofString "PC") = (rs' !!! Ident.ofString "R30") →
          satisfiable iprop(r2a_mem_inv (rs'' !!! Ident.ofString "SP") ssz'' mem'' ∗ r2a_heap_inv h'' ∗
            r2a_val_rel v av ∗ INV ∗ rf'' ∗ r') →
          r2a_regs_ret rs'' rs' av →
          map_scramble touched_registers lr'' rs'' →
          (⟨ARunning [],rs'',mem'',ins⟩ : AsmState) ⪯{asm_trans, rec_to_asm_trans ins_dom f2i rec_trans, n, true}
            ((SMProg,Rec (expr_fill K (expr_fill K' (Val v))) h'' () fns),
              ((PPInside,R2A cs lr''),uPred_shrink rf''))) →
        (⟨ARunning [],rs',mem',ins⟩ : AsmState) ⪯{asm_trans, rec_to_asm_trans ins_dom f2i rec_trans, n, true}
          ((SMProg,Rec (expr_fill K (expr_fill K' (Call (Val (ValFn f')) es))) h' () fns),
            ((PPInside,R2A cs lr'),uPred_shrink rf'))) →
      (∀ rs' mem' ssz' av v h' lr' rf',
        (rs' !!! Ident.ofString "PC") = (rs !!! Ident.ofString "R30") →
        satisfiable iprop(r2a_mem_inv (rs' !!! Ident.ofString "SP") ssz' mem' ∗ r2a_heap_inv h' ∗
          r2a_val_rel v av ∗ INV ∗ rf' ∗ rc) →
        r2a_regs_ret rs' rs av →
        map_scramble touched_registers lr' rs' →
        (⟨ARunning [],rs',mem',ins⟩ : AsmState) ⪯{asm_trans, rec_to_asm_trans ins_dom f2i rec_trans, n, true}
          ((SMProg,Rec (expr_fill K (Val v)) h' () fns),((PPInside,R2A cs lr'),uPred_shrink rf'))) →
      (⟨ARunning [],rs,mem,ins⟩ : AsmState) ⪯{asm_trans, rec_to_asm_trans ins_dom f2i rec_trans, n, false}
        ((SMProg,Rec (expr_fill K (AllocA fn.fd_vars (subst_static f fn.fd_static_vars
          (static_labels f (fn.fd_static_vars.map Prod.snd) ()) (subst_l fn.fd_args vs fn.fd_body)))) h () fns),
          ((PPInside,R2A cs lr),uPred_shrink rf))) :
    trefines (asm_mod.{s} ins) (rec_to_asm ins_dom f2i mo h₀ (rec_mod fns)) := by
  subst ins_dom
  have hframe := mod_prepost_impl_prop.{0,0,0,0,0,s,0} (rec_mod fns)
    (rec_to_asm_pre (FiniteMap.dom_set ins)) (rec_to_asm_post (FiniteMap.dom_set ins)) (R2A [] ∅)
    iprop(INV ∗ r2a_f2i_incl f2i (FiniteMap.dom_set ins))
    iprop(r2a_mem_map mo ∗ ([∗map] p ↦ b ∈ h₀, p ↦∗h b) ∗ r2a_f2i_incl f2i (FiniteMap.dom_set ins))
  refine trefines.trans ?_ (hframe ?_)
  case refine_2 =>
    intro e
    cases e <;> simp only [rec_to_asm_pre,pp_to_all,false_implies]
    intro b h ssz vs avs
    cases b <;> simp only [reduceCtorEq,↓reduceIte,pp_to_all]
    · intro _ _ _ _ _ hf
      cases hf
    intro f _ _ _
    iintro ⟨ho,hb,#ht⟩ ⟨⟨hm,hh,ha⟩,hs⟩
    imod hinit _ _ _ _ $$ hm hh ho ht hb with ⟨hv,hm,hh⟩
    imodintro
    iframe hv hm hh ha hs ht
  clear hframe hinit
  apply tsim_implies_trefines
  intro n₀
  letI := r2aSuspendedTrans.{s} INV ins fns f2i
  refine tsim_remember_call _ _ (r2aSuspended INV ins fns f2i) _ _ (r2aResumed ins) _ _ ?_ ?_ ?_
  · rintro d x y x' y' ⟨K,r₁,r₂,hi,hins,he,hfs,ht,hm,hd,hx,hy,hr,_⟩
    exact ⟨K,r₁,r₂,hi,hins,he,hfs,ht,hm,hd,hx,hy,hr,trivial⟩
  · let init := iprop(INV ∗ r2a_f2i_incl f2i (FiniteMap.dom_set ins))
    refine ⟨[],init,init,rfl,rfl,rfl,rfl,rfl,rfl,iff_of_true rfl rfl,rfl,rfl,⟨iprop(emp),?_⟩,trivial⟩
    unfold init
    rw [sep_emp.to_eq]
    exact .rfl
  rintro n ⟨i,regs,mem,ins'⟩ ⟨⟨c,⟨e,h,ς,fs⟩⟩,⟨⟨pp,⟨cs,lr⟩⟩,x⟩⟩ d _ hs stay call ret
  cases ς
  dsimp only [r2aSuspended,asm_mod,rec_mod,prepost_mod,rec_init] at hs
  obtain ⟨K,rr₁,rr,rfl,hins,rfl,hfs,rfl,rfl,hd,hx,rfl,⟨rr',he⟩,_⟩ := hs
  subst ins' fs
  cases (uPred_shrink_inj rec_to_asmUR).inj _ _ hx
  tstep_i
  intro pc code rs mem' hpc hi
  tstep_s
  refine ⟨EAJump rs mem',rfl,?_⟩
  tstep_s
  intro b h' ssz vs avs
  cases b
  case false =>
    rintro v av ⟨rfl,rfl⟩ old tail hcs hret r' hsat
    change cs = R2AI true (rs !!! Ident.ofString "PC") old :: tail at hcs
    subst cs
    tstep_s
    have hn : d ≠ 0 := fun he => by cases hd.mp he
    refine .inr ⟨v,h',(),decide_eq_true hn,rfl,?_⟩
    apply ret _ _ _ (o_le.refl _) hn
    · exact ⟨K,rr,rr,rfl,rfl,rfl,rfl,rfl,rfl,hd,rfl,rfl,⟨rr',he⟩,rfl,rfl,rfl⟩
    refine ⟨code,K,av,v,pc,old,ssz,rr,r',rfl,rfl,hpc,hi,?_,hret,rfl,rfl,rfl,?_,rfl,rfl,rfl,?_,rfl⟩
    · iSatMono hsat
      iintro ⟨hr,⟨⟨hm,hh,hv⟩,-⟩,hr'⟩
      icases bigSepL2_cons.mp $$ hv with ⟨hv,-⟩
      iframe
    · simp [hn]
    · simp only [hpc]
  intro f hargs hdom hret r' hsat
  obtain ⟨code',hcode⟩ := Option.isSome_iff_exists.mp (mem_dom_set.mp hdom)
  have hm : f ∈ (FiniteMap.dom_set fns : GSet Ident) := by
    iSatStart hsat
    rw [he.to_eq]
    iintro ⟨⟨-,ht,-⟩,⟨-,hf,-⟩,-⟩
    ihave %hm := f2i_fns_ins_wf_in_ins f2i _ _ f _ hw hdom $$ ht hf
    iSatStop
    exact hm
  obtain ⟨fn,hf⟩ := Option.isSome_iff_exists.mp (mem_dom_set.mp hm)
  tstep_s
  refine .inl ⟨f,fn,vs,h',(),hf,rfl,?_⟩
  tstep_s
  refine .inl ⟨fn,(),hf,?_,?_⟩
  · trivial
  intro hlen
  refine tsim_remember (r2aBody INV ins fns f2i) _ _ _ _ ?_ ?_ ?_
  case refine_2 => exact r2aBodyMono INV ins fns f2i
  · refine ⟨ReturnExtCtx (decide (d ≠ 0)) :: K,_,code',f,fn,vs,rr',ssz,r',rfl,rfl,
      hcode,hf,rfl,rfl,?_,rfl,rfl,map_scramble_eq _ _,hlen,rfl,rfl,?_⟩
    · iSatMono hsat
      rw [he.to_eq]
      iintro ⟨⟨hv,ht,hr⟩,⟨⟨hm,hh,hvs⟩,hf,-⟩,hr'⟩
      ihave ha := r2a_args_intro 0 vs avs rs hargs $$ hvs
      iframe
    iSatClear
    intro rs₂ mem₂ ssz₂ av v h₂ lr₂ rf₂ hpc₂ hs hregs hsc
    simp only [expr_fill_cons,expr_fill_item]
    tstep_s
    tstep_i
    intro pc₂ hpc'
    subst pc₂
    have hnone : ins !! (rs !!! Ident.ofString "R30") = none := by
      simpa [mem_dom_set] using hret
    rw [hpc₂,hnone]
    tstep_s
    refine ⟨rs₂,mem₂,ssz₂,[av],rs,cs,?_,hregs,hsc,rr,?_,rfl,rfl,?_⟩
    · simp only [hpc₂]
    · iSatMono hs
      rw [he.to_eq]
      iintro ⟨hm,hh,ht,hv,hi,hr,hr'⟩
      simp only [vals_of_event,heap_of_event,bigSepL2_cons.to_eq,bigSepL2_nil.to_eq]
      iframe
    apply stay _ _ _ (o_le.refl _)
    exact ⟨K,rr,rr,rfl,rfl,rfl,rfl,rfl,rfl,hd,rfl,rfl,⟨rr',he⟩,rfl,rfl,rfl⟩
  iSatClear
  rintro n' hn loop ⟨i₁,rs₁,mem₁,ins₁⟩ ⟨⟨c,⟨e,h₁,ς,fs⟩⟩,⟨⟨pp,⟨cs₁,lr₁⟩⟩,x⟩⟩ hb
  cases ς
  dsimp only [r2aBody] at hb
  obtain ⟨L,pc₁,code₁,g,fn₁,ws,r,sz,rf,rfl,hpc₁,hi₁,hf₁,hi',hf',hs,
    rfl,rfl,hsc,hl,rfl,rfl,hk⟩ := hb
  subst ins₁ fs
  let rc := iprop(r ∗ r2a_f2i_incl (<[g := pc₁]>∅) ∅ ∗ r2a_f2i_incl f2i (FiniteMap.dom_set ins))
  refine hfn n' code₁ rs₁ mem₁ L g fn₁ ws h₁ cs₁ pc₁ sz rf rc lr₁
    hpc₁ hi₁ hf₁ ?_ ?_ hl hsc ?_ ?_
  · iSatStart hs
    iintro ⟨-,-,ht,hf,-⟩
    ihave %he := r2a_f2i_incl_in_ins g pc₁ f2i _ (mem_dom_set.mpr (Option.isSome_of_eq_some hi₁)) $$ ht hf
    iSatStop
    exact he
  · iSatMono hs
    iintro ⟨hm,hh,#ht,hf,ha,hv,hr,hrf⟩
    unfold rc
    iframe hm hh hf ha hv hr hrf ht
  case refine_4 =>
    iSatClear
    intro rs₂ mem₂ sz₂ av v h₂ lr₂ rf₂ hpc₂ hs hregs hsc₂
    refine hk rs₂ mem₂ sz₂ av v h₂ lr₂ rf₂ hpc₂ ?_ hregs hsc₂
    iSatMono hs
    unfold rc
    iintro ⟨hm,hh,hv,hi,hrf,hr,-,ht⟩
    iframe
  iSatClear
  intro K' rs₂ mem₂ g' es vs₂ pc₂ sz₂ h₂ lr₂ rf₂ r₂ hall hpc₂ hs hr hsc₂ hk'
  have he : es = vs₂.map Val := by
    clear hs
    induction hall with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons,h,ih]
  subst es
  subst pc₂
  cases hc : ins !! (rs₂ !!! Ident.ofString "PC") with
  | some code₂ =>
    have hd : rs₂ !!! Ident.ofString "PC" ∈ (FiniteMap.dom_set ins : GSet Int) :=
      mem_dom_set.mpr (Option.isSome_of_eq_some hc)
    have hg : g' ∈ (FiniteMap.dom_set fns : GSet Ident) := by
      iSatStart hs
      iintro ⟨-,-,-,hf,ht,-⟩
      ihave %hg := f2i_fns_ins_wf_in_ins f2i _ _ g' _ hw hd $$ ht hf
      iSatStop
      exact hg
    obtain ⟨fn₂,hg'⟩ := Option.isSome_iff_exists.mp (mem_dom_set.mp hg)
    tstep_s
    refine .inl ⟨fn₂,(),hg',?_,?_⟩
    · trivial
    intro hlen₂
    apply loop _ _ _ (o_le.refl _)
    refine ⟨K' ++ L,_,code₂,g',fn₂,vs₂,r₂,sz₂,rf₂,rfl,rfl,hc,hg',rfl,rfl,?_,rfl,?_,hsc₂,hlen₂,rfl,rfl,?_⟩
    · iSatMono hs
      iintro ⟨hm,hh,ha,hf,ht,hv,hr,hr'⟩
      iframe
    · simp
    iSatClear
    intro rs₃ mem₃ sz₃ av v h₃ lr₃ rf₃ hpc₃ hs hregs hsc₃
    rw [expr_fill_app]
    refine hk' rs₃ sz₃ mem₃ av v h₃ rf₃ lr₃ hpc₃ ?_ hregs hsc₃
    iSatMono hs
    iintro ⟨hm,hh,-,hv,hi,hr,hrf⟩
    iframe
  | none =>
    have hd' : rs₂ !!! Ident.ofString "PC" ∉ (FiniteMap.dom_set ins : GSet Int) := by
      rw [mem_dom_set,hc]
      decide
    have hg : fns !! g' = none := by
      iSatStart hs
      iintro ⟨-,-,-,hf,ht,-⟩
      ihave %hg := f2i_fns_ins_wf_not_in_ins f2i _ _ g' _ hw hd' $$ ht hf
      iSatStop
      simpa [mem_dom_set] using hg
    tstep_i
    intro pc₂ he
    subst pc₂
    rw [hc]
    tstep_s
    refine .inr ⟨hg,?_⟩
    tstep_s
    iSatStart hs
    iintro ⟨hm,hh,ha,hf,ht,hi,hr,hrf⟩
    ihave ⟨%avs,%hp,hvs⟩ := r2a_args_elim 0 vs₂ rs₂ $$ ha
    iSatStop hs'
    let X := iprop(INV ∗ r2a_f2i_incl f2i (FiniteMap.dom_set ins) ∗ r₂)
    refine ⟨rs₂,mem₂,sz₂,avs,hp,hd',mem_dom_set.mpr hr,hsc₂,X,?_,rfl,rfl,?_⟩
    · iSatMono hs'
      simp only [X,vals_of_event,heap_of_event]
      iframe
    apply call _ _ _ (o_le.trans (o_le_S _) hn)
    · exact ⟨K' ++ L,iprop(INV ∗ r2a_f2i_incl f2i (FiniteMap.dom_set ins)),X,
        rfl,rfl,by simp,rfl,rfl,rfl,by simp,rfl,rfl,⟨r₂,.rfl⟩,trivial⟩
    iSatClear
    rintro ⟨i₃,rs₃,mem₃,ins₃⟩ ⟨⟨c₃,⟨e₃,h₃,ς₃,fs₃⟩⟩,⟨⟨pp₃,⟨cs₃,lr₃⟩⟩,x₃⟩⟩
      ⟨i₄,rs₄,mem₄,ins₄⟩ ⟨⟨c₄,⟨e₄,h₄,ς₄,fs₄⟩⟩,⟨⟨pp₄,⟨cs₄,lr₄⟩⟩,x₄⟩⟩ hsus hres
    cases ς₃
    cases ς₄
    dsimp only [r2aSuspended,ite_true,r2aResumed] at hsus hres
    obtain ⟨_,a,b,_,he₁,_,he₂,_,_,_,hx,hy,_,hwait,hstack,rfl⟩ := hsus
    obtain ⟨_,K₄,av,v,pc₄,old,sz₄,rr₄,rf₄,hz,rfl,hpc₄,_,hsat,hregs,rfl,he₃,rfl,hk₄,
      rfl,he₄,rfl,hstack',hlr₄⟩ := hres
    subst lr₄
    have hr₁ := (uPred_shrink_inj rec_to_asmUR).inj _ _ hx
    have hr₂ := (uPred_shrink_inj rec_to_asmUR).inj _ _ (hy.symm.trans hz)
    have he := hstack.symm.trans hstack'
    cases he
    have hK := (expr_fill_Waiting_inj _ _ _ _ (hk₄.symm.trans hwait)).1
    subst rr₄ a ins₃ ins₄ fs₃ fs₄ K₄
    rw [List.nil_append,expr_fill_app]
    refine hk' rs₄ sz₄ mem₄ av v h₄ rf₄ rs₄ hpc₄ ?_ hregs (map_scramble_eq _ _)
    iSatMono hsat
    unfold X
    iintro ⟨hm,hh,hv,⟨hi,-,hr⟩,hrf⟩
    iframe

end Simulation

end DimSum.Examples
