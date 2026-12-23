/-
DimSum, dimsum_examples/rec_to_asm_examples.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
import DimSum.Examples.Rec
import DimSum.Examples.Asm
public import DimSum.Examples.RecToAsm2

/-! The addition routine, its stack-using client and their combined refinement. -/

@[expose] public section

noncomputable section
namespace DimSum.Examples

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS
local stepindex Nat
attribute [local instance] default_rec_label_params
local bi (UPred rec_to_asmUR)
local prefix:max "ι" => Ident.ofString
universe s

@[rocq_alias dimsum.examples.rec_to_asm_examples.asm_add]
def asm_add : GMap Int asm_instr :=
  <[100 := [WriteReg ι"R0" (fun rs => rs !!! ι"R0" + rs !!! ι"R1"),
            WriteReg ι"PC" (fun rs => rs !!! ι"PC" + 1)] ]> (
  <[101 := [WriteReg ι"PC" (fun rs => rs !!! ι"R30")] ]>∅)

@[rocq_alias dimsum.examples.rec_to_asm_examples.rec_add]
def rec_add : FnDef :=
  ⟨[ι"a",ι"b"],[],[],BinOp (Var ι"a") AddOp (Var ι"b"),rfl⟩

@[rocq_alias dimsum.examples.rec_to_asm_examples.rec_add_prog]
def rec_add_prog : GMap Ident FnDef := <[ι"add" := rec_add]>∅

@[rocq_alias dimsum.examples.rec_to_asm_examples.asm_add_client]
def asm_add_client : GMap Int asm_instr :=
  <[200 := [WriteReg ι"R0" (fun _ => 1),
            WriteReg ι"PC" (fun rs => rs !!! ι"PC" + 1)] ]> (
  <[201 := [WriteReg ι"R1" (fun _ => 1),
            WriteReg ι"PC" (fun rs => rs !!! ι"PC" + 1)] ]> (
  <[202 := [WriteReg ι"SP" (fun rs => rs !!! ι"SP" - 1),
            WriteMem ι"R30" ι"SP" id,
            WriteReg ι"PC" (fun rs => rs !!! ι"PC" + 1)] ]> (
  <[203 := [WriteReg ι"R30" (fun rs => rs !!! ι"PC" + 1),
            WriteReg ι"PC" (fun _ => 100)] ]> (
  <[204 := [ReadMem ι"R30" ι"SP" id,
            WriteReg ι"SP" (fun rs => rs !!! ι"SP" + 1),
            WriteReg ι"PC" (fun rs => rs !!! ι"PC" + 1)] ]> (
  <[205 := [WriteReg ι"PC" (fun rs => rs !!! ι"R30")] ]>∅)))))

@[rocq_alias dimsum.examples.rec_to_asm_examples.rec_add_client]
def rec_add_client : FnDef :=
  ⟨[],[],[(ι"tmp",1)],LetE ι"_" (Store (Var ι"tmp") (Val (ValNum 1)))
     (LetE ι"v" (Load (Var ι"tmp"))
       (Call (Val (ValFn ι"add")) [Val (ValNum 1),Var ι"v"])),rfl⟩

@[rocq_alias dimsum.examples.rec_to_asm_examples.rec_add_client_prog]
def rec_add_client_prog : GMap Ident FnDef := <[ι"add_client" := rec_add_client]>∅

@[rocq_alias dimsum.examples.rec_to_asm_examples.full_asm_add]
def full_asm_add : GMap Int asm_instr := asm_add ∪ₘ asm_add_client

@[rocq_alias dimsum.examples.rec_to_asm_examples.full_rec_add_prog]
def full_rec_add_prog : GMap Ident FnDef := rec_add_prog ∪ₘ rec_add_client_prog

private theorem wfAdd : f2i_fns_ins_wf (<[ι"add" := 100]>∅)
    (FiniteMap.dom_set rec_add_prog) (FiniteMap.dom_set asm_add) := by
  constructor
  · intro f pc hf
    simp only [get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,_root_.or_false] at hf
    obtain ⟨rfl,rfl⟩ := hf
    simp [mem_dom_set,asm_add,rec_add_prog,get?_insert_eq]
  intro f hf
  simp [mem_dom_set,rec_add_prog,get?_insert_isSome,get?_empty] at hf
  subst f
  exact mem_dom_set.mpr (Option.isSome_of_eq_some (get?_insert_eq rfl))

@[rocq_alias dimsum.examples.rec_to_asm_examples.asm_add_refines_rec_add]
theorem asm_add_refines_rec_add :
    trefines (asm_mod.{s} asm_add)
      (rec_to_asm (FiniteMap.dom_set asm_add) (<[ι"add" := 100]>∅) ∅ ∅ (rec_mod rec_add_prog)) := by
  refine rec_to_asm_proof iprop(True) _ _ _ _ _ _ rfl ?_ ?_ ?_
  · exact wfAdd
  · intro mem sp ssz h
    iintro hm hh - - -
    imodintro
    iframe
  intro n i rs mem K f fn vs h cs pc ssz rf rc lr hpc hi hf ht hs hl hsc hcall hret
  simp only [get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,_root_.or_false] at ht
  obtain ⟨rfl,rfl⟩ := ht
  rw [rec_add_prog,get?_insert_eq rfl] at hf
  cases hf
  obtain _|⟨v₁,_|⟨v₂,_|⟨v₃,vs⟩⟩⟩ := vs <;> try cases hl
  iSatStart hs
  rw [(r2a_args_cons 0 _ _ _ ι"R0" rfl).to_eq,(r2a_args_cons 1 _ _ _ ι"R1" rfl).to_eq]
  iintro ⟨hm,hh,-,⟨hv₁,hv₂,-⟩,-,hr,hc⟩
  iSatStop hs'
  tstep_i
  intro p hp
  rw [hpc] at hp
  subst p
  rw [asm_add,get?_insert_eq rfl]
  tstep_i
  tstep_i
  simp (disch := decide) only [lookup_total_insert_ne,hpc,Int.reduceAdd]
  tstep_i
  intro p hp
  subst p
  simp (disch := decide) only [lookup_total_insert_eq,get?_insert_eq,get?_insert_ne]
  tstep_i
  tstep_s
  refine ⟨[],[],h,(),⟨rfl,rfl⟩,label_state_alloc_list_default [] [],?_⟩
  intro _
  simp (disch := decide) only [rec_add,List.nil_append,List.map_nil,List.zip_nil_left,
    subst_l,subst_static,subst,ite_eq_left,ite_eq_right,lookup_total_insert_ne,insert_insert_same]
  tstep_s
  rintro n₁ n₂ rfl rfl
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
  tstep_s
  rintro h' ⟨⟩ he _
  change h' = h at he
  subst h'
  iSatStart hs'
  simp only [r2a_val_rel]
  icases hv₁ with %he₁
  icases hv₂ with %he₂
  iSatStop hs''
  refine hret _ mem ssz (n₁ + n₂) _ h lr rf (lookup_total_insert_eq _ _ _) ?_ ?_ ?_
  · simp (disch := decide) only [lookup_total_insert_ne]
    iSatMono hs''
    iframe
    simp only [r2a_val_rel]
    ipureintro
    trivial
  · constructor
    · simp (disch := decide) only [lookup_total_insert_ne,lookup_total_insert_eq,he₁,he₂]
    simp (disch := decide) only [map_preserved_insert_r_not_in,map_preserved_eq']
  simpa (disch := decide) only [map_scramble_insert_r_in] using hsc

private theorem wfClient : f2i_fns_ins_wf (<[ι"add_client" := 200]>(<[ι"add" := 100]>∅))
    (FiniteMap.dom_set rec_add_client_prog) (FiniteMap.dom_set asm_add_client) := by
  constructor
  · intro f pc hf
    simp only [get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,_root_.or_false] at hf
    rcases hf with ⟨rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · simp [mem_dom_set,asm_add_client,rec_add_client_prog,get?_insert_eq]
    simp (disch := decide) only [mem_dom_set,asm_add_client,rec_add_client_prog,
      get?_insert_ne,get?_empty]
    exact Iff.rfl
  intro f hf
  simp [mem_dom_set,rec_add_client_prog,get?_insert_isSome,get?_empty] at hf
  subst f
  exact mem_dom_set.mpr (Option.isSome_of_eq_some (get?_insert_eq rfl))

@[rocq_alias dimsum.examples.rec_to_asm_examples.asm_add_client_refines_rec_add_client]
theorem asm_add_client_refines_rec_add_client :
    trefines (asm_mod.{s} asm_add_client)
      (rec_to_asm (FiniteMap.dom_set asm_add_client)
        (<[ι"add_client" := 200]>(<[ι"add" := 100]>∅)) ∅ ∅ (rec_mod rec_add_client_prog)) := by
  refine rec_to_asm_proof iprop(True) _ _ _ _ _ _ rfl ?_ ?_ ?_
  · exact wfClient
  · intro mem sp ssz h
    iintro hm hh - - -
    imodintro
    iframe
  intro n i rs mem K f fn vs h cs pc ssz rf rc lr hpc hi hf ht hs hl hsc hcall hret
  simp only [rec_add_client_prog,get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,_root_.or_false] at hf
  obtain ⟨rfl,rfl⟩ := hf
  rw [get?_insert_eq rfl] at ht
  cases ht
  cases vs <;> try cases hl
  iSatStart hs
  iintro ⟨hm,hh,#ht,-,-,hr,hc⟩
  iSatStop hs'
  tstep_i
  intro p hp
  rw [hpc] at hp
  subst p
  rw [asm_add_client,get?_insert_eq rfl]
  tstep_i
  tstep_i
  simp (disch := decide) only [lookup_total_insert_ne,hpc,Int.reduceAdd]
  tstep_i
  intro p hp
  subst p
  simp (disch := decide) only [lookup_total_insert_eq,get?_insert_eq,get?_insert_ne]
  tstep_i
  tstep_i
  simp (disch := decide) only [lookup_total_insert_ne,lookup_total_insert_eq,Int.reduceAdd]
  tstep_i
  intro p hp
  subst p
  simp (disch := decide) only [lookup_total_insert_eq,get?_insert_eq,get?_insert_ne]
  tstep_i
  simp (disch := decide) only [lookup_total_insert_ne]
  iSatStart hs'
  ihave %he := r2a_mem_exists 1 _ _ _ (by decide) $$ hm
  iSatStop hs''
  obtain ⟨mv,hmem⟩ := he
  tstep_i
  simp (disch := decide) only [lookup_total_insert_ne,lookup_total_insert_eq,id_eq]
  refine ⟨mv,hmem,?_⟩
  cases mv with
  | none => tstep_i
  | some v =>
    tstep_i
    simp (disch := decide) only [lookup_total_insert_ne,lookup_total_insert_eq,Int.reduceAdd]
    tstep_i
    intro p hp
    subst p
    simp (disch := decide) only [lookup_total_insert_eq,get?_insert_eq,get?_insert_ne]
    tstep_i
    tstep_i
    simp only [lookup_total_insert_eq,Int.reduceAdd]
    rw [← asm_add_client]
    let l := heap_fresh ∅ h
    tstep_s
    refine ⟨[l],[()],heap_alloc h l 1,(),⟨l,[],rfl,heap_fresh_is_fresh ∅ h,rfl,rfl⟩,
      label_state_alloc_list_default [1] [l],?_⟩
    intro _
    simp (disch := decide) only [rec_add_client,List.nil_append,List.map_nil,List.map_cons,
      List.zip_cons_cons,List.zip_nil_left,List.zipWith_cons_cons,List.zipWith_nil_left,
      subst_l,subst_static,subst,subst_mapArgs,ite_eq_left,ite_eq_right]
    tstep_s
    rintro l' ⟨⟩ he ha
    cases he
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    tstep_s
    simp (disch := decide) only [subst,subst_mapArgs,List.map_cons,List.map_nil,
      ite_eq_left,ite_eq_right,List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    tstep_s
    rintro l' ⟨⟩ v' he hv
    cases he
    simp only [heap_update,lookup_alter_eq,Option.map_eq_some_iff] at hv
    obtain ⟨_,_,rfl⟩ := hv
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    tstep_s
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item,
      subst,subst_mapArgs,List.map_nil,List.map_cons,ite_true]
    let X := iprop(((rs !!! ι"SP" - 1) ↦m (some (rs !!! ι"R30"))) ∗
      (l.1 ⤚h (FiniteMap.dom_set (zero_block 1))) ∗ (l ↦h (ValNum 1)) ∗
      r2a_f2i_incl (<[ι"add_client" := 200]>(<[ι"add" := 100]>∅)) (FiniteMap.dom_set asm_add_client) ∗ rc)
    refine hcall [FreeACtx [(l,1)]] _ _ ι"add" [Val (ValNum 1),Val (ValNum 1)] [ValNum 1,ValNum 1]
      100 (ssz - 1) _ lr rf X (.cons rfl (.cons rfl .nil)) (lookup_total_insert_eq _ _ _) ?_ ?_ ?_ ?_
    · simp (disch := decide) only [lookup_total_insert_ne,lookup_total_insert_eq]
      iSatMonoBupd hs''
      imod r2a_mem_alloc 1 _ _ _ v hmem (by decide) $$ hm with ⟨%_,hm,hu⟩
      simp only [r2a_mem_uninit,seqZ_cons _ 1 (by decide),seqZ_nil _ (1 - 1) (by decide),
        bigSepL_cons.to_eq]
      icases hu with ⟨⟨%old,ha⟩,-⟩
      imod r2a_mem_update (rs !!! ι"R30") _ _ _ _ _ $$ hm ha with ⟨hm,ha⟩
      imod r2a_heap_alloc h l 1 (heap_fresh_is_fresh ∅ h) $$ hh with ⟨hh,hb⟩
      simp only [heapUR_block,(big_sepM_kmap_intro (N := GMap Loc) (Prod.mk l.1) (zero_block 1) _).to_eq,
        (big_sepM_zero_block 1 _).to_eq,seqZ_cons _ 1 (by decide),seqZ_nil _ (1 - 1) (by decide),
        bigSepL_cons.to_eq]
      icases hb with ⟨hd,hl,-⟩
      have hl₀ : (l.1,(0 : Int)) = l := by
        exact Prod.ext rfl (heap_fresh_is_fresh ∅ h).2.1.symm
      rw [hl₀]
      imod r2a_heap_update _ l (ValNum 0) (ValNum 1) $$ hh hl with ⟨hh,hl⟩
      imodintro
      unfold X
      simp only [Int.toNat_one]
      iframe
      iframe ht
      isplit
      · rw [(r2a_args_cons 0 _ _ _ ι"R0" rfl).to_eq,(r2a_args_cons 1 _ _ _ ι"R1" rfl).to_eq,
          (r2a_args_nil _ _).to_eq]
        simp (disch := decide) only [r2a_val_rel,lookup_total_insert_eq,lookup_total_insert_ne]
        isplit
        · ipureintro
          trivial
        isplit
        · ipureintro
          trivial
        itrivial
      iapply r2a_f2i_incl_single _ _ _ _ _ $$ ht
      rw [get?_insert_ne (by decide),get?_insert_eq rfl]
    · simp (disch := decide) only [lookup_total_insert_ne,lookup_total_insert_eq,asm_add_client,get?_insert_ne,get?_insert_eq]
      rfl
    · simpa (disch := decide) only [map_scramble_insert_r_in] using hsc
    clear hs''
    intro rs' sz' mem' av val h' rf' lr' hpc' hs hregs hsc'
    simp (disch := decide) only [lookup_total_insert_ne,lookup_total_insert_eq] at hpc'
    obtain ⟨hr₀,hpres⟩ := hregs
    simp (disch := decide) only [map_preserved_insert_l_not_in,map_preserved_insert_l_in] at hpres
    obtain ⟨hsp,hpres⟩ := hpres
    tstep_i
    intro p hp
    subst p
    simp (disch := decide) only [hpc',asm_add_client,get?_insert_eq,get?_insert_ne]
    iSatStart hs
    unfold X
    iintro ⟨hm,hh,#hv,-,hr,ha,hd,hl,-,hc⟩
    ihave %he := r2a_mem_lookup _ _ _ _ _ $$ hm ha
    iSatStop hs'
    tstep_i
    refine ⟨some (rs !!! ι"R30"),?_,?_⟩
    · simpa only [id_eq,hsp] using he
    tstep_i
    tstep_i
    simp (disch := decide) only [lookup_total_insert_ne,hsp,hpc',Int.sub_add_cancel,Int.reduceAdd]
    tstep_i
    intro p hp
    subst p
    simp (disch := decide) only [lookup_total_insert_eq,get?_insert_eq,get?_insert_ne]
    simp only [expr_fill_cons,expr_fill_item,expr_fill_nil]
    tstep_s
    rintro h'' ⟨⟩ ⟨hb,_,he⟩ _
    change h'' = heap_free h' l at he
    subst h''
    tstep_i
    simp (disch := decide) only [lookup_total_insert_ne,lookup_total_insert_eq,insert_insert_same,List.nil_append]
    refine hret _ mem' (sz' + 1) av val _ lr' rf' (lookup_total_insert_eq _ _ _) ?_ ?_ ?_
    · simp (disch := decide) only [lookup_total_insert_ne,lookup_total_insert_eq]
      iSatMonoBupd hs'
      rw [hsp]
      imod r2a_mem_delete 1 _ _ _ (by decide) $$ hm [ha] with hm
      · simp only [r2a_mem_uninit,seqZ_cons _ 1 (by decide),seqZ_nil _ (1 - 1) (by decide),
          bigSepL_cons.to_eq,bigSepL_nil.to_eq]
        isplitl [ha]
        · iexists rs !!! ι"R30"
          iexact ha
        itrivial
      imod r2a_heap_free h' l (<[0 := ValNum 1]>∅) hb $$ hh [hd hl] with hh
      · unfold heapUR_block
        isplitl [hd]
        · have heq : (FiniteMap.dom_set (zero_block 1) : GSet Int) =
              FiniteMap.dom_set (<[0 := ValNum 1]>∅ : GMap Int RecVal) := by
            apply LawfulSet.ext
            intro i
            simp only [zero_block_lookup_is_Some,mem_dom_set,get?_insert_isSome,get?_empty,
              Option.isSome_none, Bool.false_eq_true,_root_.and_false,_root_.or_false]
            constructor <;> intro hi <;> omega
          rw [heq]
          iexact hd
        rw [(big_sepM_kmap_intro (N := GMap Loc) (Prod.mk l.1) _ _).to_eq]
        iapply (bigSepM_insert (get?_empty 0)).mpr
        isplitl [hl]
        · rw [show (l.1,(0 : Int)) = l from Prod.ext rfl (heap_fresh_is_fresh ∅ h).2.1.symm]
          iexact hl
        iapply bigSepM_empty.mpr
        itrivial
      simp only [Int.sub_add_cancel,Int.toNat_one]
      imodintro
      iframe
      iframe hv
    · exact ⟨by simp (disch := decide) only [lookup_total_insert_ne,hr₀],
        by simpa (disch := decide) only [map_preserved_insert_r_not_in,map_preserved_insert_r_in,
          _root_.true_and] using hpres⟩
    simpa (disch := decide) only [map_scramble_insert_r_in] using hsc'

@[rocq_alias dimsum.examples.rec_to_asm_examples.full_add_stack]
theorem full_add_stack :
    trefines (asm_mod.{s} full_asm_add)
      (rec_to_asm (LawfulSet.ofList [100,101,200,201,202,203,204,205])
        (<[ι"add_client" := 200]>(<[ι"add" := 100]>∅)) ∅ ∅ (rec_mod full_rec_add_prog)) := by
  have hd : asm_add ##ₘ asm_add_client := by
    unfold asm_add
    refine disjoint_insert_left ?_ (disjoint_insert_left ?_ (disjoint_empty_left _)) <;>
      simp (disch := decide) only [asm_add_client,get?_insert_ne,get?_empty]
  have hf : rec_add_prog ##ₘ rec_add_client_prog := by
    unfold rec_add_prog
    refine disjoint_insert_left ?_ (disjoint_empty_left _)
    rw [rec_add_client_prog,get?_insert_ne (by decide),get?_empty]
  refine trefines.trans (asm_syn_link_refines_link asm_add asm_add_client hd) ?_
  refine trefines.trans (asm_link_trefines _ _ _ _ _ _ asm_add_refines_rec_add
    asm_add_client_refines_rec_add_client) ?_
  refine trefines.trans (rec_to_asm_combine _ _ _ _ _ _ _ _ _ _ _ _
    (fun i h => hd i ⟨mem_dom_set.mp h.1,mem_dom_set.mp h.2⟩)
    (fun i h => hf i ⟨mem_dom_set.mp h.1,mem_dom_set.mp h.2⟩)
    (disjoint_empty_left _) (disjoint_empty_left _) wfAdd wfClient ?_ ?_ ?_) ?_
  · intro f
    by_cases h : ι"add" = f
    · subst f
      rw [get?_insert_eq rfl,get?_insert_ne (by decide),get?_insert_eq rfl]
    rw [get?_insert_ne h,get?_empty]
    trivial
  · intro f i ht
    simp only [get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,_root_.or_false] at ht
    obtain ⟨rfl,rfl⟩ := ht
    exact .inr (by rw [get?_insert_ne (by decide),get?_insert_eq rfl])
  · intro f i ht
    simp only [get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,_root_.or_false] at ht
    rcases ht with ⟨rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · left
      simp (disch := decide) only [mem_dom_set,asm_add,get?_insert_ne,get?_empty,
        Option.isSome_none,Bool.false_eq_true,not_false_eq_true]
    exact .inr (get?_insert_eq rfl)
  refine trefines.trans (rec_to_asm_trefines _ _ _ _ _ _
    (rec_link_refines_syn_link _ _ hf)) ?_
  have he : (FiniteMap.dom_set asm_add : GSet Int) ∪ FiniteMap.dom_set asm_add_client =
      LawfulSet.ofList [100,101,200,201,202,203,204,205] := by
    apply LawfulSet.ext
    intro i
    simp only [mem_union,mem_dom_set,← LawfulSet.mem_ofList,List.mem_cons,List.not_mem_nil,
      asm_add,asm_add_client,get?_insert_isSome,get?_empty,Option.isSome_none,Bool.false_eq_true]
    grind
  rw [map_empty_union,map_empty_union,he]
  apply trefines.refl

end DimSum.Examples
