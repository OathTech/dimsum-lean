/-
DimSum, dimsum_examples/int_ptr_cast.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
public import DimSum.ITreeMod
import DimSum.Examples.Rec
import DimSum.Examples.Asm
import DimSum.Examples.RecToAsm2
public import DimSum.Examples.Compiler.Compiler

/-! Integer and pointer casts with angelic choice over previously exposed provenances. -/

@[expose] public section

noncomputable section
namespace DimSum.Examples

namespace IntPtrCast
open DimSum.ITree
open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS
local stepindex Nat
local prefix:max "ι" => Ident.ofString
local notation "Regs" => GMap Ident Int
local notation "Mem" => GMap Int (Option Int)
universe s
attribute [local instance] default_rec_label_params
local bi (UPred rec_to_asmUR)
local notation "PC" => ι"PC"
local notation "SP" => ι"SP"
local notation "LR" => ι"R30"
local notation "R0" => ι"R0"
local notation "R8" => ι"R8"
local notation "MAIN" => ι"main"
local notation "I2P" => ι"cast_int_to_ptr"
local notation "P2I" => ι"cast_ptr_to_int"
local notation "EXIT" => ι"exit"
local notation "Bases" => GMap Prov Int
local notation "Res" => UPred rec_to_asmUR
local notation "Dom" => (fun m : GMap Int asm_instr => (FiniteMap.dom_set m : GSet Int))

@[rocq_alias dimsum.examples.int_ptr_cast.int_to_ptr_asm]
def int_to_ptr_asm : GMap Int asm_instr :=
  <[400 := [WriteReg PC (fun rs => rs !!! LR)] ]> (
  <[401 := [WriteReg PC (fun rs => rs !!! LR)] ]>∅)

@[rocq_alias dimsum.examples.int_ptr_cast.int_to_ptr_fns]
def int_to_ptr_fns : GSet Ident := {I2P,P2I}

@[rocq_alias dimsum.examples.int_ptr_cast.int_to_ptr_f2i]
def int_to_ptr_f2i : Regs := <[I2P := 400]>(<[P2I := 401]>∅)

@[rocq_alias dimsum.examples.int_ptr_cast.int_to_ptr_spec]
def int_to_ptr_spec : itree (moduleE rec_event Bases) void :=
  ITree.forever (
    ITree.bind (demonic ((Ident × List RecVal) × HeapState)) fun x =>
    ITree.bind (visible (Incoming,ERCall x.1.1 x.1.2 x.2 ())) fun _ =>
    if x.1.1 = I2P then
      ITree.bind (angelic Int) fun z =>
      ITree.bind (assume (x.1.2 = [ValNum z])) fun _ =>
      ITree.bind (angelic Loc) fun l =>
      ITree.bind (get_state (S := Bases)) fun ps =>
      ITree.bind (assume (ps !! l.1 = some (z - l.2))) fun _ =>
      visible (Outgoing,ERReturn (ValLoc l ()) x.2 ())
    else if x.1.1 = P2I then
      ITree.bind (angelic Loc) fun l =>
      ITree.bind (assume (x.1.2 = [ValLoc l ()])) fun _ =>
      ITree.bind (demonic Int) fun z =>
      ITree.bind (get_state (S := Bases)) fun ps =>
      let ps' := <[l.1 := (ps !! l.1).getD z]>ps
      ITree.bind (set_state ps') fun _ =>
      visible (Outgoing,ERReturn (ValNum (ps' !!! l.1 + l.2)) x.2 ())
    else NB)

private theorem read_same {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {r : K} {rs : GMap K Int} {v : Int} : (<[r := v]>rs) !!! r = v :=
  lookup_total_correct _ _ _ (get?_insert_eq rfl)

private theorem read_ne {r j : Ident} {rs : Regs} {v : Int} (h : r ≠ j) :
    (<[r := v]>rs) !!! j = rs !!! j := by
  unfold getD
  rw [get?_insert_ne h]

private abbrev casts := rec_to_asm_trans (Dom int_to_ptr_asm) int_to_ptr_f2i
  (itree_trans rec_event Bases)

private abbrev inv_res (ps : Bases) : Res :=
  iprop(r2a_f2i_incl int_to_ptr_f2i (Dom int_to_ptr_asm) ∗ [∗map] p ↦ z ∈ ps, r2a_shared p z)

private def cast_inv (_ : Ordinal.{1}) (a : AsmState.{1}) (x : casts.m_state) : Prop :=
  let ((sf,(t,ps)),((pp,sr),P)) := x
  ∃ b rP, P = uPred_shrink rP ∧ t ⊒ ↓ᵢ(Tau_maybe b int_to_ptr_spec) ∧
    a.asm_cur_instr = AWaiting ∧ a.asm_instrs = int_to_ptr_asm ∧ sr.r2a_calls = [] ∧
    sf = SMFilter ∧ pp = PPOutside ∧ (rP ⊢ inv_res ps)

@[rocq_alias dimsum.examples.int_ptr_cast.int_to_ptr_asm_refines_spec]
theorem int_to_ptr_asm_refines_spec :
    trefines (asm_mod.{1} int_to_ptr_asm)
      (rec_to_asm (Dom int_to_ptr_asm) int_to_ptr_f2i ∅ ∅ (itree_mod int_to_ptr_spec ∅)) := by
  apply tsim_implies_trefines
  intro n
  refine tsim_remember cast_inv _ _ _ _ ?_ (fun _ _ _ _ _ h => h) ?_
  · refine ⟨false,_,rfl,Std.Refl.refl _,rfl,rfl,rfl,rfl,rfl,?_⟩
    unfold inv_res
    rw [bigSepM_empty.to_eq]
    iintro ⟨-,-,ht⟩
    iframe
    rw [bigSepM_empty.to_eq]
    itrivial
  rintro k _ loop ⟨_,_,_,_⟩ ⟨⟨_,t,ps⟩,⟨_,⟨cs,lr⟩⟩,P⟩ ⟨b,rP,rfl,ht,rfl,rfl,rfl,rfl,rfl,hP⟩
  tstep_i
  intro pc i rs m he hi
  subst pc
  tstep_s
  refine ⟨_,rfl,?_⟩
  tstep_i
  intro a ha
  subst a
  rw [hi]
  tstep_s
  intro ret h sz vs avs
  cases ret
  case false =>
    rintro v av _ old tail heq
    cases heq
  intro f ha hi' hl extra hs
  unfold int_to_ptr_spec at ht
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_s
  clear_itree
  tstep_s
  clear_itree
  tstep_s
  refine ⟨((f,vs),h),?_⟩
  clear_itree
  tstep_s
  refine ⟨rfl,?_⟩
  clear_itree

  have hf : int_to_ptr_f2i !! f = some (rs !!! PC) := by
    iSatStart hs
    iintro ⟨hr,⟨-,#hc,-⟩,-⟩
    ihave ⟨#ht,-⟩ := hP $$ hr
    ihave %hf := r2a_f2i_incl_in_ins _ _ _ _ hi' $$ ht hc
    iSatStop
    exact hf
  have hlr : int_to_ptr_asm !! (rs !!! LR) = none := by
    simpa [mem_dom_set] using hl
  simp only [int_to_ptr_f2i,get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,
    _root_.or_false] at hf
  rcases hf with ⟨rfl,hpc⟩ | ⟨_,rfl,hpc⟩
  · rw [int_to_ptr_asm,← hpc,get?_insert_eq rfl] at hi
    cases hi
    tstep_i
    simp (config := { decide := true }) only [ite_true] at *
    tstep_s
    intro z
    clear_itree
    tstep_s
    intro hv
    subst vs
    clear_itree
    tstep_s
    intro l
    clear_itree
    tstep_s
    clear_itree
    tstep_s
    intro hp
    clear_itree

    iSatStart hs
    iintro ⟨hr,⟨⟨hm,hh,hv⟩,-⟩,he⟩
    ihave ⟨ht,#hps⟩ := hP $$ hr
    ihave hv := r2a_args_intro 0 _ _ _ ha $$ hv
    rw [(r2a_args_cons 0 _ _ _ R0 rfl).to_eq,(r2a_args_nil _ _).to_eq,r2a_val_rel]
    icases hv with ⟨%hr,-⟩
    ihave #hloc := bigSepM_lookup hp $$ hps
    iSatStop hs'
    tstep_i
    intro a he
    subst a
    rw [read_same,hlr]
    tstep_s
    clear_itree
    tstep_s

    refine ⟨<[PC := rs !!! LR]>rs,m,sz,[z],rs,[],?_,?_,?_,inv_res ps,?_,rfl,rfl,?_⟩
    · rw [read_same]
    · exact ⟨(read_ne (by decide : PC ≠ R0)).trans hr,by
        rw [map_preserved_insert_r_not_in _ _ _ _ _ (by decide)]
        exact map_preserved_eq _ _⟩
    · rw [map_scramble_insert_r_in _ _ _ _ _ (by decide)]
      exact map_scramble_eq _ _
    · simp only [read_ne (by decide : PC ≠ SP),heap_of_event,vals_of_event,bigSepL2_cons.to_eq,
        bigSepL2_nil.to_eq,r2a_val_rel,inv_res]
      iSatMono hs'
      iframe
      iframe hps
      isplitl
      · iexists z - l.2
        iframe hloc
        ipureintro
        omega
      itrivial
    apply loop k _ _ (Std.Refl.refl _)
    exact ⟨true,_,rfl,by assumption,rfl,rfl,rfl,rfl,rfl,.rfl⟩
  · rw [int_to_ptr_asm,← hpc,get?_insert_ne (by decide),get?_insert_eq rfl] at hi
    cases hi
    tstep_i
    simp (config := { decide := true }) only [ite_true,ite_false] at *
    tstep_s
    intro l
    clear_itree
    tstep_s
    intro hv
    subst vs
    clear_itree
    iSatStart hs
    iintro ⟨hr,⟨⟨hm,hh,hv⟩,-⟩,he⟩
    ihave ⟨ht,#hps⟩ := hP $$ hr
    ihave hv := r2a_args_intro 0 _ _ _ ha $$ hv
    rw [(r2a_args_cons 0 _ _ _ R0 rfl).to_eq,(r2a_args_nil _ _).to_eq,r2a_val_rel]
    icases hv with ⟨⟨%z,%hr,#hz⟩,-⟩
    ihave %heq : ⌜z = (ps !! l.1).getD z⌝ $$ [hps hz]
    · cases hp : ps !! l.1 with
      | none => ipureintro; rfl
      | some z' =>
        ihave hbase := bigSepM_lookup hp $$ hps
        ihave %h := r2a_shared_agree l.1 z' z $$ hbase hz
        ipureintro
        exact h.symm
    iSatStop hs'
    tstep_s
    refine ⟨z,?_⟩
    clear_itree
    tstep_s
    clear_itree
    tstep_s
    clear_itree
    tstep_s
    clear_itree
    tstep_i
    intro a he
    subst a
    rw [read_same,hlr]
    tstep_s

    refine ⟨<[PC := rs !!! LR]>rs,m,sz,[z + l.2],rs,[],?_,?_,?_,
      inv_res (<[l.1 := z]>ps),?_,rfl,rfl,?_⟩
    · rw [read_same]
    · exact ⟨(read_ne (by decide : PC ≠ R0)).trans hr,by
        rw [map_preserved_insert_r_not_in _ _ _ _ _ (by decide)]
        exact map_preserved_eq _ _⟩
    · rw [map_scramble_insert_r_in _ _ _ _ _ (by decide)]
      exact map_scramble_eq _ _
    · simp only [read_ne (by decide : PC ≠ SP),heap_of_event,vals_of_event,bigSepL2_cons.to_eq,
        bigSepL2_nil.to_eq,r2a_val_rel,inv_res,read_same,← heq]
      iSatMono hs'
      iframe
      isplitl
      · iapply bigSepM_insert_elim $$ hz hps
      ipureintro
      trivial
    apply loop k _ _ (Std.Refl.refl _)
    refine ⟨true,_,rfl,by assumption,rfl,rfl,rfl,rfl,rfl,?_⟩
    simp only [← heq]
    exact .rfl

local notation "FnDom" => (fun m : GMap Ident FnDef => (FiniteMap.dom_set m : GSet Ident))

-- The binding for z' is dead in the pinned Rec code. The second cast reads z.
@[rocq_alias dimsum.examples.int_ptr_cast.main_rec]
def main_rec : FnDef :=
  ⟨[],[],[(ι"l",1)],
    LetE ι"_" (Store (Var ι"l") (Val (ValNum 1)))
    (LetE ι"z" (Call (Val (ValFn P2I)) [Var ι"l"])
    (LetE ι"z'" (BinOp (BinOp (Var ι"z") AddOp (Val (ValNum (-1)))) AddOp (Val (ValNum 1)))
    (LetE ι"l'" (Call (Val (ValFn I2P)) [Var ι"z"])
      (Call (Val (ValFn EXIT)) [Load (Var ι"l'")])))),rfl⟩

@[rocq_alias dimsum.examples.int_ptr_cast.main_rec_prog]
def main_rec_prog : GMap Ident FnDef := <[MAIN := main_rec]>∅

@[rocq_alias dimsum.examples.int_ptr_cast.main_spec]
def main_spec : itree (moduleE rec_event Unit) void :=
  ITree.bind (demonic ((Ident × List RecVal) × HeapState)) fun x =>
  ITree.bind (visible (Incoming,ERCall x.1.1 x.1.2 x.2 ())) fun _ =>
  ITree.bind (assume (x.1.1 = MAIN)) fun _ =>
  ITree.bind (assume (x.1.2 = [])) fun _ =>
  ITree.bind (demonic HeapState) fun h' =>
  ITree.bind (visible (Outgoing,ERCall EXIT [ValNum 1] h' ())) fun _ => UB

local macro "simpl_rec" : tactic =>
  `(tactic| simp (config := { decide := true }) only [expr_fill_cons,expr_fill_nil,expr_fill_item,
    List.map_nil,List.map_cons,List.zip_nil_left,List.zip_cons_cons,List.zipWith,subst_static,subst_l,subst,subst_mapArgs,
    List.nil_append,List.cons_append,ite_true,ite_false,option_trace,Bool.true_or,Int.reduceAdd])

local macro "external_call" : tactic =>
  `(tactic| (
    tstep_i
    refine ⟨?_,?_⟩
    · intro fn s hf
      simp (disch := decide) only [main_rec_prog,get?_insert_ne,get?_empty] at hf
      contradiction
    intro _
    rintro p s e ok ⟨he,hk,hp,hs,_⟩ _
    subst e ok s
    simp (config := { decide := true }) only [int_to_ptr_fns,main_rec_prog,ite_true,ite_false] at hp
    subst p
    simp only [link_to_case,ite_true]))

local macro "cast_return" : tactic =>
  `(tactic| (
    rintro p s e ok ⟨he,hk,hp,_⟩ _
    subst e ok
    cases hp
    clear_itree
    simp only [link_to_case,ite_true,read_same,get?_empty,Option.getD_none]
    simpl_rec
    tstep_i
    refine ⟨(fun _ _ _ _ _ _ he => by cases he),?_⟩
    intro v h s _ he
    cases he
    simpl_rec
    tstep_i
    simpl_rec))

@[rocq_alias dimsum.examples.int_ptr_cast.main_int_to_ptr_refines_spec]
theorem main_int_to_ptr_refines_spec :
    trefines (rec_link (FnDom main_rec_prog) int_to_ptr_fns
      (rec_mod.{1} main_rec_prog) (itree_mod int_to_ptr_spec ∅)) (itree_mod main_spec ()) := by
  apply tsim_implies_trefines
  intro n
  change (((MLFRun none,[]),rec_init main_rec_prog),(↓ᵢint_to_ptr_spec,∅))
    ⪯{rec_link_trans (FnDom main_rec_prog) int_to_ptr_fns rec_trans (itree_trans rec_event Bases),
        itree_trans rec_event Unit,n,false} (↓ᵢmain_spec,())
  unfold main_spec
  tstep_i
  rintro e p s e' ok ⟨he,rfl,hr⟩
  subst e'
  cases e with
  | ERReturn => cases hr.1
  | ERCall f vs h st =>
    cases st
    obtain ⟨hd,rfl,_⟩ := hr
    tstep_s
    refine ⟨((f,vs),h),?_⟩
    clear_itree
    tstep_s
    refine ⟨rfl,?_⟩
    clear_itree
    tstep_s
    intro hf
    clear_itree
    tstep_s
    intro hv
    clear_itree
    change f = MAIN at hf
    change vs = [] at hv
    subst f vs
    rw [ite_eq_left (show MAIN ∈ FnDom main_rec_prog by
      rw [mem_dom_set,main_rec_prog,get?_insert_eq rfl]
      rfl)] at hd
    cases hd
    simp only [link_to_case,ite_true,rec_init,Bool.true_or]
    tstep_i
    refine ⟨?_,fun _ _ _ h => by cases h⟩
    intro f fn vs h' s _ he
    cases he
    simpl_rec
    tstep_i
    refine ⟨?_,fun hn => by rw [main_rec_prog,get?_insert_eq rfl] at hn; contradiction⟩
    rintro fn ⟨⟩ hf _
    rw [main_rec_prog,get?_insert_eq rfl] at hf
    cases hf
    refine ⟨rfl,?_⟩
    unfold main_rec
    simpl_rec
    tstep_i
    rintro ls is h' ⟨⟩ ha hl
    rw [label_state_alloc_list_default_inv _ _ _ _ _ hl (heap_alloc_list_length _ _ _ _ ha)]
    obtain ⟨l,_,rfl,hf,rfl,rfl⟩ := ha
    refine ⟨by simp,?_⟩
    simpl_rec
    tstep_i
    refine ⟨heap_alive_alloc _ _ _ _ rfl (by have := hf.2.1; omega),?_⟩
    simpl_rec
    tstep_i
    simpl_rec
    external_call
    unfold int_to_ptr_spec
    tstep_i
    clear_itree
    tstep_i
    rintro ⟨⟨f,vs⟩,h'⟩
    clear_itree
    tstep_i
    intro he
    cases he
    clear_itree
    simp (config := { decide := true }) only [ite_true,ite_false] at *
    tstep_i
    refine ⟨l,?_⟩
    clear_itree
    tstep_i
    refine ⟨rfl,?_⟩
    clear_itree
    tstep_i
    intro z
    clear_itree
    tstep_i
    clear_itree
    tstep_i
    clear_itree
    tstep_i

    cast_return
    tstep_i
    simpl_rec
    tstep_i
    simpl_rec
    tstep_i
    simpl_rec
    rw [show [Val (ValNum (z + l.2))] = [ValNum (z + l.2)].map Val from rfl]
    external_call
    tstep_i
    clear_itree
    tstep_i
    clear_itree
    tstep_i
    rintro ⟨⟨f,vs⟩,h'⟩
    clear_itree
    tstep_i
    intro he
    cases he
    clear_itree
    simp (config := { decide := true }) only [ite_true] at *
    tstep_i
    refine ⟨z + l.2,?_⟩
    clear_itree
    tstep_i
    refine ⟨rfl,?_⟩
    clear_itree
    tstep_i
    refine ⟨l,?_⟩
    clear_itree
    tstep_i
    clear_itree
    tstep_i
    refine ⟨?_,?_⟩
    · rw [get?_insert_eq rfl]
      simp
    clear_itree
    tstep_i
    cast_return
    tstep_i

    refine ⟨ValNum 1,?_,?_⟩
    · simp only [heap_update,heap_alloc]
      rw [lookup_alter_eq,heap_alloc_h_lookup _ _ _ _ rfl (by have := hf.2.1; omega)]
      rfl
    simpl_rec
    external_call
    tstep_s
    refine ⟨heap_update (heap_alloc h l 1) l (ValNum 1),?_⟩
    clear_itree
    tstep_s
    refine ⟨rfl,?_⟩
    clear_itree
    tstep_s

@[rocq_alias dimsum.examples.int_ptr_cast.main_f2i]
def main_f2i : Regs := <[MAIN := 200]>(<[EXIT := 100]>int_to_ptr_f2i)

theorem main_ok : (match compile main_f2i 100 main_rec with
    | CSuccess _ => True | CError _ => False) := by
  unfold compile
  cbv

abbrev main_code := r2a_compile main_f2i 100 main_rec main_ok

@[rocq_alias dimsum.examples.int_ptr_cast.main_asm]
def main_asm : GMap Int asm_instr := deep_to_asm_instrs 200 main_code

@[rocq_alias dimsum.examples.int_ptr_cast.main_asm_dom]
def main_asm_dom : GSet Int := locked (Dom main_asm)

private theorem main_success :
    compile main_f2i 100 main_rec = CSuccess main_code := r2a_compile_success _ _ _ main_ok

private theorem compiled_length (l : List DeepAsmInstr)
    (h : compile main_f2i 100 main_rec = CSuccess l) : l.length = 81 := by
  unfold compile at h
  cbv at h
  cases h
  rfl

private theorem main_length : main_code.length = 81 := compiled_length _ main_success

private theorem main_range (a : Int) : (main_asm !! a).isSome ↔ 200 ≤ a ∧ a < 281 := by
  rw [main_asm,deep_to_asm_instrs_is_Some,main_length]
  exact Iff.rfl

private theorem table_entry (f : Ident) (a : Int) (h : main_f2i !! f = some a) :
    f = MAIN ∧ a = 200 ∨ f = EXIT ∧ a = 100 ∨ f = I2P ∧ a = 400 ∨ f = P2I ∧ a = 401 := by
  simp only [main_f2i,int_to_ptr_f2i,get?_insert_some_iff,get?_empty,reduceCtorEq,
    _root_.and_false,_root_.or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨_,⟨rfl,rfl⟩ | ⟨_,⟨rfl,rfl⟩ | ⟨_,rfl,rfl⟩⟩⟩ <;> simp

private theorem main_table : map_Forall (fun f i => main_asm !! i = none ↔ f ≠ MAIN) main_f2i := by
  intro f i h
  rw [← Option.not_isSome_iff_eq_none,main_range]
  rcases table_entry f i h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

@[rocq_alias dimsum.examples.int_ptr_cast.main_asm_refines_rec]
theorem main_asm_refines_rec :
    trefines (asm_mod.{s} main_asm) (rec_to_asm (Dom main_asm) main_f2i ∅ ∅ (rec_mod main_rec_prog)) := by
  refine compile_correct 100 _ _ _ main_code _ 200 _ _ main_success
    rfl (get?_insert_eq rfl) main_table ?_ rfl rfl
  simp [main_rec]

@[rocq_alias dimsum.examples.int_ptr_cast.__NR_EXIT]
def NR_EXIT : Int := 93

@[rocq_alias dimsum.examples.int_ptr_cast.exit_asm]
def exit_asm : GMap Int asm_instr :=
  <[100 := [WriteReg R8 (fun _ => NR_EXIT),WriteReg PC (fun rs => rs !!! PC + 1)] ]> (
  <[101 := [Syscall,WriteReg PC (fun rs => rs !!! PC + 1)] ]> (
  <[102 := [WriteReg PC (fun rs => rs !!! PC)] ]>∅))

@[rocq_alias dimsum.examples.int_ptr_cast.exit_spec]
def exit_spec : itree (moduleE asm_event Unit) void :=
  ITree.bind (demonic (Regs × Mem)) fun x =>
  ITree.bind (visible (Incoming,EAJump x.1 x.2)) fun _ =>
  ITree.bind (assume (x.1 !!! PC = 100)) fun _ =>
  ITree.bind (demonic (List Int)) fun args =>
  ITree.bind (DimSum.assert (args.length = syscall_arg_regs.length)) fun _ =>
  ITree.bind (DimSum.assert (args[0]? = some (x.1 !!! R0))) fun _ =>
  ITree.bind (DimSum.assert (args[8]? = some NR_EXIT)) fun _ =>
  ITree.bind (visible (Outgoing,EASyscallCall args x.2)) fun _ =>
  ITree.bind (demonic (Int × Mem)) fun y =>
  ITree.bind (visible (Incoming,EASyscallRet y.1 y.2)) fun _ => NB

private def spin (_ : Ordinal.{1}) (a : AsmState.{1}) (_ : ITreeState asm_event Unit) :=
  a.asm_cur_instr = ARunning [] ∧ a.asm_regs !!! PC = 102 ∧ a.asm_instrs = exit_asm

@[rocq_alias dimsum.examples.int_ptr_cast.exit_asm_refines_spec]
theorem exit_asm_refines_spec :
    trefines (asm_mod.{1} exit_asm) (itree_mod exit_spec ()) := by
  apply tsim_implies_trefines
  intro n
  change asm_init exit_asm ⪯{asm_trans,itree_trans asm_event Unit,n,false} (↓ᵢexit_spec,())
  unfold exit_spec asm_init
  tstep_i
  rintro pc i rs m rfl hi
  tstep_s
  refine ⟨(rs,m),?_⟩
  clear_itree
  tstep_s
  refine ⟨rfl,?_⟩
  clear_itree
  tstep_i
  rintro pc rfl
  rw [hi]
  tstep_s
  intro hp
  clear_itree
  change rs !!! PC = 100 at hp
  rw [exit_asm,hp,get?_insert_eq rfl] at hi
  cases hi
  tstep_i
  tstep_i
  tstep_i
  rintro pc rfl
  simp (disch := decide) only [read_same,read_ne,hp,Int.reduceAdd]
  rw [exit_asm,get?_insert_ne (by decide),get?_insert_eq rfl]
  tstep_i
  tstep_s
  refine ⟨extract_syscall_args (<[PC := 101]>(<[R8 := NR_EXIT]>rs)),?_⟩
  clear_itree
  tstep_s
  refine ⟨List.length_map ..,?_⟩
  clear_itree
  tstep_s
  refine ⟨?_,?_⟩
  · change some ((<[PC := 101]>(<[R8 := NR_EXIT]>rs)) !!! R0) = _
    simp (disch := decide) only [read_ne]
  clear_itree
  tstep_s
  refine ⟨?_,?_⟩
  · change some ((<[PC := 101]>(<[R8 := NR_EXIT]>rs)) !!! R8) = _
    simp (disch := decide) only [read_ne,read_same]
  clear_itree
  tstep_s
  refine ⟨rfl,?_⟩
  clear_itree
  tstep_i
  intro ret m'
  tstep_s
  refine ⟨(ret,m'),?_⟩
  clear_itree
  tstep_s
  refine ⟨rfl,?_⟩
  clear_itree
  tstep_i
  refine tsim_remember spin _ _ _ _ ?_ (fun _ _ _ _ _ h => h) ?_
  · refine ⟨rfl,?_,rfl⟩
    simp (disch := decide) only [read_same,read_ne,Int.reduceAdd]
  rintro j _ loop ⟨_,rs',_,_⟩ y ⟨rfl,hpc,rfl⟩
  tstep_i
  rintro a rfl
  rw [hpc,exit_asm,get?_insert_ne (by decide),get?_insert_ne (by decide),get?_insert_eq rfl]
  tstep_i
  apply loop j _ _ (Std.Refl.refl _)
  exact ⟨rfl,read_same.trans hpc,rfl⟩

local notation "Ins" => (main_asm_dom ∪ Dom int_to_ptr_asm)
local notation "AT" => itree_trans asm_event Unit

@[rocq_alias dimsum.examples.int_ptr_cast.top_level_spec]
def top_level_spec : itree (moduleE asm_event Unit) void :=
  ITree.bind (demonic (Regs × Mem)) fun x =>
  ITree.bind (visible (Incoming,EAJump x.1 x.2)) fun _ =>
  ITree.bind (assume (x.1 !!! PC = 200)) fun _ =>
  ITree.bind (assume (x.1 !!! LR ∉ Ins)) fun _ =>
  ITree.bind (assume (∃ sz, r2a_mem_stack_mem (x.1 !!! SP) sz ⊆ x.2)) fun _ =>
  ITree.bind (demonic (List Int)) fun args =>
  ITree.bind (demonic Mem) fun m =>
  ITree.bind (DimSum.assert (args.length = syscall_arg_regs.length)) fun _ =>
  ITree.bind (DimSum.assert (args[0]? = some 1)) fun _ =>
  ITree.bind (DimSum.assert (args[8]? = some NR_EXIT)) fun _ =>
  ITree.bind (visible (Outgoing,EASyscallCall args m)) fun _ =>
  ITree.bind (demonic (Int × Mem)) fun y =>
  ITree.bind (visible (Incoming,EASyscallRet y.1 y.2)) fun _ => NB

private abbrev initial : Res :=
  iprop(r2a_mem_map ∅ ∗ ([∗map] p ↦ b ∈ (∅ : GMap Prov (GMap Int RecVal)), p ↦∗h b) ∗
    r2a_f2i_incl main_f2i Ins)

private abbrev linked := asm_link_trans Ins (Dom exit_asm)
  (rec_to_asm_trans Ins main_f2i (itree_trans rec_event Unit)) AT

private theorem in_main : (200 : Int) ∈ Ins := by
  apply LawfulSet.mem_union.mpr
  left
  rw [main_asm_dom,← lock,mem_dom_set,main_range]
  decide

private theorem in_exit : (100 : Int) ∈ Dom exit_asm := by
  rw [mem_dom_set,exit_asm,get?_insert_eq rfl]
  rfl

@[rocq_alias dimsum.examples.int_ptr_cast.top_level_refines_spec]
theorem top_level_refines_spec :
    trefines (asm_link Ins (Dom exit_asm)
        (rec_to_asm Ins main_f2i ∅ ∅ (itree_mod main_spec ())) (itree_mod exit_spec ()))
      (itree_mod top_level_spec ()) := by
  apply tsim_implies_trefines
  intro n
  change (((MLFRun none,none),((SMFilter,(↓ᵢmain_spec,())),
    ((PPOutside,R2A [] ∅),uPred_shrink initial))),(↓ᵢexit_spec,()))
    ⪯{linked,AT,n,false} (↓ᵢtop_level_spec,())
  unfold main_spec exit_spec top_level_spec
  tstep_i
  rintro e p s e' ok ⟨he',rfl,hs⟩
  subst e'
  cases e with
  | EASyscallCall => exact False.elim (hs.2.2.2 rfl)
  | EASyscallRet => cases hs.1
  | EAJump rs m =>
    obtain ⟨_,rfl,he,_⟩ := hs
    tstep_s
    refine ⟨(rs,m),?_⟩
    clear_itree
    tstep_s
    refine ⟨rfl,?_⟩
    clear_itree
    tstep_s
    intro hp
    clear_itree
    tstep_s
    intro hl
    clear_itree
    tstep_s
    rintro ⟨sz,hmem⟩
    clear_itree
    change rs !!! PC = 200 at hp
    have hpc : rs !!! PC ∈ Ins := hp.symm ▸ in_main
    rw [ite_eq_left hpc] at he
    cases he
    simp only [link_to_case,ite_true]
    tstep_i
    rintro e he
    cases he
    tstep_i
    refine ⟨true,∅,sz,[],[],MAIN,?_,hpc,hl,r2a_f2i_full main_f2i,?_,?_⟩
    · simp [r2a_args_pure]
    · refine satisfiable_mono _ _ (r2a_res_init m ∅ main_f2i) ?_
      unfold initial r2a_mem_inv r2a_mem_map
      rw [h_blocks_empty,bigSepM_empty.to_eq,bigSepM_empty.to_eq,bigSepL2_nil.to_eq]
      iintro ⟨hm,hb,hh,-,#ht⟩
      ihave hs := bigSepM_subseteq hmem $$ hb
      ihave hs := r2a_mem_stack_init _ _ $$ hs
      have hf : main_f2i !! MAIN = some (rs !!! PC) := by rw [hp,main_f2i,get?_insert_eq rfl]
      ihave hc := r2a_f2i_full_to_singleton _ _ _ hf $$ ht
      ihave hi := r2a_f2i_incl_from_full main_f2i main_f2i Ins (fun _ _ h => h)
        (fun _ _ _ h => h) $$ ht
      iframe
      iframe hc hi ht
    tstep_i
    rintro ⟨⟨f,vs⟩,h⟩
    clear_itree
    tstep_i
    intro he
    cases he
    clear_itree
    tstep_i
    refine ⟨rfl,?_⟩
    clear_itree
    tstep_i
    refine ⟨rfl,?_⟩
    clear_itree
    tstep_i
    intro h'
    clear_itree
    tstep_i
    clear_itree
    tstep_i
    intro _ rs' m' sz' avs ha hi _ _ rest hs
    iSatStart hs
    iintro ⟨-,⟨⟨-,-,hv⟩,#hc,-⟩,#ht⟩
    ihave %he := r2a_f2i_full_singleton _ _ _ _ $$ ht hc
    rw [main_f2i,get?_insert_ne (by decide),get?_insert_eq rfl] at he
    have hpc := (Option.some.inj he).symm
    iSatStop hs
    rintro side s e ok ⟨he,rfl,_,rfl,hside,_⟩ _
    subst e
    rw [ite_eq_right hi,hpc,ite_eq_left in_exit] at hside
    subst side
    simp only [link_to_case,ite_true]
    tstep_i

    rintro ⟨x,y⟩
    clear_itree
    tstep_i
    intro he
    cases he
    clear_itree
    tstep_i
    refine ⟨hpc,?_⟩
    clear_itree
    tstep_i
    intro args
    clear_itree
    tstep_i
    intro hlen
    clear_itree
    tstep_i
    intro hzero
    clear_itree
    tstep_i
    intro heighth
    clear_itree
    tstep_i
    rintro side s e ok ⟨he,rfl,_,rfl,rfl,_⟩ _
    subst e
    clear_itree
    tstep_s
    refine ⟨args,?_⟩
    clear_itree
    tstep_s
    refine ⟨m',?_⟩
    clear_itree
    tstep_s
    refine ⟨hlen,?_⟩
    clear_itree
    tstep_s
    refine ⟨?_,?_⟩
    · iSatStart hs
      ihave hv := r2a_args_intro 0 _ _ _ ha $$ hv
      simp only [vals_of_event,(r2a_args_cons 0 _ _ _ R0 rfl).to_eq,r2a_val_rel]
      icases hv with ⟨%hv,-⟩
      iSatStop
      exact hv ▸ hzero
    clear_itree
    tstep_s
    refine ⟨heighth,?_⟩
    clear_itree
    tstep_s
    refine ⟨rfl,?_⟩
    clear_itree
    simp only [link_to_case,ite_true]
    tstep_i
    rintro e side s e' ok ⟨he,rfl,hs'⟩
    subst e'
    cases e with
    | EAJump => cases hs'.1
    | EASyscallCall => cases hs'.1
    | EASyscallRet ret mem =>
      obtain ⟨he,rfl,_,_⟩ := hs'
      cases he
      simp only [link_to_case,ite_true]
      tstep_s
      refine ⟨(ret,mem),?_⟩
      clear_itree
      tstep_s
      refine ⟨rfl,?_⟩
      clear_itree
      tstep_i
      rintro ⟨x,y⟩
      clear_itree
      tstep_i
      intro he
      cases he
      clear_itree
      tstep_i

private theorem cast_range (a : Int) : (int_to_ptr_asm !! a).isSome ↔ a = 400 ∨ a = 401 := by
  rw [int_to_ptr_asm,get?_insert,get?_insert,get?_empty]
  repeat' split
  all_goals simp; omega

private theorem exit_range (a : Int) : (exit_asm !! a).isSome ↔ a = 100 ∨ a = 101 ∨ a = 102 := by
  rw [exit_asm,get?_insert,get?_insert,get?_insert,get?_empty]
  repeat' split
  all_goals simp; omega

private theorem main_fns (f : Ident) : f ∈ FnDom main_rec_prog ↔ f = MAIN := by
  rw [mem_dom_set,main_rec_prog,get?_insert,get?_empty]
  split <;> simp_all [eq_comm]

private theorem cast_entry (f : Ident) (a : Int) (h : int_to_ptr_f2i !! f = some a) :
    f = I2P ∧ a = 400 ∨ f = P2I ∧ a = 401 := by
  simp only [int_to_ptr_f2i,get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,
    _root_.or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> simp

private theorem cast_in_main (f : Ident) (a : Int) (h : int_to_ptr_f2i !! f = some a) :
    main_f2i !! f = some a := by
  rcases cast_entry f a h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rw [main_f2i,get?_insert_ne (by decide),get?_insert_ne (by decide),h]

private theorem table_union : main_f2i ∪ₘ int_to_ptr_f2i = main_f2i := by
  apply equiv_iff_eq.mp
  intro f
  rw [lookup_union]
  cases h : int_to_ptr_f2i !! f with
  | none => cases main_f2i !! f <;> rfl
  | some v => rw [cast_in_main f v h]; rfl

private theorem code_disjoint : main_asm ##ₘ int_to_ptr_asm := by
  intro a
  rw [main_range,cast_range]
  omega

private theorem exit_disjoint : (main_asm ∪ₘ int_to_ptr_asm) ##ₘ exit_asm := by
  intro a
  rw [lookup_union_is_Some,main_range,cast_range,exit_range]
  omega

private theorem cast_wf : f2i_fns_ins_wf int_to_ptr_f2i int_to_ptr_fns (Dom int_to_ptr_asm) := by
  constructor
  · intro f a h
    rw [mem_dom_set,cast_range]
    rcases cast_entry f a h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · intro f hf
    change f ∈ Std.ExtTreeSet.insert ({P2I} : GSet Ident) I2P at hf
    rw [Std.ExtTreeSet.mem_insert,Std.compare_eq_iff_eq,mem_singleton] at hf
    rcases hf with rfl | rfl <;> decide

private theorem main_wf : f2i_fns_ins_wf main_f2i (FnDom main_rec_prog) (Dom main_asm) := by
  constructor
  · intro f a h
    rw [main_fns,mem_dom_set]
    simpa only [← Option.not_isSome_iff_eq_none,Ne,Classical.not_not] using
      not_congr (main_table _ _ h)
  · intro f hf
    obtain rfl := (main_fns _).mp hf
    rw [mem_dom_set,main_f2i,get?_insert_eq rfl]
    rfl

private theorem empty_regions {I A M} [LawfulPartialMap M I] :
    (∅ : M A) ##ₘ ∅ := by
  intro k
  simp [get?_empty]

@[rocq_alias dimsum.examples.int_ptr_cast.complete_refinement]
theorem complete_refinement :
    trefines (asm_mod.{1} (main_asm ∪ₘ int_to_ptr_asm ∪ₘ exit_asm))
      (itree_mod top_level_spec ()) := by
  refine trefines.trans (asm_syn_link_refines_link _ _ exit_disjoint) ?_
  refine trefines.trans (asm_link_trefines _
    (rec_to_asm (Dom main_asm ∪ Dom int_to_ptr_asm) main_f2i ∅ ∅ (itree_mod main_spec ()))
    _ _ _ _ ?_ exit_asm_refines_spec) ?_
  · refine trefines.trans (asm_syn_link_refines_link _ _ code_disjoint) ?_
    refine trefines.trans (asm_link_trefines _ _ _ _ _ _
      main_asm_refines_rec int_to_ptr_asm_refines_spec) ?_
    refine trefines.trans (rec_to_asm_combine _ _ (FnDom main_rec_prog) int_to_ptr_fns
      _ _ _ _ _ _ (rec_mod main_rec_prog) (itree_mod int_to_ptr_spec ∅)
      ?_ ?_ empty_regions empty_regions main_wf cast_wf ?_ ?_ (fun f a h => .inr (cast_in_main f a h))) ?_
    · rintro a ⟨hm,hc⟩
      exact code_disjoint a ⟨mem_dom_set.mp hm,mem_dom_set.mp hc⟩
    · rintro f ⟨hm,hc⟩
      obtain rfl := (main_fns _).mp hm
      exact (by decide : MAIN ∉ int_to_ptr_fns) hc
    · apply map_agree_spec.mpr
      intro f a b ha hb
      exact Option.some.inj (ha.symm.trans (cast_in_main _ _ hb))
    · intro f a h
      rw [mem_dom_set,cast_range]
      rcases table_entry f a h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    rw [map_empty_union,map_empty_union,table_union]
    exact rec_to_asm_trefines _ _ _ _ _ _ main_int_to_ptr_refines_spec
  rw [dom_union_L]
  have ht := top_level_refines_spec
  rw [main_asm_dom,← lock] at ht
  exact ht

end IntPtrCast

end DimSum.Examples
