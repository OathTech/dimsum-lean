/-
DimSum, dimsum_examples/memmove.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Stdpp.Array
public import DimSum.ProofTechniques
import DimSum.SpecMod
import DimSum.Examples.Rec
import DimSum.Examples.Asm
import DimSum.Examples.RecToAsm2
public import DimSum.Examples.Print
import DimSum.Examples.PrintProofs
public import DimSum.Examples.Compiler.Compiler

/-! An assembly comparison, directional copying and the overlapping-copy client. -/

@[expose] public section

noncomputable section
namespace DimSum.Examples

namespace Memmove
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
local notation "PRINT" => ι"print"
local notation "MOVE" => ι"memmove"
local notation "COPY" => ι"memcpy"
local notation "LOCLE" => ι"locle"
local notation "R1" => ι"R1"
local notation "Bases" => GMap Prov Int
local notation "Res" => UPred rec_to_asmUR
local notation "Dom" => (fun m : GMap Int asm_instr => (FiniteMap.dom_set m : GSet Int))
local notation "FnDom" => (fun m : GMap Ident FnDef => (FiniteMap.dom_set m : GSet Ident))

@[rocq_alias dimsum.examples.memmove.locle_addr]
def locle_addr : Int := 400

@[rocq_alias dimsum.examples.memmove.locle_asm]
def locle_asm : GMap Int asm_instr := deep_to_asm_instrs locle_addr [Asle R0 R0 R1,Aret]

@[rocq_alias dimsum.examples.memmove.locle_fns]
def locle_fns : GSet Ident := {LOCLE}

@[rocq_alias dimsum.examples.memmove.locle_f2i]
def locle_f2i : Regs := <[LOCLE := locle_addr]>∅

@[rocq_alias dimsum.examples.memmove.locle_spec_strong]
def locle_spec_strong : spec rec_event Bases void :=
  Spec.forever (
    Spec.bind (TReceive (fun x : (Ident × List RecVal) × HeapState =>
      (Incoming,ERCall x.1.1 x.1.2 x.2 ()))) fun x =>
    Spec.bind (TAssume (x.1.1 = LOCLE)) fun _ =>
    Spec.bind (TAll Loc) fun l₁ =>
    Spec.bind (TAll Loc) fun l₂ =>
    Spec.bind (TAssume (x.1.2 = [ValLoc l₁ (),ValLoc l₂ ()])) fun _ =>
    Spec.bind TGet fun ps =>
    Spec.bind (TExist Int) fun z₁ =>
    Spec.bind (TAssert (z₁ = (ps !! l₁.1).getD z₁)) fun _ =>
    Spec.bind (TPut (<[l₁.1 := z₁]>ps)) fun _ =>
    Spec.bind TGet fun ps =>
    Spec.bind (TExist Int) fun z₂ =>
    Spec.bind (TAssert (z₂ = (ps !! l₂.1).getD z₂)) fun _ =>
    Spec.bind (TPut (<[l₂.1 := z₂]>ps)) fun _ =>
    TVis (Outgoing,ERReturn (ValBool (decide (z₁ + l₁.2 ≤ z₂ + l₂.2))) x.2 ()))

private theorem read_same {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {r : K} {rs : GMap K Int} {v : Int} : (<[r := v]>rs) !!! r = v :=
  lookup_total_correct _ _ _ (get?_insert_eq rfl)

private theorem read_ne {r j : Ident} {rs : Regs} {v : Int} (h : r ≠ j) :
    (<[r := v]>rs) !!! j = rs !!! j := by
  unfold getD
  rw [get?_insert_ne h]

private abbrev compare_trans := rec_to_asm_trans (Dom locle_asm) locle_f2i
  (spec_trans rec_event Bases)

private abbrev inv_res (ps : Bases) : Res :=
  iprop(r2a_f2i_incl locle_f2i (Dom locle_asm) ∗ [∗map] p ↦ z ∈ ps, r2a_shared p z)

private def compare_inv (_ : Ordinal.{1}) (a : AsmState.{1}) (x : compare_trans.m_state) : Prop :=
  let ((sf,(t,ps)),((pp,sr),P)) := x
  ∃ rP, P = uPred_shrink rP ∧ t ≈ locle_spec_strong ∧
    a.asm_cur_instr = AWaiting ∧ a.asm_instrs = locle_asm ∧ sr.r2a_calls = [] ∧
    sf = SMFilter ∧ pp = PPOutside ∧ (rP ⊢ inv_res ps)

@[rocq_alias dimsum.examples.memmove.locle_asm_refines_spec_strong]
theorem locle_asm_refines_spec_strong :
    trefines (asm_mod.{1} locle_asm)
      (rec_to_asm (Dom locle_asm) locle_f2i ∅ ∅ (spec_mod locle_spec_strong ∅)) := by
  apply tsim_implies_trefines
  intro n
  refine tsim_remember compare_inv _ _ _ _ ?_ (fun _ _ _ _ _ h => h) ?_
  · refine ⟨_,rfl,spec_equiv_equiv.refl _,rfl,rfl,rfl,rfl,rfl,?_⟩
    unfold inv_res
    rw [bigSepM_empty.to_eq]
    iintro ⟨-,-,ht⟩
    iframe
    rw [bigSepM_empty.to_eq]
    itrivial
  rintro k _ loop ⟨_,_,_,_⟩ ⟨⟨_,t,ps⟩,⟨_,⟨cs,lr⟩⟩,P⟩ ⟨rP,rfl,ht,rfl,rfl,rfl,rfl,rfl,hP⟩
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
  unfold locle_spec_strong TReceive at ht
  haveI : SpecEq t _ := ⟨ht⟩
  tstep_s
  clear_spec
  tstep_s
  refine ⟨((f,vs),h),?_⟩
  clear_spec
  tstep_s
  refine ⟨rfl,?_⟩
  clear_spec
  tstep_s
  intro hf
  clear_spec
  change f = LOCLE at hf
  subst f
  have hp : locle_f2i !! LOCLE = some (rs !!! PC) := by
    iSatStart hs
    iintro ⟨hr,⟨-,#hc,-⟩,-⟩
    ihave ⟨#ht,-⟩ := hP $$ hr
    ihave %hf := r2a_f2i_incl_in_ins _ _ _ _ hi' $$ ht hc
    iSatStop
    exact hf
  rw [locle_f2i,get?_insert_eq rfl] at hp
  have hpc := (Option.some.inj hp).symm
  have hlr : locle_asm !! (rs !!! LR) = none := by
    simpa [mem_dom_set] using hl
  rw [hpc,locle_asm,deep_to_asm_instrs_lookup_nat 0 _ _ _ (by omega)] at hi
  simp only [List.getElem?_cons_zero,Option.map_some,deep_to_asm_instr] at hi
  cases hi
  tstep_i
  tstep_i
  tstep_i
  rintro p rfl
  simp (disch := decide) only [read_same,read_ne,hpc,op_lookup]
  rw [locle_asm,deep_to_asm_instrs_lookup_nat 1 _ _ _ (by omega)]
  simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,deep_to_asm_instr]
  tstep_i
  tstep_s
  intro l₁
  clear_spec
  tstep_s
  intro l₂
  clear_spec
  tstep_s
  intro hv
  subst vs
  clear_spec
  iSatStart hs
  iintro ⟨hr,⟨⟨hm,hh,hv⟩,-⟩,he⟩
  ihave ⟨ht,#hps⟩ := hP $$ hr
  ihave hv := r2a_args_intro 0 _ _ _ ha $$ hv
  rw [(r2a_args_cons 0 _ _ _ R0 rfl).to_eq,(r2a_args_cons 1 _ _ _ R1 rfl).to_eq]
  simp only [r2a_val_rel]
  icases hv with ⟨⟨%z₁,%hr₁,#hz₁⟩,⟨%z₂,%hr₂,#hz₂⟩,-⟩
  iSatStop hs'
  tstep_s
  clear_spec
  tstep_s
  refine ⟨z₁,?_⟩
  clear_spec
  tstep_s
  refine ⟨?_,?_⟩
  · iSatStart hs'
    ihave %heq := r2a_shared_agree_big _ _ _ $$ hps hz₁
    iSatStop
    exact heq
  clear_spec
  tstep_s
  clear_spec
  iSatStart hs'
  ihave #hps' : ([∗map] p ↦ z ∈ <[l₁.1 := z₁]>ps, r2a_shared p z) $$ []
  · iapply bigSepM_insert_elim $$ hz₁ hps
  iSatStop hs''
  tstep_s
  clear_spec
  tstep_s
  refine ⟨z₂,?_⟩
  clear_spec
  tstep_s
  refine ⟨?_,?_⟩
  · iSatStart hs''
    ihave %heq := r2a_shared_agree_big _ _ _ $$ hps' hz₂
    iSatStop
    exact heq
  clear_spec
  tstep_s
  clear_spec
  tstep_i
  rintro p rfl
  simp (disch := decide) only [read_same,read_ne,insert_insert_same]
  unfold locle_asm at hlr
  simp only [hlr,hr₁,hr₂]
  tstep_s
  clear_spec
  tstep_s

  let b := decide (z₁ + l₁.2 ≤ z₂ + l₂.2)
  refine ⟨<[PC := rs !!! LR]>(<[R0 := bool_to_Z b]>rs),m,sz,[bool_to_Z b],rs,[],?_,?_,?_,
    inv_res (<[l₂.1 := z₂]>(<[l₁.1 := z₁]>ps)),?_,rfl,rfl,?_⟩
  · rw [read_same]
  · constructor
    · rw [read_ne (by decide : PC ≠ R0),read_same]
      rfl
    rw [map_preserved_insert_r_not_in _ _ _ _ _ (by decide),
      map_preserved_insert_r_not_in _ _ _ _ _ (by decide)]
    exact map_preserved_eq _ _
  · rw [map_scramble_insert_r_in _ _ _ _ _ (by decide),
      map_scramble_insert_r_in _ _ _ _ _ (by decide)]
    exact map_scramble_eq _ _
  · simp only [read_ne (by decide : PC ≠ SP),read_ne (by decide : R0 ≠ SP),
      heap_of_event,vals_of_event,bigSepL2_cons.to_eq,bigSepL2_nil.to_eq,r2a_val_rel,inv_res]
    iSatMono hs''
    iframe
    isplitl
    · iapply bigSepM_insert_elim $$ hz₂ hps'
    ipureintro
    trivial
  apply loop k _ _ (Std.Refl.refl _)
  exact ⟨_,rfl,by assumption,rfl,rfl,rfl,rfl,rfl,.rfl⟩

@[rocq_alias dimsum.examples.memmove.locle_spec]
def locle_spec : spec rec_event Unit void :=
  Spec.forever (
    Spec.bind (TReceive (fun x : (Ident × List RecVal) × HeapState =>
      (Incoming,ERCall x.1.1 x.1.2 x.2 ()))) fun x =>
    Spec.bind (TAssume (x.1.1 = LOCLE)) fun _ =>
    Spec.bind (TAll Loc) fun l₁ =>
    Spec.bind (TAll Loc) fun l₂ =>
    Spec.bind (TAssume (x.1.2 = [ValLoc l₁ (),ValLoc l₂ ()])) fun _ =>
    Spec.bind (TExist Bool) fun b =>
    Spec.bind (TAssert (l₁.1 = l₂.1 → b = decide (l₁.2 ≤ l₂.2))) fun _ =>
    TVis (Outgoing,ERReturn (ValBool b) x.2 ()))

private def hide_bases (_ : Ordinal.{1}) (x : SpecState rec_event Bases)
    (y : SpecState rec_event Unit) := x.1 ≈ locle_spec_strong ∧ y.1 ≈ locle_spec

@[rocq_alias dimsum.examples.memmove.locle_spec_strong_refines_spec]
theorem locle_spec_strong_refines_spec :
    trefines (spec_mod locle_spec_strong ∅) (spec_mod locle_spec ()) := by
  apply tsim_implies_trefines
  intro n
  change (locle_spec_strong,∅) ⪯{spec_trans rec_event Bases,spec_trans rec_event Unit,n,false}
    (locle_spec,())
  refine tsim_remember hide_bases _ _ _ _ ⟨spec_equiv_equiv.refl _,spec_equiv_equiv.refl _⟩
    (fun _ _ _ _ _ h => h) ?_
  rintro k _ loop ⟨t,ps⟩ ⟨u,_⟩ ⟨ht,hu⟩
  apply (tsim_spec_l_proper rec_event Bases (spec_trans rec_event Unit) k false
    (σ := (t,ps)) (τ := (locle_spec_strong,ps)) ⟨ht,rfl⟩ rfl rfl).mpr
  apply (tsim_spec_r_proper rec_event Unit (spec_trans rec_event Bases) k false rfl rfl
    (σ := (u,())) (τ := (locle_spec,())) ⟨hu,rfl⟩).mpr
  unfold locle_spec_strong locle_spec TReceive
  tstep_i
  clear_spec
  tstep_s
  clear_spec
  tstep_i
  rintro ⟨⟨f,vs⟩,h⟩
  clear_spec
  tstep_i
  clear_spec
  tstep_s
  refine ⟨((f,vs),h),?_⟩
  clear_spec
  tstep_s
  refine ⟨rfl,?_⟩
  clear_spec
  tstep_s
  intro hf
  clear_spec
  tstep_s
  intro l₁
  clear_spec
  tstep_s
  intro l₂
  clear_spec
  tstep_s
  intro hv
  clear_spec
  tstep_i
  refine ⟨hf,?_⟩
  clear_spec
  tstep_i
  refine ⟨l₁,?_⟩
  clear_spec
  tstep_i
  refine ⟨l₂,?_⟩
  clear_spec
  tstep_i
  refine ⟨hv,?_⟩
  clear_spec
  tstep_i
  clear_spec
  tstep_i
  intro z₁
  clear_spec
  tstep_i
  intro _
  clear_spec
  tstep_i
  clear_spec
  tstep_i
  clear_spec
  tstep_i
  intro z₂
  clear_spec
  tstep_i
  intro hz
  clear_spec
  tstep_i
  clear_spec
  tstep_i
  clear_spec
  tstep_s
  refine ⟨decide (z₁ + l₁.2 ≤ z₂ + l₂.2),?_⟩
  clear_spec
  tstep_s
  refine ⟨?_,?_⟩
  · intro he
    change z₂ = ((<[l₁.1 := z₁]>ps) !! l₂.1).getD z₂ at hz
    rw [get?_insert_eq he] at hz
    change z₂ = z₁ at hz
    subst z₂
    simp
  clear_spec
  tstep_s
  refine ⟨rfl,?_⟩
  clear_spec
  apply loop k _ _ (Std.Refl.refl _)
  exact ⟨spec_equiv_equiv.refl _,spec_equiv_equiv.refl _⟩

@[rocq_alias dimsum.examples.memmove.locle_asm_refines_spec]
theorem locle_asm_refines_spec :
    trefines (asm_mod.{1} locle_asm) (rec_to_asm (Dom locle_asm) locle_f2i ∅ ∅ (spec_mod locle_spec ())) := by
  exact trefines.trans locle_asm_refines_spec_strong
    (rec_to_asm_trefines _ _ _ _ _ _ locle_spec_strong_refines_spec)

@[rocq_alias dimsum.examples.memmove.memmove_rec]
def memmove_rec : FnDef :=
  ⟨[ι"d",ι"s",ι"n"],[],[],
    If (Call (Val (ValFn LOCLE)) [Var ι"d",Var ι"s"])
      (Call (Val (ValFn COPY)) [Var ι"d",Var ι"s",Var ι"n",Val (ValNum 1)])
      (Call (Val (ValFn COPY)) [
        BinOp (Var ι"d") OffsetOp (BinOp (Var ι"n") AddOp (Val (ValNum (-1)))),
        BinOp (Var ι"s") OffsetOp (BinOp (Var ι"n") AddOp (Val (ValNum (-1)))),
        Var ι"n",Val (ValNum (-1))]),rfl⟩

@[rocq_alias dimsum.examples.memmove.memmove_prog]
def memmove_prog : GMap Ident FnDef := <[MOVE := memmove_rec]>∅

@[rocq_alias dimsum.examples.memmove.memcpy_rec]
def memcpy_rec : FnDef :=
  ⟨[ι"d",ι"s",ι"n",ι"o"],[],[],
    If (BinOp (Val (ValNum 0)) LtOp (Var ι"n"))
      (LetE ι"_" (Store (Var ι"d") (Load (Var ι"s")))
        (Call (Val (ValFn COPY)) [
          BinOp (Var ι"d") OffsetOp (Var ι"o"),
          BinOp (Var ι"s") OffsetOp (Var ι"o"),
          BinOp (Var ι"n") AddOp (Val (ValNum (-1))),Var ι"o"]))
      (Val (ValNum 0)),rfl⟩

@[rocq_alias dimsum.examples.memmove.memcpy_prog]
def memcpy_prog : GMap Ident FnDef := <[COPY := memcpy_rec]>∅

@[rocq_alias dimsum.examples.memmove.main_addr]
def main_addr : Int := 50

@[rocq_alias dimsum.examples.memmove.main_rec]
def main_rec : FnDef :=
  ⟨[],[],[(ι"x",3)],
    LetE ι"_" (Store (BinOp (Var ι"x") OffsetOp (Val (ValNum 0))) (Val (ValNum 1)))
    (LetE ι"_" (Store (BinOp (Var ι"x") OffsetOp (Val (ValNum 1))) (Val (ValNum 2)))
    (LetE ι"_" (Call (Val (ValFn MOVE))
      [BinOp (Var ι"x") OffsetOp (Val (ValNum 1)),
       BinOp (Var ι"x") OffsetOp (Val (ValNum 0)),Val (ValNum 2)])
    (LetE ι"_" (Call (Val (ValFn PRINT)) [Load (BinOp (Var ι"x") OffsetOp (Val (ValNum 1)))])
    (LetE ι"_" (Call (Val (ValFn PRINT)) [Load (BinOp (Var ι"x") OffsetOp (Val (ValNum 2)))])
      (Val (ValNum 0)))))),rfl⟩

@[rocq_alias dimsum.examples.memmove.main_prog]
def main_prog : GMap Ident FnDef := <[MAIN := main_rec]>∅

@[rocq_alias dimsum.examples.memmove.main_f2i]
def main_f2i : Regs :=
  <[MAIN := main_addr]>(<[MOVE := 200]>(<[COPY := 300]>(<[PRINT := print_addr]>locle_f2i)))

-- Reduce one saved-register allocation before unfolding the recursive monadic bind.
-- This keeps evaluation of the two longer allocation runs within Lean's default depth.
open cr2a_codegen in
@[local cbv_eval] theorem alloc_saved (ns regs : List Ident) (n r : Ident)
    (ft : Regs) (a : Int) (k : Nat) (ps : GMap Ident Place) (saved : List (Ident × Nat)) :
    allocate_places (n::ns) (r::regs) (State ft a k ps saved true) =
      let res := allocate_places ns regs
        (State ft a (k+1) (<[n := PReg r]>ps) ((r,k)::saved) true)
      CResult (A := list_compiler_monoid DeepAsmInstr) res.c_state
        (Aload ι"R17" SP (-((k : Int) + 1)) :: Astore r SP (0 - (k : Int) - 1) :: res.c_prog)
        res.c_result := by
  rw [allocate_places]
  rfl

theorem main_ok : (match compile main_f2i 1000 main_rec with
    | CSuccess _ => True | CError _ => False) := by
  unfold compile
  cbv

abbrev main_code := r2a_compile main_f2i 1000 main_rec main_ok
@[rocq_alias dimsum.examples.memmove.main_asm]
def main_asm := deep_to_asm_instrs main_addr main_code

theorem memmove_ok : (match compile main_f2i 2000 memmove_rec with
    | CSuccess _ => True | CError _ => False) := by
  unfold compile
  cbv

abbrev memmove_code := r2a_compile main_f2i 2000 memmove_rec memmove_ok
@[rocq_alias dimsum.examples.memmove.memmove_asm]
def memmove_asm := deep_to_asm_instrs 200 memmove_code

theorem memcpy_ok : (match compile main_f2i 3000 memcpy_rec with
    | CSuccess _ => True | CError _ => False) := by
  unfold compile
  cbv

abbrev memcpy_code := r2a_compile main_f2i 3000 memcpy_rec memcpy_ok
@[rocq_alias dimsum.examples.memmove.memcpy_asm]
def memcpy_asm := deep_to_asm_instrs 300 memcpy_code

@[rocq_alias dimsum.examples.memmove.main_asm_dom]
def main_asm_dom : GSet Int := locked (Dom main_asm)
@[rocq_alias dimsum.examples.memmove.memmove_asm_dom]
def memmove_asm_dom : GSet Int := locked (Dom memmove_asm)
@[rocq_alias dimsum.examples.memmove.memcpy_asm_dom]
def memcpy_asm_dom : GSet Int := locked (Dom memcpy_asm)

private theorem main_success : compile main_f2i 1000 main_rec = CSuccess main_code :=
  r2a_compile_success _ _ _ main_ok

private theorem main_length (l : List DeepAsmInstr)
    (h : compile main_f2i 1000 main_rec = CSuccess l) : l.length = 117 := by
  unfold compile at h
  cbv at h
  cases h
  rfl

private theorem main_range (a : Int) : (main_asm !! a).isSome ↔ 50 ≤ a ∧ a < 167 := by
  rw [main_asm,deep_to_asm_instrs_is_Some,main_length _ main_success]
  exact Iff.rfl

private theorem memmove_success : compile main_f2i 2000 memmove_rec = CSuccess memmove_code :=
  r2a_compile_success _ _ _ memmove_ok

private theorem memmove_length (l : List DeepAsmInstr)
    (h : compile main_f2i 2000 memmove_rec = CSuccess l) : l.length = 86 := by
  unfold compile at h
  cbv at h
  cases h
  rfl

private theorem memmove_range (a : Int) : (memmove_asm !! a).isSome ↔ 200 ≤ a ∧ a < 286 := by
  rw [memmove_asm,deep_to_asm_instrs_is_Some,memmove_length _ memmove_success]
  exact Iff.rfl

private theorem memcpy_success : compile main_f2i 3000 memcpy_rec = CSuccess memcpy_code :=
  r2a_compile_success _ _ _ memcpy_ok

private theorem memcpy_length (l : List DeepAsmInstr)
    (h : compile main_f2i 3000 memcpy_rec = CSuccess l) : l.length = 86 := by
  unfold compile at h
  cbv at h
  cases h
  rfl

private theorem memcpy_range (a : Int) : (memcpy_asm !! a).isSome ↔ 300 ≤ a ∧ a < 386 := by
  rw [memcpy_asm,deep_to_asm_instrs_is_Some,memcpy_length _ memcpy_success]
  exact Iff.rfl

private theorem table_entry (f : Ident) (a : Int) (h : main_f2i !! f = some a) :
    f = MAIN ∧ a = main_addr ∨ f = MOVE ∧ a = 200 ∨ f = COPY ∧ a = 300 ∨
    f = PRINT ∧ a = print_addr ∨ f = LOCLE ∧ a = locle_addr := by
  simp only [main_f2i,locle_f2i,get?_insert_some_iff,get?_empty,reduceCtorEq,
    _root_.and_false,_root_.or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨_,⟨rfl,rfl⟩ | ⟨_,⟨rfl,rfl⟩ | ⟨_,⟨rfl,rfl⟩ | ⟨_,rfl,rfl⟩⟩⟩⟩ <;> simp

private theorem main_table :
    map_Forall (fun f a => main_asm !! a = none ↔ f ≠ MAIN) main_f2i := by
  intro f a h
  rw [← Option.not_isSome_iff_eq_none,main_range]
  rcases table_entry f a h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

@[rocq_alias dimsum.examples.memmove.main_asm_refines_rec]
theorem main_asm_refines_rec :
    trefines (asm_mod.{s} main_asm)
      (rec_to_asm main_asm_dom main_f2i ∅ ∅ (rec_mod main_prog)) := by
  rw [main_asm_dom,← lock]
  refine compile_correct 1000 _ _ _ main_code _ main_addr _ _ main_success
    rfl ?_ main_table ?_ rfl rfl
  · rw [main_f2i,get?_insert_eq rfl]
  simp [main_rec]

private theorem memmove_table :
    map_Forall (fun f a => memmove_asm !! a = none ↔ f ≠ MOVE) main_f2i := by
  intro f a h
  rw [← Option.not_isSome_iff_eq_none,memmove_range]
  rcases table_entry f a h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

@[rocq_alias dimsum.examples.memmove.memmove_asm_refines_rec]
theorem memmove_asm_refines_rec :
    trefines (asm_mod.{s} memmove_asm)
      (rec_to_asm memmove_asm_dom main_f2i ∅ ∅ (rec_mod memmove_prog)) := by
  rw [memmove_asm_dom,← lock]
  refine compile_correct 2000 _ _ _ memmove_code _ 200 _ _ memmove_success
    rfl ?_ memmove_table ?_ rfl rfl
  · rw [main_f2i,get?_insert_ne (by decide),get?_insert_eq rfl]
  simp [memmove_rec]

private theorem memcpy_table :
    map_Forall (fun f a => memcpy_asm !! a = none ↔ f ≠ COPY) main_f2i := by
  intro f a h
  rw [← Option.not_isSome_iff_eq_none,memcpy_range]
  rcases table_entry f a h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

@[rocq_alias dimsum.examples.memmove.memcpy_asm_refines_rec]
theorem memcpy_asm_refines_rec :
    trefines (asm_mod.{s} memcpy_asm)
      (rec_to_asm memcpy_asm_dom main_f2i ∅ ∅ (rec_mod memcpy_prog)) := by
  rw [memcpy_asm_dom,← lock]
  refine compile_correct 3000 _ _ _ memcpy_code _ 300 _ _ memcpy_success
    rfl ?_ memcpy_table ?_ rfl rfl
  · rw [main_f2i,get?_insert_ne (by decide),get?_insert_ne (by decide),get?_insert_eq rfl]
  simp [memcpy_rec]

abbrev copy_trans := rec_link_trans {MOVE,COPY} {LOCLE} rec_trans.{1} (spec_trans rec_event Unit)
local notation "CopyMod" => copy_trans
local notation "CopyProg" => (memmove_prog ∪ₘ memcpy_prog)
local notation "RT" => spec rec_event Unit void

abbrev copy_map (d : Loc) (xs : List RecVal) : GMap Loc RecVal :=
  FiniteMap.kmap (fun i => d +ₗ i) (FiniteMap.map_seqZ 0 xs : GMap Int RecVal)

private theorem map_shift (d : Loc) (xs : List RecVal) :
    (FiniteMap.kmap (fun i => d +ₗ i) (FiniteMap.map_seqZ 1 xs : GMap Int RecVal) : GMap Loc RecVal) =
      copy_map (d +ₗ 1) xs := by
  apply equiv_iff_eq.mp
  intro l
  apply Option.ext
  intro v
  rw [copy_map,lookup_kmap_Some,lookup_kmap_Some]
  constructor
  · rintro ⟨i,rfl,h⟩
    rw [lookup_map_seqZ_Some] at h
    refine ⟨i-1,?_,?_⟩
    · rw [offset_loc_assoc,show 1 + (i - 1) = i by omega]
    rw [lookup_map_seqZ_Some,Int.sub_zero]
    exact ⟨by omega,h.2⟩
  · rintro ⟨i,rfl,h⟩
    rw [lookup_map_seqZ_Some,Int.sub_zero] at h
    refine ⟨1+i,offset_loc_assoc _ _ _,?_⟩
    rw [lookup_map_seqZ_Some,show 1+i-1 = i by omega]
    exact ⟨by omega,h.2⟩

private theorem copy_forward (d : Loc) (h : HeapState) (v : RecVal) (xs : List RecVal) :
    heap_update_big (heap_update h d v) (copy_map (d +ₗ 1) xs) =
      heap_update_big h (copy_map d (v::xs)) := by
  rw [heap_update_big_update,← map_shift,copy_map,map_seqZ_cons,kmap_insert,offset_loc_0,
    Int.zero_add,← insert_union_r,map_union_empty]
  rw [lookup_kmap_None]
  intro i he
  rw [lookup_map_seqZ_None]
  have hi := congrArg Prod.snd he
  simp only [offset_loc] at hi
  omega

private theorem copy_backward (d : Loc) (h : HeapState) (v : RecVal) (xs : List RecVal) :
    heap_update_big (heap_update h d v) (copy_map (d +ₗ (-(xs.length : Int))) xs) =
      heap_update_big h (copy_map (d +ₗ (-(xs.length : Int))) (xs ++ [v])) := by
  rw [heap_update_big_update,copy_map,copy_map,map_seqZ_app,map_seqZ_cons,map_seqZ_nil,
    Int.zero_add]
  erw [kmap_union,kmap_insert,kmap_empty,offset_loc_add_sub _ _ _ rfl]

local macro "simpl_rec" : tactic =>
  `(tactic| simp (config := { decide := true }) only [expr_fill_cons,expr_fill_nil,expr_fill_item,
    List.map_nil,List.map_cons,List.zip_nil_left,List.zip_cons_cons,List.zipWith,subst_static,subst_l,subst,subst_mapArgs,
    List.nil_append,List.cons_append,ite_true,ite_false,option_trace,Bool.true_or,Int.reduceAdd])

private theorem lookup_copy : CopyProg !! COPY = some memcpy_rec := by
  rw [memmove_prog,memcpy_prog,lookup_union,get?_insert_ne (by decide),get?_empty,get?_insert_eq rfl]
  rfl

private theorem backward_ne_forward : ValNum (-1) ≠ ValNum 1 :=
  fun he => (by decide : (-1 : Int) ≠ 1) (RecVal.ValNum.inj he)

@[rocq_alias dimsum.examples.memmove.memcpy_spec]
theorem memcpy_spec (n₀ : Ordinal.{1}) (d s d' s' : Loc) (n : Int) (o : RecVal)
    (K : List ExprEctx) (e : RecExpr) (h : HeapState) (m : ModTrans.{1,0} rec_event)
    (σ₁ : SpecState rec_event Unit) (σ₂ : m.m_state) (b : Bool) (cs : List SeqProductCase)
    (hvs : List RecVal) [he : RecExprFill e K (Call (Val (ValFn COPY))
      [Val (ValLoc d ()),Val (ValLoc s ()),Val (ValNum n),Val o])] :
    n = hvs.length →
    o = ValNum 1 ∨ o = ValNum (-1) →
    d' = (if o = ValNum 1 then d else d +ₗ (-n+1)) →
    s' = (if o = ValNum 1 then s else s +ₗ (-n+1)) →
    (if o = ValNum 1 then d.1 = s.1 → d.2 ≤ s.2 else d.1 = s.1 → s.2 ≤ d.2) →
    (∀ (i : Nat) v, hvs[i]? = some v → h.h_heap !! (s' +ₗ i) = some v) →
    (∀ (i : Nat) v, hvs[i]? = some v → heap_alive h (d' +ₗ i)) →
    (((MLFRun (some SPLeft),cs),Rec (expr_fill K (Val (ValNum 0)))
        (heap_update_big h (copy_map d' hvs)) () CopyProg),σ₁)
      ⪯{CopyMod,m,n₀,true} σ₂ →
    (((MLFRun (some SPLeft),cs),Rec e h () CopyProg),σ₁) ⪯{CopyMod,m,n₀,b} σ₂ := by
  induction n₀ using o_lt_ind generalizing b d d' s s' n h hvs e K with
  | _ j ih =>
    rw [he.rec_expr_fill_proof]
    rintro rfl ho hd hs hle hv ha cont
    tstep_i
    refine ⟨?_,fun hn => by rw [lookup_copy] at hn; contradiction⟩
    rintro fn ⟨⟩ hf _
    rw [lookup_copy] at hf
    cases hf
    refine ⟨rfl,?_⟩
    unfold memcpy_rec
    simpl_rec
    tstep_i
    rintro ls is h' ⟨⟩ ⟨hl,hh⟩ _
    subst ls h'
    refine ⟨by simp,?_⟩
    simpl_rec
    tstep_i
    refine ⟨ValBool (decide (0 < (hvs.length : Int))),rfl,?_⟩
    simpl_rec
    tstep_i
    by_cases hn : 0 < (hvs.length : Int)
    case neg =>
      have hz : hvs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hvs
      simp only [List.length_nil,Int.natCast_zero,decide_false,ite_false,Bool.false_eq_true,
        Int.lt_irrefl,expr_fill_cons,expr_fill_item,List.nil_append,List.cons_append]
      tstep_i
      refine ⟨_,(),rfl,?_,?_⟩
      · trivial
      simp only [copy_map,map_seqZ_nil,kmap_empty,heap_update_big_empty] at cont
      exact cont
    simp only [decide_eq_true hn,ite_true]
    simpl_rec
    rcases ho with rfl | rfl

    · simp only [ite_true] at hd hs hle
      subst d' s'
      cases hvs with
      | nil => simp at hn
      | cons v xs =>
        have hv₀ := hv 0 v rfl
        have ha₀ := ha 0 v rfl
        rw [Int.natCast_zero,offset_loc_0] at hv₀ ha₀
        tstep_i
        refine ⟨v,hv₀,?_⟩
        simpl_rec
        tstep_i
        refine ⟨ha₀,?_⟩
        simpl_rec
        tstep_i
        simpl_rec
        tstep_i
        simpl_rec
        tstep_i
        simpl_rec
        tstep_i
        simpl_rec
        rw [show ((v::xs).length : Int) + -1 = xs.length by simp; omega]
        apply tsim_mono_to_tiS
        intro j' hj
        refine ih j' hj (d +ₗ 1) (s +ₗ 1) (d +ₗ 1) (s +ₗ 1) xs.length
          ([FreeACtx []] ++ K) _ _ false xs rfl (.inl rfl)
          (ite_eq_left rfl).symm (ite_eq_left rfl).symm ?_ ?_ ?_ ?_
        · simpa only [ite_true,offset_loc,Int.add_le_add_iff_right] using hle
        · intro i x hx
          have hne : d ≠ s +ₗ 1 +ₗ (i : Int) := by
            intro he
            obtain ⟨hp,ho⟩ := (loc_eq _ _).mp he
            have := hle hp
            simp only [offset_loc] at ho
            omega
          simp only [heap_update,lookup_alter_ne _ _ hne]
          rw [← offset_loc_S]
          exact hv (i+1) x hx
        · intro i x hx
          apply heap_alive_update
          rw [← offset_loc_S]
          exact ha (i+1) x hx
        · rw [copy_forward]
          simpl_rec
          tstep_i
          refine ⟨_,(),rfl,?_,?_⟩
          · trivial
          exact tsim_mono _ _ _ _ _ _ cont (o_le.trans (o_le_S _) hj)
    · simp only [ite_eq_right backward_ne_forward] at hd hs hle
      subst d' s'
      rcases snoc_inv hvs with rfl | ⟨v,xs,rfl⟩
      · simp at hn
      have hl : -((xs ++ [v]).length : Int) + 1 = -(xs.length : Int) := by
        rw [List.length_append,List.length_singleton]
        omega
      rw [hl] at hv ha cont
      have hx : (xs ++ [v])[xs.length]? = some v := by simp
      have hv₀ := hv _ _ hx
      have ha₀ := ha _ _ hx
      rw [offset_loc_add_sub _ _ _ rfl] at hv₀ ha₀
      tstep_i
      refine ⟨v,hv₀,?_⟩
      simpl_rec
      tstep_i
      refine ⟨ha₀,?_⟩
      simpl_rec
      tstep_i
      simpl_rec
      tstep_i
      simpl_rec
      tstep_i
      simpl_rec
      tstep_i
      simpl_rec
      rw [show ((xs ++ [v]).length : Int) + -1 = xs.length by simp; omega]
      apply tsim_mono_to_tiS
      intro j' hj
      refine ih j' hj (d +ₗ -1) (s +ₗ -1) (d +ₗ (-(xs.length : Int))) (s +ₗ (-(xs.length : Int)))
        xs.length ([FreeACtx []] ++ K) _ _ false xs rfl (.inr rfl) ?_ ?_ ?_ ?_ ?_ ?_
      · rw [ite_eq_right backward_ne_forward,offset_loc_assoc]
        congr 1
        omega
      · rw [ite_eq_right backward_ne_forward,offset_loc_assoc]
        congr 1
        omega
      · simpa only [ite_eq_right backward_ne_forward,offset_loc,Int.add_le_add_iff_right] using hle
      · intro i x hx
        have hi : i < xs.length := (List.getElem?_eq_some_iff.mp hx).1
        have hne : d ≠ s +ₗ (-(xs.length : Int)) +ₗ (i : Int) := by
          intro he
          obtain ⟨hp,ho⟩ := (loc_eq _ _).mp he
          have := hle hp
          simp only [offset_loc] at ho
          omega
        simp only [heap_update,lookup_alter_ne _ _ hne]
        exact hv i x (by rw [List.getElem?_append_left hi,hx])
      · intro i x hx
        apply heap_alive_update
        exact ha i x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1,hx])
      · rw [copy_backward]
        simpl_rec
        tstep_i
        refine ⟨_,(),rfl,?_,?_⟩
        · trivial
        exact tsim_mono _ _ _ _ _ _ cont (o_le.trans (o_le_S _) hj)

@[rocq_alias dimsum.examples.memmove.memmove_spec]
def memmove_spec : RT :=
  Spec.forever (
    Spec.bind (TReceive (fun x : (Ident × List RecVal) × HeapState =>
      (Incoming,ERCall x.1.1 x.1.2 x.2 ()))) fun x =>
    Spec.bind (TAssume (x.1.1 = MOVE)) fun _ =>
    Spec.bind (TAll ((Loc × Loc) × Int)) fun y =>
    Spec.bind (TAssume (x.1.2 = [ValLoc y.1.1 (),ValLoc y.1.2 (),ValNum y.2])) fun _ =>
    Spec.bind (TAll (List RecVal)) fun hvs =>
    Spec.bind (TAssume (y.2 = hvs.length)) fun _ =>
    Spec.bind (TAssume (∀ (i : Nat) v, hvs[i]? = some v → x.2.h_heap !! (y.1.2 +ₗ i) = some v))
      fun _ =>
    Spec.bind (TAssume (∀ (i : Nat) v, hvs[i]? = some v → heap_alive x.2 (y.1.1 +ₗ i))) fun _ =>
    Spec.bind (TVis (Outgoing,ERReturn (ValNum 0) (heap_update_big x.2 (copy_map y.1.1 hvs)) ()))
      fun _ => TRet ())

private def move_inv (_ : Ordinal.{1}) (x : copy_trans.m_state) (y : SpecState rec_event Unit) : Prop :=
  let (((ctrl,cs),r),(t,_)) := x
  t ≈ locle_spec ∧ y.1 ≈ memmove_spec ∧ cs = [] ∧ ctrl = MLFRun none ∧
    r.st_expr = Waiting false ∧ r.st_fns = CopyProg

private theorem lookup_move : CopyProg !! MOVE = some memmove_rec := by
  rw [memmove_prog,lookup_union,get?_insert_eq rfl]
  rfl

private theorem lookup_locle : CopyProg !! LOCLE = none := by
  rw [memmove_prog,memcpy_prog,lookup_union,get?_insert_ne (by decide),
    get?_insert_ne (by decide),get?_empty]
  rfl

@[rocq_alias dimsum.examples.memmove.memmove_refines_spec]
theorem memmove_refines_spec :
    trefines (rec_link {MOVE,COPY} {LOCLE} (rec_mod.{1} CopyProg) (spec_mod locle_spec ()))
      (spec_mod memmove_spec ()) := by
  apply tsim_implies_trefines
  intro n₀
  change (((MLFRun none,[]),rec_init CopyProg),(locle_spec,()))
    ⪯{CopyMod,spec_trans rec_event Unit,n₀,false} (memmove_spec,())
  refine tsim_remember move_inv _ _ _ _
    ⟨spec_equiv_equiv.refl _,spec_equiv_equiv.refl _,rfl,rfl,rfl,rfl⟩ (fun _ _ _ _ _ h => h) ?_
  rintro j _ ih ⟨⟨⟨_,_⟩,⟨_,_,⟨⟩,_⟩⟩,t,_⟩ ⟨u,_⟩ ⟨ht,hu,rfl,rfl,rfl,rfl⟩
  apply (tsim_spec_r_proper rec_event Unit CopyMod j false rfl rfl
    (σ := (u,())) (τ := (memmove_spec,())) ⟨hu,rfl⟩).mpr
  unfold memmove_spec TReceive
  unfold locle_spec TReceive at ht
  haveI : SpecEq t _ := ⟨ht⟩
  tstep_i
  rintro e p cs e' ok ⟨he,rfl,hr⟩
  subst e'
  cases e with
  | ERReturn => cases hr.1
  | ERCall f vs h st =>
    cases st
    obtain ⟨hd,rfl,_⟩ := hr
    tstep_s
    clear_spec
    tstep_s
    refine ⟨((f,vs),h),?_⟩
    clear_spec
    tstep_s
    refine ⟨rfl,?_⟩
    clear_spec
    tstep_s
    intro hf
    clear_spec
    tstep_s
    rintro ⟨⟨d,s⟩,n⟩
    clear_spec
    tstep_s
    intro hvs
    clear_spec
    tstep_s
    intro xs
    clear_spec
    tstep_s
    intro hn
    clear_spec
    tstep_s
    intro hv
    clear_spec
    tstep_s
    intro ha
    clear_spec
    change f = MOVE at hf
    change vs = [ValLoc d (),ValLoc s (),ValNum n] at hvs
    subst f vs
    rw [ite_eq_left (by decide)] at hd
    cases hd
    simp only [link_to_case,ite_true]
    tstep_i
    refine ⟨?_,fun _ _ _ h => by cases h⟩
    intro f fn vs h' st _ he
    cases he
    simpl_rec
    tstep_i
    refine ⟨?_,fun hn => by rw [lookup_move] at hn; contradiction⟩
    rintro fn ⟨⟩ hf _
    rw [lookup_move] at hf
    cases hf
    refine ⟨rfl,?_⟩
    unfold memmove_rec
    simpl_rec
    tstep_i
    rintro ls is h' ⟨⟩ ⟨hl,hh⟩ _
    subst ls h'
    refine ⟨by simp,?_⟩
    simpl_rec
    tstep_i
    refine ⟨(fun fn s hf => by rw [lookup_locle] at hf; contradiction),?_⟩
    rintro _ p cs ev ok ⟨he,rfl,hp,rfl,_⟩ _
    subst ev
    rw [ite_eq_right (by decide),ite_eq_left (by decide)] at hp
    subst p
    simp only [link_to_case,ite_true]
    tstep_i
    clear_spec
    tstep_i
    rintro ⟨⟨f,vs⟩,h'⟩
    clear_spec
    tstep_i
    intro he
    cases he
    clear_spec
    tstep_i
    refine ⟨rfl,?_⟩
    clear_spec
    tstep_i
    refine ⟨d,?_⟩
    clear_spec
    tstep_i
    refine ⟨s,?_⟩
    clear_spec
    tstep_i
    refine ⟨rfl,?_⟩
    clear_spec
    tstep_i
    intro b
    clear_spec
    tstep_i
    intro heq
    clear_spec
    tstep_i
    rintro p cs e ok ⟨he,rfl,hp,_⟩ _
    subst e
    cases hp
    intro t' ht'
    simp only [link_to_case,ite_true]
    simpl_rec
    tstep_i
    refine ⟨(fun _ _ _ _ _ _ he => by cases he),?_⟩
    intro v h' st _ he
    cases he
    simpl_rec
    tstep_i
    cases b

    case true =>
      simpl_rec
      refine memcpy_spec j d s d s n (ValNum 1) _ _ h _ _ _ true _ xs
        hn (.inl rfl) (ite_eq_left rfl).symm (ite_eq_left rfl).symm ?_ hv ha ?_
      · rw [ite_eq_left rfl]
        exact fun he => of_decide_eq_true (heq he).symm
      simpl_rec
      tstep_i
      refine ⟨_,(),rfl,?_,?_⟩
      · trivial
      simpl_rec
      tstep_i
      rintro p cs e ok ⟨he,rfl,hp,_⟩ _
      subst e
      cases hp
      simp only [link_to_case,ite_true]
      tstep_s
      refine ⟨rfl,?_⟩
      clear_spec
      apply ih j _ _ (Std.Refl.refl _)
      exact ⟨ht',bind_ret_l _ _,rfl,rfl,rfl,rfl⟩
    case false =>
      simpl_rec
      tstep_i
      simpl_rec
      tstep_i
      simpl_rec
      tstep_i
      simpl_rec
      tstep_i
      simpl_rec
      refine memcpy_spec j (d +ₗ (n + -1)) (s +ₗ (n + -1)) d s n (ValNum (-1))
        _ _ h _ _ _ true _ xs hn (.inr rfl) ?_ ?_ ?_ hv ha ?_
      · rw [ite_eq_right backward_ne_forward,offset_loc_add_sub _ _ _ (by omega)]
      · rw [ite_eq_right backward_ne_forward,offset_loc_add_sub _ _ _ (by omega)]
      · rw [ite_eq_right backward_ne_forward]
        intro he
        have hlt := of_decide_eq_false (heq he).symm
        simp only [offset_loc]
        omega
      simpl_rec
      tstep_i
      refine ⟨_,(),rfl,?_,?_⟩
      · trivial
      simpl_rec
      tstep_i
      rintro p cs e ok ⟨he,rfl,hp,_⟩ _
      subst e
      cases hp
      simp only [link_to_case,ite_true]
      tstep_s
      refine ⟨rfl,?_⟩
      clear_spec
      apply ih j _ _ (Std.Refl.refl _)
      exact ⟨ht',bind_ret_l _ _,rfl,rfl,rfl,rfl⟩

open PrintProofs

private abbrev reply (h : HeapState) : RecEvent → Prop
  | ERReturn _ h' () => h = h'
  | ERCall .. => False

private abbrev print_with_heap (z : Int) (next : RT) : RT :=
  Spec.bind (TExist HeapState) fun h =>
  program_print z h (reply h) (fun _ => next)

@[rocq_alias dimsum.examples.memmove.main_spec]
def main_spec : RT :=
  Spec.bind (TReceive (fun x : (Ident × List RecVal) × HeapState =>
    (Incoming,ERCall x.1.1 x.1.2 x.2 ()))) fun x =>
  Spec.bind (TAssume (x.1.1 = MAIN)) fun _ =>
  Spec.bind (TAssume (x.1.2 = [])) fun _ =>
  Spec.bind (TExist HeapState) fun h =>
  Spec.bind (TVis (Outgoing,ERCall PRINT [ValNum 1] h ())) fun _ =>
  Spec.bind (TExist RecEvent) fun e =>
  Spec.bind (TVis (Incoming,e)) fun _ =>
  Spec.bind (TAssume (match e with
    | ERReturn _ h' () => h = h'
    | ERCall .. => False)) fun _ =>
  Spec.bind (TExist HeapState) fun h =>
  Spec.bind (TVis (Outgoing,ERCall PRINT [ValNum 2] h ())) fun _ =>
  Spec.bind (TExist RecEvent) fun e =>
  Spec.bind (TVis (Incoming,e)) fun _ =>
  Spec.bind (TAssume (match e with
    | ERReturn _ h' () => h = h'
    | ERCall .. => False)) fun _ =>
  TUb

private abbrev before (h : HeapState) (l : Loc) :=
  heap_update (heap_update (heap_alloc h l 3) l (ValNum 1)) (l +ₗ 1) (ValNum 2)

private abbrev after (h : HeapState) (l : Loc) :=
  heap_update_big (before h l) (copy_map (l +ₗ 1) [ValNum 1,ValNum 2])

private theorem ne_step (l : Loc) (i j : Int) (hne : i ≠ j) : l +ₗ i ≠ l +ₗ j :=
  fun he => hne (Inj.inj (f := fun z => l +ₗ z) i j he)

private theorem step_ne (l : Loc) (i : Int) (hne : i ≠ 0) : l +ₗ i ≠ l := by
  simpa only [offset_loc_0] using ne_step l i 0 hne

private theorem before_values (h : HeapState) (l : Loc) (h₀ : l.2 = 0) (i : Nat) (v : RecVal)
    (hv : [ValNum 1,ValNum 2][i]? = some v) :
    (before h l).h_heap !! (l +ₗ i) = some v := by
  simp only [before,heap_update,heap_alloc]
  match i with
  | 0 =>
    cases hv
    rw [Int.natCast_zero,offset_loc_0,lookup_alter_ne _ _ (step_ne _ _ (by decide)),
      lookup_alter_eq,heap_alloc_h_lookup _ _ _ _ rfl (by omega)]
    rfl
  | 1 =>
    cases hv
    rw [Int.natCast_one,lookup_alter_eq,lookup_alter_ne _ _ (Ne.symm (step_ne _ _ (by decide))),
      heap_alloc_h_lookup _ 3 l.1 (l +ₗ 1) rfl (by simp only [offset_loc]; omega)]
    rfl
  | _+2 => cases hv

private theorem before_alive (h : HeapState) (l : Loc) (h₀ : l.2 = 0) (i : Nat) (v : RecVal)
    (hv : [ValNum 1,ValNum 2][i]? = some v) :
    heap_alive (before h l) (l +ₗ 1 +ₗ i) := by
  have hi : i < 2 := (List.getElem?_eq_some_iff.mp hv).1
  apply heap_alive_update
  apply heap_alive_update
  apply heap_alive_alloc _ _ _ _ rfl
  simp only [offset_loc]
  omega

private theorem after_values (h : HeapState) (l : Loc) (h₀ : l.2 = 0) :
    (after h l).h_heap !! (l +ₗ 1) = some (ValNum 1) ∧
    (after h l).h_heap !! (l +ₗ 2) = some (ValNum 2) := by
  simp only [after,heap_update_big,copy_map,map_seqZ_cons,map_seqZ_nil,kmap_insert,kmap_empty]
  simp only [offset_loc_0,Int.reduceAdd,offset_loc_assoc,map_union_weak_insert,map_union_weak_empty,
    before,heap_update,heap_alloc]
  constructor
  · rw [lookup_alter_eq,lookup_alter_ne _ _ (ne_step _ _ _ (by decide)),lookup_alter_eq,
      lookup_alter_ne _ _ (Ne.symm (step_ne _ _ (by decide))),
      heap_alloc_h_lookup _ 3 l.1 (l +ₗ 1) rfl (by simp only [offset_loc]; omega)]
    rfl
  · rw [lookup_alter_ne _ _ (ne_step _ _ _ (by decide)),lookup_alter_eq,
      lookup_alter_ne _ _ (ne_step _ _ _ (by decide)),lookup_alter_ne _ _ (Ne.symm (step_ne _ _ (by decide))),
      heap_alloc_h_lookup _ 3 l.1 (l +ₗ 2) rfl (by simp only [offset_loc]; omega)]
    rfl

private abbrev main_trans :=
  rec_link_trans {MAIN} {MOVE,COPY,LOCLE} rec_trans.{1} (spec_trans rec_event Unit)

local macro "main_external" : tactic =>
  `(tactic| (
    tstep_i
    refine ⟨(fun fn s hf => by
      rw [main_prog,get?_insert_ne (by decide),get?_empty] at hf
      contradiction),?_⟩
    rintro _ p cs ev ok ⟨he,hk,hp,hs,_⟩ _
    subst ev ok cs
    simp (config := { decide := true }) only [ite_true,ite_false] at hp
    subst p
    simp only [link_to_case,ite_true]
    simpl_rec))

local macro "main_accept" : tactic =>
  `(tactic| (
    tstep_i
    refine ⟨(fun _ _ _ _ _ _ he => by cases he),?_⟩
    intro v h st _ he
    cases he
    simpl_rec))

local macro "print_once " m:term:max : tactic =>
  `(tactic| (
    tstep_s
    refine ⟨$m,?_⟩
    clear_spec
    tstep_s
    refine ⟨rfl,?_⟩
    clear_spec
    tstep_i
    rintro e p cs e' ok ⟨he,hk,hr⟩
    subst e' ok
    tstep_s
    refine ⟨e,?_⟩
    clear_spec
    tstep_s
    refine ⟨rfl,?_⟩
    clear_spec
    tstep_s
    intro hs
    cases e
    · cases hs
    rename_i v h st
    cases st
    change $m = h at hs
    subst h
    obtain ⟨hp,_⟩ := hr
    cases hp
    clear_spec
    simp only [link_to_case,ite_true]
    main_accept
    tstep_i))

@[rocq_alias dimsum.examples.memmove.main_refines_spec]
theorem main_refines_spec :
    trefines (rec_link {MAIN} {MOVE,COPY,LOCLE} (rec_mod.{1} main_prog) (spec_mod memmove_spec ()))
      (spec_mod main_spec ()) := by
  apply tsim_implies_trefines
  intro n
  change (((MLFRun none,[]),rec_init main_prog),(memmove_spec,()))
    ⪯{main_trans,spec_trans rec_event Unit,n,false} (main_spec,())
  unfold main_spec memmove_spec TReceive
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
    clear_spec
    tstep_s
    refine ⟨rfl,?_⟩
    clear_spec
    tstep_s
    intro hf
    clear_spec
    tstep_s
    intro hv
    clear_spec
    change f = MAIN at hf
    change vs = [] at hv
    subst f vs
    rw [ite_eq_left (by decide)] at hd
    cases hd
    simp only [link_to_case,ite_true,rec_init]
    tstep_i
    refine ⟨?_,fun _ _ _ h => by cases h⟩
    intro f fn vs h' s _ he
    cases he
    simpl_rec
    tstep_i
    refine ⟨?_,fun hn => by rw [main_prog,get?_insert_eq rfl] at hn; contradiction⟩
    rintro fn ⟨⟩ hf _
    rw [main_prog,get?_insert_eq rfl] at hf
    cases hf
    refine ⟨rfl,?_⟩
    unfold main_rec
    simpl_rec
    tstep_i
    rintro ls is h' ⟨⟩ ha hl
    rw [label_state_alloc_list_default_inv _ _ _ _ _ hl (heap_alloc_list_length _ _ _ _ ha)]
    obtain ⟨l,_,rfl,hf,rfl,hh⟩ := ha
    subst h'
    refine ⟨by simp,?_⟩
    simpl_rec
    tstep_i
    simpl_rec
    rw [offset_loc_0]
    have h₀ : l.2 = 0 := hf.2.1
    tstep_i
    refine ⟨heap_alive_alloc _ _ _ _ rfl (by omega),?_⟩
    simpl_rec
    tstep_i
    simpl_rec
    tstep_i
    simpl_rec
    tstep_i
    refine ⟨heap_alive_update _ _ _ _ (heap_alive_alloc _ _ _ _ rfl (by simp only [offset_loc]; omega)),?_⟩
    simpl_rec
    tstep_i
    simpl_rec
    tstep_i
    simpl_rec
    tstep_i
    simpl_rec
    rw [offset_loc_0]
    main_external
    tstep_i
    clear_spec
    tstep_i
    rintro ⟨⟨f,vs⟩,h'⟩
    clear_spec
    tstep_i
    intro he
    cases he
    clear_spec
    tstep_i
    refine ⟨rfl,?_⟩
    clear_spec
    tstep_i
    refine ⟨((l +ₗ 1,l),2),?_⟩
    clear_spec
    tstep_i
    refine ⟨rfl,?_⟩
    clear_spec
    tstep_i
    refine ⟨[ValNum 1,ValNum 2],?_⟩
    clear_spec
    tstep_i
    refine ⟨rfl,?_⟩
    clear_spec
    tstep_i
    refine ⟨before_values h l h₀,?_⟩
    clear_spec
    tstep_i
    refine ⟨before_alive h l h₀,?_⟩
    clear_spec
    tstep_i
    rintro p cs e ok ⟨he,rfl,hp,_⟩ _
    subst e
    cases hp
    clear_spec
    simp only [link_to_case,ite_true]
    main_accept
    tstep_i
    simpl_rec
    tstep_i
    simpl_rec
    tstep_i
    refine ⟨ValNum 1,(after_values h l h₀).1,?_⟩
    simpl_rec
    main_external

    print_once (after h l)
    simpl_rec
    tstep_i
    simpl_rec
    tstep_i
    refine ⟨ValNum 2,(after_values h l h₀).2,?_⟩
    simpl_rec
    main_external
    print_once (after h l)
    tstep_s

local notation "AllIns" => (main_asm_dom ∪ memmove_asm_dom ∪ memcpy_asm_dom ∪ Dom locle_asm)
local notation "Sub" => (memmove_asm ∪ₘ memcpy_asm)
local notation "Lib" => (Sub ∪ₘ locle_asm)
local notation "Both" => (main_asm ∪ₘ Lib)

@[rocq_alias dimsum.examples.memmove.top_level_spec]
def top_level_spec : spec asm_event Unit void :=
  Spec.bind (TReceive (fun x : Regs × Mem => (Incoming,EAJump x.1 x.2))) fun x =>
  Spec.bind (TAssume (x.1 !!! PC = main_addr)) fun _ =>
  Spec.bind (TAssume (x.1 !!! LR ∉ AllIns)) fun _ =>
  Spec.bind (TAssume (∃ sz, r2a_mem_stack_mem (x.1 !!! SP) sz ⊆ x.2)) fun _ =>
  Spec.bind (TExist (List Int)) fun args =>
  Spec.bind (TExist Mem) fun mem =>
  Spec.bind (TAssert (print_args 1 args)) fun _ =>
  Spec.bind (TVis (Outgoing,EASyscallCall args mem)) fun _ =>
  Spec.bind (TReceive (fun x : Int × Mem => (Incoming,EASyscallRet x.1 x.2))) fun ret =>
  Spec.bind (TAssume (ret.2 = mem)) fun _ =>
  Spec.bind (TExist (List Int)) fun args =>
  Spec.bind (TExist Mem) fun mem =>
  Spec.bind (TAssert (print_args 2 args)) fun _ =>
  Spec.bind (TVis (Outgoing,EASyscallCall args mem)) fun _ =>
  Spec.bind (TReceive (fun x : Int × Mem => (Incoming,EASyscallRet x.1 x.2))) fun ret =>
  Spec.bind (TAssume (ret.2 = mem)) fun _ =>
  TUb

private theorem locle_range (a : Int) : (locle_asm !! a).isSome ↔ 400 ≤ a ∧ a < 402 := by
  rw [locle_asm,deep_to_asm_instrs_is_Some]
  exact Iff.rfl

private theorem print_range (a : Int) : (print_asm !! a).isSome ↔ 500 ≤ a ∧ a < 503 := by
  rw [print_asm,deep_to_asm_instrs_is_Some]
  exact Iff.rfl

private theorem print_disjoint : AllIns ## Dom print_asm := by
  intro a
  simp only [main_asm_dom,memmove_asm_dom,memcpy_asm_dom,← lock,LawfulSet.mem_union,
    mem_dom_set,main_range,memmove_range,memcpy_range,locle_range,print_range]
  omega

private theorem print_lookup : main_f2i !! PRINT = some print_addr := by
  rw [main_f2i,get?_insert_ne (by decide),get?_insert_ne (by decide),
    get?_insert_ne (by decide),get?_insert_eq rfl]

private theorem empty_right {I A M} [LawfulPartialMap M I] (m : M A) : m ##ₘ ∅ := by
  intro k
  simp [get?_empty]

private theorem main_spec_entry :
    main_spec = entry (fun _ => print_with_heap 1 (print_with_heap 2 TUb)) := rfl

private theorem top_level_spec_start :
    top_level_spec = start_spec main_addr AllIns
      (fun rs m => ∃ sz, r2a_mem_stack_mem (rs !!! SP) sz ⊆ m)
      (fun _ => syscall 1 (syscall 2 TUb)) := rfl

@[rocq_alias dimsum.examples.memmove.top_level_refines_spec]
theorem top_level_refines_spec :
    trefines (asm_link AllIns (Dom print_asm)
        (rec_to_asm AllIns main_f2i ∅ ∅ (spec_mod main_spec ())) (spec_mod print_spec ()))
      (spec_mod top_level_spec ()) := by
  rw [top_level_spec_start, main_spec_entry]
  refine start AllIns main_f2i ∅ main_addr _ _ _ _ (get?_insert_eq rfl) ?_ (fun _ h => h) ?_ ?_
  · simp only [main_asm_dom,memmove_asm_dom,memcpy_asm_dom,← lock,LawfulSet.mem_union,
      mem_dom_set,main_range,memmove_range,memcpy_range,locle_range]
    decide
  · rintro rs m ⟨sz,h⟩
    exact ⟨sz,empty_right _,by rw [map_union_empty]; exact h⟩
  intro n rs _ t ht
  unfold print_with_heap at ht
  haveI : SpecEq t _ := ⟨ht⟩
  unfold running
  tstep_i
  intro h
  intro t' ht'
  refine print_step _ _ _ _ _ t' _ 1 h (reply h) (fun _ => print_with_heap 2 TUb)
    _ print_disjoint print_lookup ht' (spec_equiv_equiv.refl _) (fun _ => rfl) ?_
  intro lr t₁ p _ ht₁ hp
  unfold print_with_heap at ht₁
  haveI : SpecEq t₁ _ := ⟨ht₁⟩
  unfold running
  tstep_i
  intro h'
  intro t₂ ht₂
  refine print_step _ _ _ _ _ t₂ _ 2 h' (reply h') (fun _ => TUb)
    _ print_disjoint print_lookup ht₂ hp (fun _ => rfl) ?_
  intro _ _ _ _ _ _
  tstep_s

private theorem sub_disjoint : memmove_asm ##ₘ memcpy_asm := by
  intro a
  rw [memmove_range,memcpy_range]
  omega

private theorem lib_disjoint : Sub ##ₘ locle_asm := by
  intro a
  rw [lookup_union_is_Some,memmove_range,memcpy_range,locle_range]
  omega

private theorem main_disjoint : main_asm ##ₘ Lib := by
  intro a
  rw [main_range,lookup_union_is_Some,lookup_union_is_Some,memmove_range,memcpy_range,locle_range]
  omega

private theorem both_dom : FiniteMap.dom_set Both = AllIns := by
  simp only [main_asm_dom,memmove_asm_dom,memcpy_asm_dom,← lock,dom_union_L,LawfulSet.union_assoc]

private theorem outside_print : Both ##ₘ print_asm := by
  rintro a ⟨hi,hp⟩
  apply print_disjoint a
  rw [← both_dom]
  exact ⟨mem_dom_set.mpr hi,mem_dom_set.mpr hp⟩

private theorem dom_disjoint {l r : GMap Int asm_instr} (h : l ##ₘ r) : Dom l ## Dom r :=
  fun a ha => h a ⟨mem_dom_set.mp ha.1,mem_dom_set.mp ha.2⟩

private theorem fn_insert (f g : Ident) (fs : GSet Ident) : f ∈ insert g fs ↔ f = g ∨ f ∈ fs := by
  change f ∈ Std.ExtTreeSet.insert fs g ↔ _
  rw [Std.ExtTreeSet.mem_insert,Std.compare_eq_iff_eq,eq_comm]

private theorem compiled_wf (m : GMap Int asm_instr) (f : Ident) (a : Int)
    (ha : main_f2i !! f = some a)
    (ht : map_Forall (fun g i => m !! i = none ↔ g ≠ f) main_f2i) :
    f2i_fns_ins_wf main_f2i {f} (Dom m) := by
  constructor
  · intro g i h
    rw [mem_singleton,mem_dom_set]
    simpa only [← Option.not_isSome_iff_eq_none,Ne,Classical.not_not] using not_congr (ht _ _ h)
  · intro g hg
    obtain rfl := mem_singleton.mp hg
    exact mem_dom_set.mpr (Option.isSome_of_eq_some ha)

private theorem sub_wf : f2i_fns_ins_wf main_f2i {MOVE,COPY} (Dom Sub) := by
  constructor
  · intro f a h
    rw [mem_dom_set,lookup_union_is_Some,memmove_range,memcpy_range]
    rcases table_entry f a h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · intro f hf
    rw [fn_insert,mem_singleton] at hf
    rcases hf with rfl | rfl <;> decide

private theorem locle_wf : f2i_fns_ins_wf locle_f2i {LOCLE} (Dom locle_asm) := by
  constructor
  · intro f a h
    simp only [locle_f2i,get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,
      _root_.or_false] at h
    obtain ⟨rfl,rfl⟩ := h
    rw [mem_dom_set,locle_range]
    decide
  · intro f hf
    obtain rfl := mem_singleton.mp hf
    decide

private theorem lib_wf : f2i_fns_ins_wf main_f2i {MOVE,COPY,LOCLE} (Dom Lib) := by
  constructor
  · intro f a h
    rw [mem_dom_set,lookup_union_is_Some,lookup_union_is_Some,memmove_range,memcpy_range,locle_range]
    rcases table_entry f a h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · intro f hf
    rw [fn_insert,fn_insert,mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem locle_included (f : Ident) (a : Int) (h : locle_f2i !! f = some a) :
    main_f2i !! f = some a := by
  simp only [locle_f2i,get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,
    _root_.or_false] at h
  obtain ⟨rfl,rfl⟩ := h
  decide

private theorem table_idem : main_f2i ∪ₘ main_f2i = main_f2i := by
  apply equiv_iff_eq.mp
  intro f
  rw [lookup_union]
  cases main_f2i !! f <;> rfl

private theorem table_agree : map_agree main_f2i main_f2i := by
  intro f
  cases main_f2i !! f <;> simp

private theorem table_union : main_f2i ∪ₘ locle_f2i = main_f2i := by
  apply equiv_iff_eq.mp
  intro f
  rw [lookup_union]
  cases h : locle_f2i !! f with
  | none => cases main_f2i !! f <;> rfl
  | some v => rw [locle_included _ _ h]; rfl

private abbrev sub_module := rec_link {MOVE} {COPY} (rec_mod.{1} memmove_prog) (rec_mod.{1} memcpy_prog)
private abbrev lib_module := rec_link {MOVE,COPY} {LOCLE} sub_module (spec_mod locle_spec ())
private abbrev both_module := rec_link {MAIN} {MOVE,COPY,LOCLE} (rec_mod.{1} main_prog) lib_module

private theorem sub_combined :
    trefines (asm_link (Dom memmove_asm) (Dom memcpy_asm)
        (rec_to_asm memmove_asm_dom main_f2i ∅ ∅ (rec_mod.{1} memmove_prog))
        (rec_to_asm memcpy_asm_dom main_f2i ∅ ∅ (rec_mod.{1} memcpy_prog)))
      (rec_to_asm (Dom Sub) main_f2i ∅ ∅ sub_module) := by
  rw [memmove_asm_dom,memcpy_asm_dom,← lock,← lock]
  refine trefines.trans (rec_to_asm_combine _ _ {MOVE} {COPY} _ _ _ _ _ _ _ _
    (dom_disjoint sub_disjoint) ?_ (empty_right _) (empty_right _)
    (compiled_wf _ _ 200 ?_ memmove_table) (compiled_wf _ _ 300 ?_ memcpy_table)
    table_agree (fun _ _ h => .inr h) (fun _ _ h => .inr h)) ?_
  · rintro f ⟨hm,hc⟩
    obtain rfl := mem_singleton.mp hm
    exact (by decide : MOVE ∉ ({COPY} : GSet Ident)) hc
  · decide
  · decide
  rw [table_idem,map_empty_union,map_empty_union]
  simp only [dom_union_L]
  exact trefines.refl _

private theorem lib_combined :
    trefines (asm_link (Dom Sub) (Dom locle_asm)
        (rec_to_asm (Dom Sub) main_f2i ∅ ∅ sub_module)
        (rec_to_asm (Dom locle_asm) locle_f2i ∅ ∅ (spec_mod locle_spec ())))
      (rec_to_asm (Dom Lib) main_f2i ∅ ∅ lib_module) := by
  refine trefines.trans (rec_to_asm_combine _ _ {MOVE,COPY} {LOCLE} _ _ _ _ _ _ _ _
    (dom_disjoint lib_disjoint) ?_ (empty_right _) (empty_right _)
    sub_wf locle_wf ?_ ?_ (fun f a h => .inr (locle_included f a h))) ?_
  · rintro f ⟨hm,hc⟩
    obtain rfl := mem_singleton.mp hc
    exact (by decide : LOCLE ∉ ({MOVE,COPY} : GSet Ident)) hm
  · apply map_agree_spec.mpr
    intro f a b ha hb
    exact Option.some.inj (ha.symm.trans (locle_included _ _ hb))
  · intro f a h
    rw [mem_dom_set,locle_range]
    rcases table_entry f a h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  rw [table_union,map_empty_union,map_empty_union]
  simp only [dom_union_L]
  exact trefines.refl _

private theorem both_combined :
    trefines (asm_link (Dom main_asm) (Dom Lib)
        (rec_to_asm main_asm_dom main_f2i ∅ ∅ (rec_mod.{1} main_prog))
        (rec_to_asm (Dom Lib) main_f2i ∅ ∅ lib_module))
      (rec_to_asm (Dom Both) main_f2i ∅ ∅ both_module) := by
  rw [main_asm_dom,← lock]
  refine trefines.trans (rec_to_asm_combine _ _ {MAIN} {MOVE,COPY,LOCLE} _ _ _ _ _ _ _ _
    (dom_disjoint main_disjoint) ?_ (empty_right _) (empty_right _)
    (compiled_wf _ _ main_addr (get?_insert_eq rfl) main_table) lib_wf
    table_agree (fun _ _ h => .inr h) (fun _ _ h => .inr h)) ?_
  · rintro f ⟨hm,hc⟩
    obtain rfl := mem_singleton.mp hm
    exact (by decide : MAIN ∉ ({MOVE,COPY,LOCLE} : GSet Ident)) hc
  rw [table_idem,map_empty_union,map_empty_union]
  simp only [dom_union_L]
  exact trefines.refl _

private theorem syntactic_copy :
    trefines sub_module (rec_mod.{1} CopyProg) := by
  have hd : memmove_prog ##ₘ memcpy_prog := by
    rintro f ⟨hm,hc⟩
    by_cases h : MOVE = f
    · subst f
      rw [memcpy_prog,get?_insert_ne (by decide),get?_empty] at hc
      contradiction
    rw [memmove_prog,get?_insert_ne h,get?_empty] at hm
    contradiction
  have hf (f : Ident) (fn : FnDef) :
      (FiniteMap.dom_set (<[f := fn]>∅ : GMap Ident FnDef) : GSet Ident) = {f} := by
    apply LawfulSet.ext
    intro g
    rw [mem_dom_set,get?_insert,mem_singleton]
    split <;> simp_all [eq_comm,get?_empty]
  have he := rec_link_refines_syn_link.{1} _ _ hd
  rw [memmove_prog,memcpy_prog,hf,hf] at he
  exact he

private theorem syntactic_asm :
    trefines (asm_mod.{1} Both)
      (asm_link (Dom main_asm) (Dom Lib) (asm_mod.{1} main_asm)
        (asm_link (Dom Sub) (Dom locle_asm)
          (asm_link (Dom memmove_asm) (Dom memcpy_asm)
            (asm_mod.{1} memmove_asm) (asm_mod.{1} memcpy_asm))
          (asm_mod.{1} locle_asm))) := by
  refine trefines.trans (asm_syn_link_refines_link _ _ main_disjoint) ?_
  refine asm_link_trefines _ _ _ _ _ _ (trefines.refl _) ?_
  refine trefines.trans (asm_syn_link_refines_link _ _ lib_disjoint) ?_
  exact asm_link_trefines _ _ _ _ _ _
    (asm_syn_link_refines_link _ _ sub_disjoint) (trefines.refl _)

private theorem linked_asm :
    trefines (asm_mod.{1} Both)
      (rec_to_asm (Dom Both) main_f2i ∅ ∅ both_module) := by
  refine trefines.trans syntactic_asm ?_
  refine trefines.trans (asm_link_trefines _ _ _ _ _ _ main_asm_refines_rec
    (asm_link_trefines _ _ _ _ _ _
      (asm_link_trefines _ _ _ _ _ _ memmove_asm_refines_rec memcpy_asm_refines_rec)
      (trefines.refl _))) ?_
  refine trefines.trans (asm_link_trefines _ _ _ _ _ _ (trefines.refl _)
    (asm_link_trefines _ _ _ _ _ _ (trefines.refl _) locle_asm_refines_spec)) ?_
  refine trefines.trans (asm_link_trefines _ _ _ _ _ _ (trefines.refl _)
    (asm_link_trefines _ _ _ _ _ _ sub_combined (trefines.refl _))) ?_
  refine trefines.trans (asm_link_trefines _ _ _ _ _ _ (trefines.refl _) lib_combined) ?_
  exact both_combined

@[rocq_alias dimsum.examples.memmove.complete_refinement]
theorem complete_refinement :
    trefines (asm_mod.{1} (main_asm ∪ₘ memmove_asm ∪ₘ memcpy_asm ∪ₘ locle_asm ∪ₘ print_asm))
      (spec_mod top_level_spec ()) := by
  rw [← map_union_assoc main_asm memmove_asm memcpy_asm,← map_union_assoc main_asm Sub locle_asm]
  refine trefines.trans (asm_syn_link_refines_link _ _ outside_print) ?_
  refine trefines.trans (asm_link_trefines _ _ _ _ _ _ linked_asm print_asm_refines_spec) ?_
  refine trefines.trans (asm_link_trefines _ _ _ _ _ _
    (rec_to_asm_trefines _ _ _ _ _ _ (rec_link_trefines _ _ _ _ _ _ (trefines.refl _)
      (rec_link_trefines _ _ _ _ _ _ syntactic_copy (trefines.refl _)))) (trefines.refl _)) ?_
  refine trefines.trans (asm_link_trefines _ _ _ _ _ _
    (rec_to_asm_trefines _ _ _ _ _ _ (rec_link_trefines _ _ _ _ _ _ (trefines.refl _)
      memmove_refines_spec)) (trefines.refl _)) ?_
  refine trefines.trans (asm_link_trefines _ _ _ _ _ _
    (rec_to_asm_trefines _ _ _ _ _ _ main_refines_spec) (trefines.refl _)) ?_
  simp only [both_dom]
  exact top_level_refines_spec

end Memmove

end DimSum.Examples
