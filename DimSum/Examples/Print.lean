/-
DimSum, dimsum_examples/print.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
public import DimSum.SpecMod
public import DimSum.Examples.Asm

/-! The three-instruction routine for the print syscall and its specification. -/

@[expose] public section

namespace DimSum.Examples

open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap
local prefix:max "ι" => Ident.ofString
local notation "Regs" => GMap Ident Int
local notation "Mem" => GMap Int (Option Int)
local notation "PC" => ι"PC"
local notation "LR" => ι"R30"
local notation "R0" => ι"R0"
local notation "R8" => ι"R8"

@[rocq_alias dimsum.examples.print.__NR_PRINT]
def NR_PRINT : Int := 8

@[rocq_alias dimsum.examples.print.print_addr]
def print_addr : Int := 500

@[rocq_alias dimsum.examples.print.print_args]
def print_args (z : Int) (args : List Int) : Prop :=
  args.length = syscall_arg_regs.length ∧ args[0]? = some z ∧ args[8]? = some NR_PRINT

@[rocq_alias dimsum.examples.print.print_asm]
def print_asm : GMap Int asm_instr :=
  deep_to_asm_instrs print_addr [Amov R8 NR_PRINT,Asyscall,Aret]

@[rocq_alias dimsum.examples.print.print_spec]
def print_spec : spec asm_event Unit void :=
  Spec.forever (
    Spec.bind (TReceive (fun x : Regs × Mem => (Incoming,EAJump x.1 x.2))) fun x =>
    Spec.bind (TAssume (x.1 !!! PC = print_addr)) fun _ =>
    Spec.bind (TAssume (print_asm !! (x.1 !!! LR) = none)) fun _ =>
    Spec.bind (TExist (List Int)) fun args =>
    Spec.bind (TAssert (print_args (x.1 !!! R0) args)) fun _ =>
    Spec.bind (TVis (Outgoing,EASyscallCall args x.2)) fun _ =>
    Spec.bind (TReceive (fun y : Int × Mem => (Incoming,EASyscallRet y.1 y.2))) fun y =>
    TVis (Outgoing,EAJump (<[PC := x.1 !!! LR]>(<[R0 := y.1]>(<[R8 := NR_PRINT]>x.1))) y.2))

private theorem read_same {r : Ident} {rs : Regs} {v : Int} : (<[r := v]>rs) !!! r = v := by
  unfold getD
  rw [get?_insert_eq rfl]
  rfl

private theorem read_ne {r j : Ident} {rs : Regs} {v : Int} (h : r ≠ j) :
    (<[r := v]>rs) !!! j = rs !!! j := by
  unfold getD
  rw [get?_insert_ne h]

private def print_inv (_ : Ordinal.{1}) (a : AsmState.{1}) (s : SpecState asm_event Unit) :=
  s.1 ≈ print_spec ∧ a.asm_cur_instr = AWaiting ∧ a.asm_instrs = print_asm

@[rocq_alias dimsum.examples.print.print_asm_refines_spec]
theorem print_asm_refines_spec :
    trefines (asm_mod print_asm) (spec_mod print_spec ()) := by
  apply tsim_implies_trefines
  intro n
  change asm_init print_asm ⪯{asm_trans,spec_trans asm_event Unit,n,false} (print_spec,())
  refine tsim_remember print_inv _ _ _ _
    ⟨spec_equiv_equiv.refl _,rfl,rfl⟩ (fun _ _ _ _ _ h => h) ?_
  rintro k _ ih ⟨_,_,_,_⟩ ⟨t,_⟩ ⟨ht,rfl,rfl⟩
  apply (tsim_spec_r_proper asm_event Unit asm_trans k false rfl rfl
    (σ := (t,())) (τ := (print_spec,())) ⟨ht,rfl⟩).mpr
  unfold print_spec TReceive
  tstep_i
  intro p ins rs m _ _
  tstep_s
  clear_spec
  tstep_s
  refine ⟨(rs,m),?_⟩
  clear_spec
  tstep_s
  refine ⟨rfl,?_⟩
  clear_spec
  tstep_s
  intro hpc
  clear_spec
  tstep_s
  intro hlr
  clear_spec
  tstep_i
  rintro p rfl
  rw [hpc,print_asm,deep_to_asm_instrs_lookup_nat 0 _ _ _ (by omega)]
  simp only [List.getElem?_cons_zero,Option.map_some,deep_to_asm_instr]
  tstep_i
  tstep_i
  tstep_i
  rintro p rfl
  simp (disch := decide) only [read_same,read_ne,hpc,op_lookup]
  rw [deep_to_asm_instrs_lookup_nat 1 _ _ _ (by omega)]
  simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,deep_to_asm_instr]
  tstep_i
  tstep_s
  refine ⟨extract_syscall_args (<[PC := print_addr+1]>(<[R8 := NR_PRINT]>rs)),?_⟩
  clear_spec
  tstep_s
  refine ⟨?_,?_⟩
  · refine ⟨List.length_map ..,?_,?_⟩
    · change some ((<[PC := print_addr+1]>(<[R8 := NR_PRINT]>rs)) !!! R0) = _
      simp (disch := decide) only [read_ne]
    · change some ((<[PC := print_addr+1]>(<[R8 := NR_PRINT]>rs)) !!! R8) = _
      simp (disch := decide) only [read_ne,read_same]
  clear_spec
  tstep_s
  refine ⟨rfl,?_⟩
  clear_spec
  tstep_i
  intro ret m'
  tstep_s
  refine ⟨(ret,m'),?_⟩
  clear_spec
  tstep_s
  refine ⟨rfl,?_⟩
  clear_spec
  tstep_i
  tstep_i
  rintro p rfl
  simp (disch := decide) only [read_same,read_ne]
  rw [deep_to_asm_instrs_lookup_nat 2 _ _ _ (by omega)]
  simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,deep_to_asm_instr]
  tstep_i
  tstep_i
  rintro p rfl
  simp (disch := decide) only [read_same,read_ne]
  rw [← print_asm,hlr]
  tstep_s
  rw [insert_insert_same,insert_insert_comm (show PC ≠ R0 by decide),insert_insert_same]
  refine ⟨rfl,?_⟩
  intro t' ht'
  exact ih k _ _ (o_le.refl _) ⟨ht',rfl,rfl⟩

end DimSum.Examples
