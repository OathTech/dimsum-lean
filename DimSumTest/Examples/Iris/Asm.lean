module

public import DimSum.Examples.Iris.Asm
public import DimSum.Examples.Iris.Rec
public import Iris.Instances.Lib.GhostMap

@[expose] public section

noncomputable section
namespace DimSumTest.Hotpot.Asm
open DimSum DimSum.Examples Iris Iris.Std Iris.BI Iris.ORA Iris.Std.PartialMap
open DimSum.IrisAdapter
open scoped DimSum.Hotpot
local stepindex Nat
attribute [local instance] default_rec_label_params

abbrev combined := toBundled («dimsumΣ».{1} ++ («asmΣ».{2} ++ «recΣ».{2}))
example : DimsumPreG combined := inferInstance
example : RecPreGS combined := inferInstance
example : AsmPreGS combined := inferInstance
example : GhostMap.GhostMapG combined Ident Int (GMap Ident) := by
  fail_if_success let _ := Iris.GhostMapG combined Ident Int (GMap Ident)
  exact AsmPreGS.asm_reg_mapsto_ghost_map_preG

example [AsmGS combined] : asm_reg_mapsto (GF := combined) = asm_reg_mapsto_def := by
  fail_if_success with_unfolding_all rfl
  fail_if_success exact asm_reg_mapsto_unseal
  exact DimSum.Examples.asm_reg_mapsto_unseal

example [AsmGS combined] : asm_instrs_mapsto (GF := combined) = asm_instrs_mapsto_def := by
  fail_if_success with_unfolding_all rfl
  fail_if_success exact asm_instrs_mapsto_unseal
  exact DimSum.Examples.asm_instrs_mapsto_unseal

variable [DimsumGS combined] [AsmGS combined] {ts : TgtSrc}
local bi (IProp combined)
local notation "Lang" => asm_mod_lang (GF := combined)
local notation "PC" => Ident.ofString "PC"
local notation "SP" => Ident.ofString "SP"

omit [DimsumGS combined] in
theorem learn_pair (a b : Int) :
    ⊢ PC ↦ᵣ a -∗ SP ↦ᵣ b -∗ learn_regs (fun regs => regs !!! PC = a ∧ regs !!! SP = b ∧ True) := by
  iintro ha hb
  iapply learn_regs_reg PC $$ ha
  iapply learn_regs_reg SP $$ hb
  iapply learn_regs_done

theorem increment_pc (π : DSHandler (GF := combined) true ts (mtrans Lang)) (es : asm_instr) (pc : Int) :
    ⊢ PC ↦ᵣ pc -∗ (▷ₒ? ts (PC ↦ᵣ (pc+1) -∗ WP es @ π {{ - }})) -∗
      WP (WriteReg PC (fun regs => regs !!! PC + 1) :: es) @ π {{ - }} := by
  iintro hpc hs
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  imod hs with hs
  iintro %regs %hp
  rw [hp.1]
  iexact hs

example (π : DSHandler (GF := combined) true ts (mtrans Lang)) : IProp combined :=
  {{[ ret, ret (1 : Int) ]}} ⋅ @ π {{[ v, PC ↦ᵣ v ]}}

example [RecGS combined] (π : DSHandler (GF := combined) true ts (mtrans (rec_mod_lang (GF := combined)))) :
    IProp combined :=
  {{[ es ret, ⌜es = []⌝ ∗ ret (1 : Int) ]}} PC @ π {{[ a v, ⌜v = ValNum a⌝ ]}}

#print axioms GhostMap.ghost_map_alloc
#print axioms GhostMap.ghost_map_lookup
#print axioms GhostMap.ghost_map_update
#print axioms asm_reg_auth_scramble_update
#print axioms asm_instrs_big_lookup_deep'
#print axioms learn_regs_elim
#print axioms reg_col_acc_sublist_tmp
#print axioms asmgs_alloc
#print axioms sim_gen_asm_init
#print axioms sim_gen_asm_waiting_intro_Jump
#print axioms sim_gen_asm_Jump_external_post
#print axioms sim_gen_asm_ReadMem
#print axioms sim_gen_asm_WriteMem
#print axioms sim_tgt_asm_Syscall
#print axioms asm_link_waiting_intro_Jump
#print axioms asm_link_waiting_intro_SyscallRet
#print axioms asm_link_left_handler_Jump_right
#print axioms asm_link_right_handler_Syscall
#print axioms learn_pair
#print axioms increment_pc

end DimSumTest.Hotpot.Asm
