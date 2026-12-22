module

public import DimSum.Examples.Iris.RecToAsm

@[expose] public section

noncomputable section
namespace DimSumTest.Hotpot.RecToAsm
open DimSum DimSum.Examples DimSum.IrisAdapter Iris Iris.Std Iris.ORA Iris.BI Iris.Std.PartialMap
open scoped DimSum.Hotpot
local stepindex Nat
attribute [local instance] default_rec_label_params

abbrev combined := toBundled («dimsumΣ».{1} ++
  («asmΣ».{2} ++ («recΣ».{2} ++ «satLiftΣ».{0,2} rec_to_asmUR)))

example : DimsumPreG combined := inferInstance
example : AsmPreGS combined := inferInstance
example : RecPreGS combined := inferInstance
example : SatG combined rec_to_asmUR := inferInstance
example (x : rec_to_asmUR) : CoreCancelable x := inferInstance

local bi (IProp combined)
local notation "SP" => Ident.ofString "SP"

/-- Allocate both languages, initialize the wrapper and transfer the whole stack to assembly. -/
theorem initialize_stack (fns : GMap Ident FnDef) (instrs : GMap Int asm_instr) (regs : GMap Ident Int)
    (ssz : Nat) :
    ⊢ |==> ∃ (gr : RecGS combined) (ga : AsmGS combined) (γ : SatName rec_to_asmUR),
      @rec_fn_auth _ combined gr fns ∗ @asm_instrs_auth combined ga instrs ∗
      @asm_reg_auth combined ga regs ∗ @reg_col combined ga touched_registers regs ∗
      @asm_mem_inv combined ga (r2a_mem_stack_mem (regs !!! SP) ssz) ∗
      @asm_mem_stack combined ga (regs !!! SP) ssz ∗ @r2a_exchange combined _ ga gr γ [] := by
  let mem := r2a_mem_stack_mem (regs !!! SP) ssz
  imod recgs_alloc fns with ⟨%gr,hh,hf⟩
  letI : RecGS combined := gr
  imod asmgs_alloc touched_registers regs instrs NoDup_touched_registers with ⟨%ga,hm,ha,hi,hr⟩
  letI : AsmGS combined := ga
  imod sat_alloc_open _ (r2a_res_init mem ∅ ∅) with ⟨%γ,hγ,hmw,hstk,hhw,-⟩
  unfold r2a_heap_inv
  icases hhw with ⟨hhw,hinj⟩
  imod r2a_exchange_init γ mem $$ hh hm hγ hinj hhw hmw with ⟨hm,hex⟩
  ihave hstk := r2a_mem_stack_init ssz (regs !!! SP) $$ [hstk]
  · unfold r2a_mem_map
    iexact hstk
  imod r2a_exchange_stack_to_asm γ _ _ _ $$ hex hm hstk with ⟨hex,hm,hstk⟩
  imodintro
  iexists gr,ga,γ
  iframe

#print axioms r2a_exchange_heap_ptsto
#print axioms r2a_exchange_mem_ptsto
#print axioms r2a_exchange_alloc
#print axioms r2a_exchange_free
#print axioms r2a_exchange_close
#print axioms r2a_exchange_init
#print axioms tgt_asm_fn_prologue
#print axioms tgt_asm_fn_epilogue
#print axioms asm_fn_lookup_is_Some
#print axioms asm_fn_asm_instrs_auth
#print axioms rec_to_asmUR_core_cancelable
#print axioms r2a_waiting_tgt_intro_Return
#print axioms r2a_waiting_tgt_intro_Call
#print axioms r2a_tgt_out_Call
#print axioms r2a_tgt_out_Return
#print axioms r2a_exchange_stack_to_asm
#print axioms r2a_exchange_stack_from_asm
#print axioms asm_mem_stack_store_below_sp
#print axioms initialize_stack

end DimSumTest.Hotpot.RecToAsm
