module

public import DimSum.Examples.RecToAsm2
public import DimSumTest.Iris.Stock
public import DimSum.Iris.Adapter.BigOp

@[expose] public section

noncomputable section
namespace DimSumTest.RecToAsm2
open DimSum DimSum.Examples DimSum.IrisAdapter Iris Iris.Std Iris.Std.PartialMap Iris.BI Iris.ORA
local stepindex Nat
attribute [local instance] default_rec_label_params

theorem f2i_dist_eq (n : Nat) (x y : GMap Ident Int) : x ≡{n}≡ y ↔ x = y :=
  ⟨fun h => OFE.Discrete.discrete h,fun h => h.dist⟩

-- Cancellation of the entire product is needed when closing either wrapper.
theorem wrapper_cancel (x : rec_to_asmUR) : CoreCancelable x :=
  prod_total_core_cancelable x (h₂ := prod_total_core_cancelable _ (h₂ := prod_total_core_cancelable _))

abbrev sigR2A := DimSumTest.Stock.combined rec_to_asmUR

example : DimsumPreG sigR2A := inferInstance
example : SatG sigR2A rec_to_asmUR := inferInstance

theorem reopen (P : UPred rec_to_asmUR) (hs : satisfiable P) :
    ⊢@{IProp sigR2A} |==> ∃ γ : SatName rec_to_asmUR, ⌈{sat γ}⌉ ∗ ⌈P @ᵂ sat γ⌉ := by
  letI := wrapper_cancel
  exact DimSumTest.Stock.reopen P hs

-- frame_here_absorbing leaves True after framing a cell in r2a_mem_uninit_trade.
example : (emp : UPred rec_to_asmUR) = iprop(True) := by
  fail_if_success rfl
  exact true_emp.symm.to_eq

section Trade
variable {GF : BundledGFunctors.{2,2,2}} [SatG GF rec_to_asmUR]
  (γ₁ γ₂ : SatName rec_to_asmUR)
local bi (IProp GF)

theorem trade_lookup (f2i : GMap Ident Int) (f : Ident) (i : Int) :
    ⊢ r2a_f2i_trader (sat γ₁) (sat γ₂) -∗ ⌈r2a_f2i_full f2i @ᵂ sat γ₂⌉ -∗
      ⌈r2a_f2i_incl (<[f := i]>∅) ∅ @ᵂ sat γ₁⌉ -∗ ⌜f2i !! f = some i⌝ := by
  iintro ht hf hi
  ihave hi := r2a_f2i_trade_incl (sat (GF := GF) γ₁) (sat γ₂) _ _ $$ ht hi
  ihave %he := r2a_f2i_full_singleton f2i f i ∅ $$ hf hi
  ipureintro
  exact he

end Trade

#print axioms f2i_dist_eq
#print axioms wrapper_cancel
#print axioms reopen
#print axioms trade_lookup
#print axioms DimSum.Examples.r2a_shared_alloc_big
#print axioms DimSum.Examples.r2a_shared_lookup_big
#print axioms DimSum.Examples.r2a_f2i_incl_union
#print axioms DimSum.Examples.f2i_fns_ins_wf_not_in_ins
#print axioms DimSum.Examples.f2i_fns_ins_wf_not_in_fns

section Blocks
local bi (UPred rec_to_asmUR)

example (m : GMap Int Int) :
    r2a_mem_map (PartialMap.map some m) = ([∗map] k ↦ v ∈ m, k ↦m (some v)) := by
  fail_if_success exact BigSepM.bigSepM_map (f := some)
  exact bigSepM_fmap some (fun k v => iprop(k ↦m v)) m

-- Return the first block while the second remains borrowed. The list need not be sorted.
theorem return_out_of_order (p q : Prov) (a b : Int) (rem : List Prov)
    (hp : p ∉ rem) (hq : q ∉ p :: rem) :
    ⊢ r2a_in_inj rem -∗ r2a_shared p a -∗ r2a_shared q b -∗ r2a_in_inj rem := by
  iintro hi #hp #hq
  ihave ⟨%bi,%bs,hi,hb,hm,hv⟩ := r2a_in_inj_borrow p a rem hp $$ hi hp
  ihave ⟨%ci,%cs,hi,hc,hn,hw⟩ := r2a_in_inj_borrow q b _ hq $$ hi hq
  ihave hi := r2a_in_inj_return 1 p bi bs a (q::p::rem) rfl $$ hi hp hb hm hv
  rw [show (q::p::rem).eraseIdx 1 = q::rem from rfl]
  iapply r2a_in_inj_return0 q ci cs b rem $$ hi hq hc hn hw

#print axioms return_out_of_order
#print axioms DimSum.Examples.r2a_in_inj_inv_split
#print axioms DimSum.Examples.r2a_in_inj_inv_combine
#print axioms DimSum.Examples.r2a_in_inj_lookup
#print axioms DimSum.Examples.r2a_in_inj_update
#print axioms DimSum.Examples.r2a_in_inj_share
#print axioms DimSum.Examples.r2a_in_inj_free

end Blocks

section Stack
local bi (UPred rec_to_asmUR)

-- Guard length stays folded until the explicit unlock step.
example : locked Int.toNat GUARD_PAGE_SIZE = 4096 := by
  fail_if_success rfl
  rw [← lock]
  rfl

example (sp : Int) (mem : GMap Int (Option Int)) :
    ⊢ r2a_mem_inv sp 0 mem -∗ ⌜mem !! (sp - GUARD_PAGE_SIZE) = some none⌝ :=
  r2a_guard_page_lookup _ _ _ _ (by unfold GUARD_PAGE_SIZE; omega)

theorem alloc_delete (n sp : Int) (ssz : Nat) (mem : GMap Int (Option Int)) (v : Int)
    (he : mem !! (sp - n) = some (some v)) (hn : 0 ≤ n ∧ n ≤ GUARD_PAGE_SIZE) :
    ⊢ r2a_mem_inv sp ssz mem ==∗ r2a_mem_inv sp ssz mem := by
  iintro hi
  imod r2a_mem_alloc n sp ssz mem v he hn $$ hi with ⟨%h,hi,ht⟩
  imod r2a_mem_delete n mem (sp - n) (ssz - n.toNat) hn.1 $$ hi ht with hi
  rw [show sp - n + n = sp by omega,show ssz - n.toNat + n.toNat = ssz by omega]
  imodintro
  iexact hi

#print axioms alloc_delete
#print axioms DimSum.Examples.r2a_mem_stack_trade
#print axioms DimSum.Examples.r2a_mem_uninit_alt1
#print axioms DimSum.Examples.r2a_mem_uninit_alt2
#print axioms DimSum.Examples.r2a_mem_range
#print axioms DimSum.Examples.r2a_mem_update_big
#print axioms DimSum.Examples.r2a_mem_delete_big

end Stack

section Initial
local bi (UPred rec_to_asmUR)

theorem args_roundtrip (o : Nat) (vs : List RecVal) (rs : GMap Ident Int) :
    r2a_args o vs rs ⊣⊢
      ∃ avs, ⌜r2a_args_pure o avs rs⌝ ∗ [∗list] _i ↦ v;av ∈ vs;avs, r2a_val_rel v av := by
  refine ⟨wand_entails (r2a_args_elim o vs rs),?_⟩
  iintro ⟨%avs,%hp,hv⟩
  iapply r2a_args_intro o vs avs rs hp $$ hv

-- Both resources allocated by the wrapper can be opened under the Hotpot embedding.
theorem open_resources (mem : GMap Int (Option Int)) (h : HeapState) (f2i : GMap Ident Int) :
    ⊢@{IProp sigR2A} |==> ∃ γ : SatName rec_to_asmUR, ⌈{sat γ}⌉ ∗
      ⌈r2a_memUR_inv mem ∗ r2a_mem_map mem ∗ r2a_heap_inv h ∗
        ([∗map] p ↦ b ∈ h_blocks h, p ↦∗h b) ∗ r2a_f2i_full f2i @ᵂ sat γ⌉ :=
  reopen _ (r2a_res_init mem h f2i)

#print axioms args_roundtrip
#print axioms open_resources
#print axioms DimSum.Examples.r2a_share
#print axioms DimSum.Examples.r2a_heap_alloc_shared
#print axioms DimSum.Examples.r2a_heap_free_list_shared
#print axioms DimSum.Examples.r2a_heap_update_shared
#print axioms DimSum.Examples.r2a_res_init
#print axioms DimSum.Examples.r2a_mem_stack_init

end Initial

section Wrapper
variable (ins : GSet Int) (s : RecToAsmState)

-- The two quantifier interpretations of a forbidden incoming syscall.
example (mem : GMap Int (Option Int)) (args : List Int) (Q) :
    ¬ pp_to_ex (rec_to_asm_pre ins (EASyscallCall args mem) s) Q := by
  simp [rec_to_asm_pre,pp_to_ex]

example (mem : GMap Int (Option Int)) (r : Int) (Q) :
    pp_to_all (rec_to_asm_pre ins (EASyscallRet r mem) s) Q := by
  simp [rec_to_asm_pre,pp_to_all]

-- Enter the left component from outside and then call the right component.
example (a b : Int) (rs : GMap Ident Int) (xs ys : GSet Int)
    (ha : a ∉ xs ∧ a ∉ ys) (hb : b ∈ xs) :
    rec_to_asm_combine_stacks xs ys (some SPRight) [some SPLeft,none]
      [R2AI false a rs] [R2AI true b rs,R2AI false a rs] [R2AI false b rs] :=
  RAC_cons (ret := b) (rs := rs)
    (RAC_cons (ret := a) (rs := rs) (s' := some SPLeft) RAC_nil (by decide) rfl rfl rfl ha)
    (by decide) rfl rfl rfl hb

#print axioms DimSum.Examples.rec_to_asm_trefines
#print axioms DimSum.Examples.rec_to_asm_combine

end Wrapper

#print axioms DimSum.Examples.rec_to_asm_proof

end DimSumTest.RecToAsm2
