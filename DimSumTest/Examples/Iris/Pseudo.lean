module

public import DimSum.Examples.Iris.Pseudo

@[expose] public section

noncomputable section
namespace DimSumTest.Hotpot.Pseudo
open DimSum DimSum.IrisAdapter DimSum.Examples DimSum.ITree Iris Iris.Std Iris.BI Iris.ORA
open scoped DimSum.Hotpot
local stepindex Nat
attribute [local instance] default_rec_label_params

variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF] [ConstantG GF heapUR]
    {S : Type} (heapI : InState HeapState S) [PseudoRecGS GF heapI]
local bi (IProp GF)
local notation "Lang" => pseudorec_mod_lang (GF := GF) heapI RecVal
local notation "Own" => pseudorec_own (GF := GF) heapI
local notation "Inv" => pseudorec_ins (GF := GF) heapI

theorem write_read {ts : TgtSrc} (π : DSHandler (GF := GF) true ts (mtrans Lang)) (l : Loc) (v w : RecVal) :
    ⊢ Inv -∗ l ↦[Own] v -∗
      WP (rec_store heapI l w) @ π {{ x,
        WP (rec_load heapI l) @ π {{ y, ⌜y = x⌝ ∗ Inv ∗ l ↦[Own] w }} }} := by
  iintro h hl
  iapply sim_gen_rec_store w l v $$ h hl
  iintro h hl
  iapply sim_gen_rec_load π l w $$ h hl
  iintro h hl
  iframe
  ipureintro
  rfl

#print axioms sim_gen_rec_pseudo_init
#print axioms rec_pseudo_waiting_intro
#print axioms sim_gen_rec_call_ext
#print axioms sim_gen_rec_call_int
#print axioms sim_gen_rec_store_big
#print axioms sim_gen_rec_alloc
#print axioms sim_src_rec_scramble_heap
#print axioms sim_src_rec_valid
#print axioms write_read
#print axioms echo_pseudo_refines_echo_itree
#print axioms echo_itree_refines_echo_pseudo
#print axioms sim_tgt_echo_spec
#print axioms sim_src_echo_spec
#print axioms sim_echo_itree_spec
#print axioms echo_pseudo_refines_echo_pseudo_spec
#print axioms echo_pseudo_refines_echo_pseudo

end DimSumTest.Hotpot.Pseudo
