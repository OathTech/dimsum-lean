module

public import DimSum.Examples.Iris.Rec

@[expose] public section

noncomputable section
namespace DimSumTest.Hotpot.Rec
open DimSum DimSum.Examples Iris Iris.Std Iris.BI Iris.ORA Iris.Std.PartialMap
open scoped DimSum.Hotpot
local stepindex Nat
attribute [local instance] default_rec_label_params

variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF] [RecGS GF]
local bi (IProp GF)
local notation "Lang" => rec_mod_lang (GF := GF)

-- Preserve the updated cell across two expression proofs for either polarity.
theorem write_read {ts : TgtSrc} (π : DSHandler (GF := GF) true ts (mtrans Lang)) (l : Loc) (v w : RecVal) :
    ⊢ l ↦ v -∗
      WP (Store (Val (ValLoc l ())) (Val w)) @ π {{ x,
        ⌜x = Val w⌝ ∗ WP (Load (Val (ValLoc l ()))) @ π {{ y, ⌜y = x⌝ ∗ l ↦ w }} }} := by
  iintro hl
  iapply sim_gen_rec_Store π _ l () v w $$ hl
  iintro hl
  imodintro
  isplitr
  · ipureintro; rfl
  iapply sim_gen_rec_Load π _ l () w $$ hl
  iintro hl
  imodintro
  isplitr
  · ipureintro; rfl
  iexact hl

theorem let_add {ts : TgtSrc} (π : DSHandler (GF := GF) true ts (mtrans Lang)) (x : Ident) (n : Int) :
    ⊢ WP (LetE x (Val (ValNum n)) (BinOp (Var x) AddOp (Val (ValNum 1)))) @ π
      {{ y, ⌜y = Val (ValNum (n+1))⌝ }} := by
  iapply sim_gen_rec_LetE π
  imodintro
  simp only [subst,ite_true]
  iapply sim_gen_rec_BinOp π _ _ _ (ValNum (n+1)) AddOp rfl
  imodintro
  ipureintro
  rfl

theorem overlap (fs_l fs_r : GSet Ident) (f : Ident) (vs : List RecVal)
    (cs : List SeqProductCase) (h : HeapState) (hboth : f ∈ fs_l ∧ f ∈ fs_r) :
    linkFunctionalF (rec_link_filter fs_l fs_r) none cs (ERCall f vs h ()) =
      some ((some SPLeft, none :: cs), ERCall f vs h ()) := by
  change rec_link_filterF fs_l fs_r none cs (ERCall f vs h ()) = _
  simp [rec_link_filterF,hboth.1,guard]

#print axioms rec_hoare_wand
#print axioms sim_src_TCallRet
#print axioms sim_tgt_TCallRet
#print axioms sim_gen_rec_Waiting_raw
#print axioms sim_gen_rec_Call_external
#print axioms rec_gen_waiting_mod_intro_Call
#print axioms rec_gen_waiting_mod_intro_Return
#print axioms sim_tgt_rec_Call_internal
#print axioms sim_tgt_rec_AllocA
#print axioms sim_tgt_rec_init
#print axioms sim_src_rec_Call_internal
#print axioms sim_src_rec_AllocA
#print axioms sim_src_rec_init
#print axioms sim_gen_rec_link_init
#print axioms tgt_rec_link_waiting_intro_Call
#print axioms src_rec_link_waiting_intro_Return
#print axioms rec_link_left_handler_Call_right
#print axioms rec_link_right_handler_Return_external
#print axioms write_read
#print axioms let_add
#print axioms overlap

end DimSumTest.Hotpot.Rec
