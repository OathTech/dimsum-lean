module

public import DimSum.Pseudo

@[expose] public section

noncomputable section
namespace DimSumTest.Pseudo

open DimSum DimSum.ITree Iris Iris.BI Iris.BI.BigSepM Iris.Std Iris.Std.PartialMap
open Iris.Std.LawfulPartialMap
open scoped DimSum.Hotpot
local stepindex Nat

universe u
example : InStateLift.{u,u} := inferInstance
example : InStateLift.{u,u+1} := inferInstance

variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF]
local bi (IProp GF)

/-- Allocate the two halves for a singleton and update both before returning them. -/
theorem single_update (x y : Nat) (n : Namespace) (INV : Nat → IProp GF) :
    ⊢ |==> ∃ ig : InStateGlobalG.{0,0,_} GF Nat,
      ∃ hi : InStateG GF (p := ig.ins_global_pre) inState_id n INV,
        ins_state_interp (ig := ig) y ∗ @ins_token GF _ _ Nat Nat ig inState_id n INV hi y := by
  imod ins_init (H := InStateGlobalPreG1 GF Nat n INV) x with ⟨%ig,%he,hs,hm⟩
  have hk : ig.ins_global_pre.ins_global_invs !! n = some ⟨Nat,inState_id,INV⟩ := by
    rw [he]
    exact get?_insert_eq rfl
  icases bigSepM_lookup hk $$ hm with ⟨%hi,ht⟩
  imod ins_interp_set (ig := ig) (hi := hi) inState_id n INV y x (ins_get inState_id x) $$ hs ht with ⟨hs,ht⟩
  imodintro
  iexists ig,hi
  simp only [inState_id,id]
  iframe

-- The interpreter and the global state are recoverable from the table alone.
example (F : PseudoFn Nat Unit) [pg : PseudoGS.{0,0,2} GF F] :
    (inferInstance : ITreeGS GF (io_event Nat) Unit (pseudoE Nat Unit)) =
      pseudoGS_itreeGS GF Nat Unit F := rfl

example (F : PseudoFn Nat Unit) [pg : PseudoGS.{0,1,2} GF F] :
    (inferInstance : ITreeGS GF (io_event Nat) Unit (pseudoE Nat Unit)) =
      pseudoGS_itreeGS GF Nat Unit F := rfl

example (F : PseudoFn Nat Unit) [pg : PseudoGS.{0,0,2} GF F] :
    (inferInstance : InStateGlobalG.{0,0,2} GF Unit) = pg.pseudogs_ins_globalg := rfl

example (F : PseudoFn Nat Unit) [pg : PseudoGS.{0,0,2} GF F] :
    HasInsStateInterp (ig := pg.pseudogs_ins_globalg)
      (gs := (inferInstance : ITreeGS GF (io_event Nat) Unit (pseudoE Nat Unit))) := inferInstance

example (F G : PseudoFn Nat Unit) [pf : PseudoGS.{0,0,2} GF F] [pg : PseudoGS.{0,0,2} GF G] :
    (pseudoGS_itreeGS GF Nat Unit F).itree_state_interp = ins_state_interp (ig := pf.pseudogs_ins_globalg) ∧
    (pseudoGS_itreeGS GF Nat Unit G).itree_state_interp = ins_state_interp (ig := pg.pseudogs_ins_globalg) :=
  ⟨rfl,rfl⟩

-- Also exercise the upper component universe at the same ghost signature.
abbrev Big := ULift.{1} Unit
def getBig : InState Big Unit :=
  ⟨fun _ => .up (),fun _ _ => (),fun f s => by cases f (.up ()); rfl⟩

theorem upper_get {E : Type → Type 1} [gs : ITreeGS GF Nat Unit E]
    [ig : InStateGlobalG.{0,1,_} GF Unit] (n : Namespace) (INV : Big → IProp GF)
    [hi : InStateG GF getBig n INV] [hs : HasInsStateInterp.{0,0,1,1,1} (ig := ig) (gs := gs)]
    (π : DSHandler (GF := GF) true Src (mtrans (itree_mod_lang Big (gs := gs))))
    (Φ : itree E Big → IProp GF) (x : Big) :
    ⊢ ins_token.{0,1,1} (ig := ig) (n := n) (INV := INV) getBig x -∗ (ins_token.{0,1,1} (ig := ig) (n := n) (INV := INV) getBig x -∗ Φ (Ret x)) -∗
      SRC (@getInS Big Unit E gs.itreegs_stateE getBig) @ π {{ Φ }} :=
  sim_gen_getInS getBig n INV Src π Φ x

example [ig : InStateGlobalG.{0,0,_} GF Nat] (n : Namespace) (INV : Nat → IProp GF)
    [hi : InStateG GF inState_id n INV] (x : Nat) :
    ⊢ ins_token (GF := GF) inState_id x -∗ ins_token (GF := GF) inState_id x := by
  iintro h
  iexact h

-- Supplying either key should select the complete entry even with a competing instance.
theorem chooseEntries [ig : InStateGlobalG.{0,0,2} GF Unit]
    (P Q : Unit → IProp GF) [InStateG GF inState_id [] P]
    [InStateG GF inState_id [.xH] Q] :
    ins_inv (S := Unit) (GF := GF) (n := []) inState_id =
      ins_inv (S := Unit) (GF := GF) (n := []) (INV := P) inState_id ∧
    ins_inv (S := Unit) (GF := GF) (n := [.xH]) inState_id =
      ins_inv (S := Unit) (GF := GF) (n := [.xH]) (INV := Q) inState_id ∧
    ins_inv (S := Unit) (GF := GF) (INV := P) inState_id =
      ins_inv (S := Unit) (GF := GF) (n := []) (INV := P) inState_id ∧
    ins_inv (S := Unit) (GF := GF) (INV := Q) inState_id =
      ins_inv (S := Unit) (GF := GF) (n := [.xH]) (INV := Q) inState_id :=
  ⟨rfl,rfl,rfl,rfl⟩

#print axioms chooseEntries
#print axioms sel_checkI_true
#print axioms sim_gen_sel_select_or
#print axioms ins_names_alloc
#print axioms ins_col_open
#print axioms ins_col_close
#print axioms ins_interp_get
#print axioms ins_interp_set
#print axioms ins_init
#print axioms sim_gen_getInS
#print axioms sim_gen_setInS
#print axioms sim_gen_pseudo_call
#print axioms sim_gen_pseudo_init
#print axioms pseudo_waiting_intro
#print axioms sim_gen_pcall_ext
#print axioms sim_gen_pcall_int
#print axioms single_update
#print axioms upper_get

end DimSumTest.Pseudo
