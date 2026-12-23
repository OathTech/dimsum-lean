module

public import DimSum.Iris.ITree

@[expose] public section

noncomputable section
namespace DimSumTest.HotpotITree
open DimSum DimSum.ITree Iris Iris.BI
open scoped DimSum.Hotpot
local stepindex Nat

section Effects
universe u v e b
variable {GF : BundledGFunctors.{u,u,u}} {EV : Type e} {S : Type b} {E : Type b → Type v}
  [gs : ITreeGS GF EV S E]

example : (inferInstance : choiceE -< E) = gs.itreegs_choiceE := rfl
example : (inferInstance : visibleE EV -< E) = gs.itreegs_visibleE := rfl
example : (inferInstance : stateE S -< E) = gs.itreegs_stateE := rfl

example [ITreeGS GF EV S (choiceE +' E)] (X : Type b) :
    subevent (F := choiceE +' E) X (EDemonic X) = inl1 (EDemonic X) := rfl

end Effects

variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF]
local bi (IProp GF)

abbrev E := moduleE Nat Unit

-- The plain trigger interpretation used for the direct tree client in iris/pseudo.v.
local instance interpret (GF : BundledGFunctors.{2,2,2}) : ITreeGS GF Nat Unit E where
  itreegs_interp := trigger_h
  itreegs_visibleE := inferInstance
  itreegs_choiceE := inferInstance
  itreegs_stateE := inferInstance
  itreegs_visible_interp _ := rfl
  itreegs_demonic_interp _ := rfl
  itreegs_angelic_interp _ := rfl
  itreegs_get_state_interp := rfl
  itreegs_set_state_interp _ := rfl
  itree_state_interp _ := iprop(True)

local notation "Lang" => itree_mod_lang (GF := GF) (EV := Nat) (S := Unit) (E := E)

-- The handler was chosen for Unit, but the pending computation returns a Nat.
theorem silent_before_bind (π : DSHandler (GF := GF) true Src (mtrans (Lang Unit)))
    (a : itree E Nat) (Φ : itree E Nat → IProp GF) :
    ⊢ (|~[- @ π]~> sim_gen_expr (Λ := Lang Nat) π a Φ) -∗ sim_gen_expr (Λ := Lang Nat) π a Φ := by
  iintro h
  imod h with h
  iexact h

theorem choose_visible (π : DSHandler (GF := GF) true Src (mtrans (Lang Unit)))
    (Φ : itree E Unit → IProp GF) :
    ⊢ (∀ n, |~[(some n) @ π]~> Φ (Ret ())) -∗
      SRC (ITree.bind (angelic Nat) (fun n => visible n)) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_itree_bind
  iapply sim_src_angelic Nat π
  iintro %n
  iapply sim_gen_itree_norm
  iapply sim_gen_visible Src π
  simp only [ts_ord_later]
  iapply h $$ %n

theorem write_unit (π : DSHandler (GF := GF) true Tgt (mtrans (Lang Unit)))
    (Φ : itree E Unit → IProp GF) :
    ⊢ (▷ₒ Φ (Ret ())) -∗ TGT (modify_state (fun _ : Unit => ())) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_modify_state Tgt π
  iintro %s hs
  imodintro
  isplitl [hs]
  · cases s; iexact hs
  iexact h

#print axioms sim_gen_expr_itree_proper
#print axioms sim_gen_itree_norm
#print axioms sim_gen_itree_bind
#print axioms sim_gen_Tau
#print axioms sim_gen_visible_strong
#print axioms sim_gen_visible
#print axioms sim_gen_get_state
#print axioms sim_gen_set_state
#print axioms sim_gen_modify_state
#print axioms sim_gen_angelic
#print axioms sim_gen_demonic
#print axioms sim_tgt_nb
#print axioms sim_src_ub
#print axioms sim_gen_assume
#print axioms sim_gen_assert
#print axioms silent_before_bind
#print axioms choose_visible
#print axioms write_unit

end DimSumTest.HotpotITree
