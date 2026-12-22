module

public import DimSum.Iris.Spec

@[expose] public section

/-! Extra clients for the state allocation pattern in Echo. -/

noncomputable section
namespace DimSumTest.HotpotSpec

open DimSum DimSum.IrisAdapter Iris Iris.BI
open scoped DimSum.Hotpot
local stepindex Nat

variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF]
local bi (IProp GF)

theorem alloc_split (S : Type) [Inhabited S] (s : S) :
    ⊢ |==> ∃ gs : SpecGS S, @spec_state.{0,1} GF S gs _ s ∗ @spec_state.{0,1} GF S gs _ s := by
  imod mstate_var_alloc (ULift.{1} S) with ⟨%γ,h⟩
  imod mstate_var_split γ (.up s) $$ h with ⟨hl,hr⟩
  imodintro
  iexists (⟨⟨γ.mname_gname⟩⟩ : SpecGS S)
  simp only [spec_state,MName.up]
  iframe

abbrev Buffers := List Int × List Int

example : ⊢ |==> ∃ gs : SpecGS Unit,
    @spec_state.{0,1} GF Unit gs _ () ∗ @spec_state.{0,1} GF Unit gs _ () :=
  alloc_split _ _

example : ⊢ |==> ∃ gs : SpecGS Buffers,
    @spec_state.{0,1} GF Buffers gs _ ([],[]) ∗ @spec_state.{0,1} GF Buffers gs _ ([],[]) :=
  alloc_split _ _

example : DimSum.spec_inhabited Nat Buffers void = Hotpot.spec_inhabited Nat Buffers void := rfl
example : (default : spec Nat Buffers void) = TUb := rfl

theorem read_write [SpecGS Buffers]
    (π : DSHandler (GF := GF) true Src (spec_mod_lang (GF := GF) Nat Buffers).mtrans)
    (k : Unit → spec Nat Buffers void) (Φ : spec Nat Buffers void → IProp GF)
    (s s' : Buffers) :
    ⊢ spec_state.{0,1} s -∗ (spec_state.{0,1} s' -∗ SRC (k ()) @ π {{ Φ }}) -∗
      SRC (Spec.bind TGet (fun _ => Spec.bind (TPut s') k)) @ π {{ Φ }} := by
  iintro hs h
  iapply sim_gen_TGet _ π Φ s
  isplit
  · iexact hs
  simp only [ts_ord_later]
  iapply sim_gen_TPut k π Φ s s' $$ hs
  simp only [ts_ord_later]
  iexact h

#print axioms alloc_split
#print axioms read_write
#print axioms sim_gen_expr_spec_proper
#print axioms sim_gen_TVis_strong
#print axioms sim_gen_TVis
#print axioms sim_gen_TGet
#print axioms sim_gen_TPut
#print axioms sim_tgt_SAll
#print axioms sim_src_SAll
#print axioms sim_tgt_SExist
#print axioms sim_src_SExist
#print axioms sim_tgt_TNb_end
#print axioms sim_src_TUb_end
#print axioms sim_src_TAssertOpt

end DimSumTest.HotpotSpec
