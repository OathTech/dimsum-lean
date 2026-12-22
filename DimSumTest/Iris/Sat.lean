module

public import DimSum.Iris.Sat
public import DimSum.Stdpp

@[expose] public section

namespace DimSumTest.Sat

open DimSum DimSum.IrisAdapter Iris Iris.ORA Iris.BI
local stepindex Nat
universe u v

section signature
variable {M N : Type u} [UCMRA M] [UCMRA N]

example : SatG (toBundled («satΣ» M ++ «satΣ» N)) M := inferInstance
example : SatG (toBundled («satΣ» M ++ «satΣ» N)) N := inferInstance

example (X : Type 1) [UCMRA X] : GFunctor.{1,1,1} := by
  fail_if_success exact ⟨constOF (Auth X)⟩
  exact ⟨constantRF (Auth X)⟩

example (X : Type) [UCMRA X] :
    «satΣ» X = [⟨constOF (Auth X)⟩] :=
  congrArg (fun F => [F]) (constantRF_small (Auth X))

example (x : M) [CoreCancelable x] : CoreCancelable (some x) := inferInstance
example (a : DFrac) : CoreCancelable a := inferInstance
example (x : Auth M) [∀ m : M, CoreCancelable m] : CoreCancelable x := inferInstance
example (m : GMap Nat M) [∀ x : M, CoreCancelable x] : CoreCancelable m :=
  inferInstance

end signature

section clients
variable {GF : BundledGFunctors.{v,v,v}} {M : Type u} [UCMRA M] [SatG GF M]
local bi (IProp GF)

/-- The seal survives even full transparency in a separate module. -/
example (γ : SatName M) (P : UPred M) :
    (sat_embed (GF := GF) γ).weak_embed P = satI (GF := GF) γ P := by
  fail_if_success
    exact (fun _ : satI (GF := GF) γ P = satI_def (GF := GF) γ P => True.intro)
      (by with_unfolding_all rfl)
  rfl

example (γ : SatName M) (P : UPred M) :
    satI (GF := GF) γ P = satI_def (GF := GF) γ P := by
  fail_if_success rw [satI_unseal]
  rw [DimSum.satI_unseal]

example (γ : SatName M) (P : UPred M) :
    satI_def (GF := GF) γ P =
      iprop(∃ m : M, ⌜∃ hv, P.holds_unpacked 0 m hv⌝ ∗
        (⌜m ≼ unit⌝ ∨ constantOwn (A := Auth M) (g := SatG.sat_inG)
          γ.sat_name_name (◯ m))) :=
  satI_def_of_extension γ P _ fun _ hv =>
    ⟨fun ⟨_,hp⟩ => hp, fun hp => ⟨hv,hp⟩⟩

variable [ORA.Discrete M]

example (P F : UPred M) (hs : satisfiable iprop(P ∗ F)) :
    ⊢ |==> ∃ γ : SatName M, ⌈{sat (GF := GF) γ}⌉ ∗ ⌈P ∗ F @ᵂ sat (GF := GF) γ⌉ := by
  imod sat_alloc_closed (GF := GF) F with ⟨%γ,hc⟩
  imod hc $$ %P %hs with ⟨ht,hp⟩
  imodintro
  iexists γ
  simp only [Bool.cond_true]
  iframe

theorem open_close_open [∀ x : M, CoreCancelable x] (P : UPred M) (hs : satisfiable P) :
    ⊢ |==> ∃ γ : SatName M, ⌈{sat (GF := GF) γ}⌉ ∗ ⌈P @ᵂ sat (GF := GF) γ⌉ := by
  imod sat_alloc_open (GF := GF) P hs with ⟨%γ,ht,hp⟩
  ihave ⟨%F,hf,hc⟩ := sat_close (GF := GF) γ P $$ hp ht
  icases hf with %hf
  imod hc $$ %P %hf with ⟨ht,hp⟩
  imodintro
  iexists γ
  simp only [Bool.cond_false]
  iframe

end clients

example {M : Type 1} [UCMRA M] [ORA.Discrete M] [∀ x : M, CoreCancelable x]
    (P : UPred M) (hs : satisfiable P) :
    ⊢@{IProp (toBundled («satΣ» M))} |==> ∃ γ : SatName M,
      ⌈{sat γ}⌉ ∗ ⌈P @ᵂ sat γ⌉ :=
  open_close_open P hs

/-! The direct construction uses ordinary ownership. As in Rocq, the
instance assembled from it stays opaque to clients. The larger signature
stores exactly the same authoritative element at the singleton. -/

example {M : Type u} [UCMRA M] : SatG (toBundled («satΣ» M)) M := by
  let GF := toBundled («satΣ» M)
  fail_if_success
    have : «subG_satΣ» GF M = SatG.ofSubG M inferInstance := by with_unfolding_all rfl
  infer_instance

example {M : Type u} [UCMRA M] (γ : GName) (x : Auth M) :
    let GF := toBundled («satΣ» M);
    letI : SatG GF M := SatG.ofSubG M inferInstance
    constantOwn (GF := GF) (g := SatG.sat_inG (M := M)) γ x =
      iOwn (GF := GF) (F := constantRF (Auth M)) (E := (SatG.sat_inG (M := M)).elem) γ x := rfl

example {M : Type} [UCMRA M] (γ : GName) (x : Auth M) :
    let GF := toBundled («satLiftΣ».{0,2} M);
    constantOwn (GF := GF) (g := SatG.sat_inG (M := M)) γ x =
      iOwn (GF := GF) (F := constantRF (PUnit.{3} → Auth M))
        (E := (SatG.sat_inG (M := M)).elem) γ (fun _ => x) := rfl

#print axioms DimSum.«subG_satΣ»
#print axioms DimSum.IrisAdapter.ConstantG.store_updateP
#print axioms DimSum.IrisAdapter.ConstantG.store_update
#print axioms DimSum.IrisAdapter.constantOwn_and_total
#print axioms DimSum.IrisAdapter.constantOwn_updateP

#print axioms DimSum.view_updateP
#print axioms DimSum.core_cancelable_op
#print axioms DimSum.gmap_core_cancelable
#print axioms DimSum.view_core_cancelable
#print axioms DimSum.satI_def_of_extension
#print axioms DimSum.uPred_sep_holds
#print axioms DimSum.sat_mixin
#print axioms DimSum.sat_bupd
#print axioms DimSum.sat_alloc_open
#print axioms DimSum.sat_alloc_closed
#print axioms DimSum.sat_switch
#print axioms DimSum.sat_switch_sep
#print axioms DimSum.sat_switch_bupd
#print axioms DimSum.sat_close
#print axioms open_close_open

end DimSumTest.Sat
