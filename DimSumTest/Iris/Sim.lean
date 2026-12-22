import DimSum.Iris.Sim

/-! Additional Lean clients for state ownership, updates and adequacy. -/

noncomputable section
namespace DimSumTest.Sim

open DimSum DimSum.IrisAdapter Iris Iris.BI Iris.ORA
local stepindex Nat
universe s

example : ({{ (x : Nat) y z _ _, x + y + z }}) 1 2 3 true false = 6 := rfl

example : DimsumPreG (toBundled «dimsumΣ».{1}) := inferInstance

section combined
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} {S : Type s} [DimsumPreG GF]
local bi (IProp GF)

def ChangeHalf (GF : BundledGFunctors.{s+1,s+1,s+1}) [DimsumPreG GF] (x y : S) : Prop :=
  ∀ [InvGS GF] [OrdLaterGS GF] (γ : MName S), ⊢ γ ⤳ x ={⊤}=∗ ▷ₒ (γ ⤳ y)

theorem changeHalf_iff (x y : S) : ChangeHalf GF x y ↔ x = y := by
  constructor
  · intro hup
    letI : Inhabited S := ⟨x⟩
    let n : OrdinalMax.{s} := OrdMax (oChoice S fun _ => oS oO)
    let n' : OrdinalMax.{s} := OrdMax oO
    have hle : n' ⊆ n := o_le.O
    have hlt : ord_max_lt n' n := o_le.choice_r x (.S_S .O)
    apply pure_soundness (PROP := IProp GF)
    apply fupd_finally_soundness .hasLC 0 ⊤
    iintro %inv -
    imod ord_later_alloc n with ⟨%ord,ha⟩
    imod mstate_var_alloc S with ⟨%γ,hfull⟩
    imod mstate_var_split γ x $$ hfull with ⟨hkeep,hx⟩
    imod hup γ $$ hx with hp
    imod ord_later_elim (γ ⤳ y) iprop(⌜x = y⌝) n $$ hp ha [hkeep] with %heq
    · iintro ha
      imod ord_later_update n n' hle $$ ha with ha
      imodintro
      iexists n'
      iframe ha
      isplit
      · ipureintro
        exact hlt
      iintro - hy
      imodintro
      icases mstate_var_merge $$ hkeep hy with ⟨$, -⟩
    ipureintro
    exact heq
  · rintro rfl inv ord γ
    iintro h
    imodintro
    iapply ord_later_intro $$ h

theorem cannot_replace_empty : ¬ ChangeHalf (toBundled «dimsumΣ».{1}) (S := Type) Empty Unit := by
  intro h
  exact (cast ((changeHalf_iff Empty Unit).mp h).symm ()).elim

example (x : Type) : ChangeHalf (toBundled «dimsumΣ».{1}) x x := (changeHalf_iff x x).mpr rfl

end combined

#print axioms DimSum.mstate_var_merge
#print axioms DimSum.mstate_var_split
#print axioms DimSum.bi_loop_strong_ind
#print axioms DimSum.bi_loop_ind_fixed
#print axioms DimSum.bi_loop_coind
#print axioms DimSum.IrisAdapter.singleton_updateP
#print axioms DimSum.IrisAdapter.fupd_finally_soundness
#print axioms changeHalf_iff
#print axioms cannot_replace_empty

/-! A target and source take one visible step, then both stop.
The state level is strictly larger than the event level. -/

inductive Phase : Type 1 where
  | ready
  | done

open Phase

abbrev oneStep : ModTrans.{1,0} Unit :=
  ⟨fun (x : Phase) κ p => x = ready ∧ κ = some () ∧ p = (· = done)⟩

instance : VisNoAng oneStep where
  vis_no_all _ _ _ h := by
    obtain ⟨_,_,rfl⟩ := h
    exact ⟨done,fun _ => .rfl⟩

section
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF]
local bi (IProp GF)

theorem stop : ⊢ done ⪯{oneStep,oneStep} done := by
  iapply (sim_unfold (mt := oneStep) (ms := oneStep) done done).mpr
  unfold sim_pre
  iapply sim_tgt_step_end
  iintro %κ %p %h
  cases h.1

theorem visible : ⊢ ready ⪯{oneStep,oneStep} ready := by
  iapply (sim_unfold (mt := oneStep) (ms := oneStep) ready ready).mpr
  unfold sim_pre
  iapply sim_tgt_step_end
  iintro %κ %p %h
  obtain ⟨_,rfl,rfl⟩ := h
  imodintro
  iexists done
  isplit
  · ipureintro
    rfl
  iapply ord_later_intro
  imodintro
  simp only [ds_handler_lift]
  iapply sim_gen_step_end false Src oneStep
  simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  iexists (some ()), (fun x => x = done)
  isplit
  · ipureintro
    simp
  iintro !> %x %hx
  subst x
  imodintro
  isplit
  · ipureintro
    rfl
  iapply stop

end

abbrev once : Module Unit := ⟨oneStep,ready⟩

theorem adequate : trefines once once := by
  apply sim_adequacy (toBundled «dimsumΣ».{1}) Unit once once ⊤
  intro inv ord
  letI : DimsumGS (toBundled «dimsumΣ».{1}) := ⟨inv,ord,inferInstance⟩
  imodintro
  exact visible

#print axioms DimSum.ts_step_dem
#print axioms DimSum.sim_gen_raw_ind
#print axioms DimSum.sim_gen_raw_bind
#print axioms DimSum.sim_gen_include
#print axioms DimSum.sim_tgt_elim
#print axioms DimSum.sim_src_elim
#print axioms DimSum.sim_ind
#print axioms DimSum.sim_adequacy
#print axioms adequate

end DimSumTest.Sim
