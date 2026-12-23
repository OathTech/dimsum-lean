module

public import DimSum.Iris.Sim

@[expose] public section

/-! Additional Lean clients for state ownership, updates and adequacy. -/

noncomputable section
namespace DimSumTest.Sim

open DimSum DimSum.IrisAdapter Iris Iris.BI Iris.ORA
local stepindex Nat
universe s

example : ({{ (x : Nat) y z _ _, x + y + z }}) 1 2 3 true false = 6 := rfl

example : DimsumPreG (toBundled «dimsumΣ».{1}) := inferInstance

section
open Iris.Std
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [WsatGS GF]
local bi (IProp GF)

/-- The first invariant is closed immediately. Keep the second open
at a distinct name in the same namespace, retaining its closing rule. -/
theorem allocate_two (P Q : IProp GF) (N : Namespace) :
    ⊢ wsat ∗ ▷ P ==∗ ∃ i j, ⌜i ∈ (↑N : CoPset) ∧ j ∈ (↑N : CoPset) ∧ j ≠ i⌝ ∗
      ownI i P ∗ (ownE {j} -∗ wsat) ∗ ownI j Q ∗ ownD {j} := by
  iintro H
  imod ownI_alloc (· ∈ (↑N : CoPset)) P (fresh_name · N) $$ H with ⟨%i,%hi,Hw,Hi⟩
  have fresh (E : PosSet) : ∃ j, j ∉ E ∧ (j ∈ (↑N : CoPset) ∧ j ≠ i) := by
    obtain ⟨j,hj,hN⟩ := fresh_name (E ∪ {i}) N
    simp only [LawfulSet.mem_union, LawfulSet.mem_singleton, not_or] at hj
    exact ⟨j,hj.1,hN,hj.2⟩
  imod ownI_alloc_open (fun j => j ∈ (↑N : CoPset) ∧ j ≠ i) Q fresh $$ Hw
    with ⟨%j,%hj,Hclose,Hj,HD⟩
  imodintro
  iexists i, j
  iframe
  ipureintro
  exact ⟨hi,hj⟩

#print axioms allocate_two
#print axioms DimSum.IrisAdapter.fupd_soundness_no_lc_unfold
end

section notationChecks
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF]
    (P Q R : IProp GF) (ts : TgtSrc)
local bi (IProp GF)

example {S : Type s} (a : MName S) (x : S) : a ⤳ x = mstate_var (GF := GF) a x := rfl
example : ▷ₒ? ts ▷ₒ P = ts_ord_later ts (ord_later P) := rfl
example : iprop(P ∗ Q ∗/-∗{ts} R) = iprop(P ∗ (ts_star_wand ts Q R)) := rfl
example : iprop(P ∧ Q ∨/∧{ts} R) = iprop(P ∧ ts_or_and ts Q R) := rfl

-- Even a binder with the same name and type must leave the side unchanged.
example (F : TgtSrc → Nat → IProp GF) :
    (∀/∃{ts} (ts : TgtSrc) y, F ts y) =
    ts_all_ex ts (fun x => ts_all_ex ts (fun y => F x y)) := by
  fail_if_success
    have : (∀/∃{ts} (ts : TgtSrc) y, F ts y) =
      ts_all_ex ts (fun x => ts_all_ex x (fun y => F x y)) := rfl
  rfl

end notationChecks

-- Each judgment uses the signature fixed by its handler even when both are in scope.
section twoSignatures
variable {GF₁ GF₂ : BundledGFunctors.{s+1,s+1,s+1}} [g₁ : DimsumGS GF₁] [g₂ : DimsumGS GF₂]
  {EV : Type} (m : ModTrans.{s,0} EV)

example : (inferInstance : DimsumGS GF₁) = g₁ := rfl
example : (inferInstance : DimsumGS GF₂) = g₂ := rfl

example (π : DSHandler (GF := GF₁) true Tgt m) (σ : m.m_state) : IProp GF₁ := sim_gen π σ
example (π : DSHandler (GF := GF₂) true Tgt m) (σ : m.m_state) : IProp GF₂ := sim_gen π σ

example (π : DSHandler (GF := GF₁) true Tgt m) (σ : m.m_state) :
    sim_gen π σ = sim_gen_def π σ := by
  fail_if_success with_unfolding_all rfl
  fail_if_success rw [sim_gen_unseal]
  rw [DimSum.sim_gen_unseal]

end twoSignatures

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

/-! The input discipline and switching rules at two different levels. -/

-- TVis constructs the pair explicitly. The modal rule is written with ¿.
section Receive
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] {EV : Type}
  {m : ModTrans.{s,0} (io_event EV)}
local bi (IProp GF)

example (π : DSHandler (GF := GF) true Src m) (e : EV) (P : IProp GF) :
    ⊢ (¿[e @ π]~> P) -∗ (|~[(some (Incoming,e)) @ π]~> P) := by
  iintro h
  imod h with h
  iexact h

example (π : DSHandler (GF := GF) true Tgt m) (e e' : EV) (P : IProp GF) :
    ⊢ (¿[e' @ π]~> P) -∗ (|~[(some (Incoming,e)) @ π]~> (⌜e = e'⌝ ∗ P)) := by
  iintro h
  imod h with h
  iintro %he
  iframe
  ipureintro
  exact he

end Receive

instance : Inhabited Phase := ⟨ready⟩

abbrev receiveOne : ModTrans.{1,0} (io_event Bool) :=
  ⟨fun (x : Phase) κ p => x = ready ∧ (∃ a : Bool, κ = ¿a) ∧ p = (· = done)⟩

abbrev receiver : Module (io_event Bool) := ⟨receiveOne,ready⟩

instance : VisNoAng receiveOne where
  vis_no_all _ _ _ h := by
    obtain ⟨_,_,rfl⟩ := h
    exact ⟨done,fun _ => .rfl⟩

instance : RespectfulIO receiver where
  respectfulIO := by
    apply tsim_implies_trefines
    intro n
    refine io_proof_recv receiveOne ready (· = ready) n rfl ?_ ?_
    · rintro _ _ _ _ ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨a,rfl,by rintro z rfl; nofun⟩
    · exact fun _ _ _ hn h => (hn h.1).elim

section
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF]
local bi (IProp GF)

theorem input : ⊢ receiver ⪯¿¡ receiver := by
  iapply sim_io_intro (mt := receiver) (ms := receiver)
  iintro %γ hs hx %a ht
  iapply sim_tgt_step_end
  iintro %κ %p %h
  obtain ⟨_,⟨b,rfl⟩,rfl⟩ := h
  imodintro
  iexists done
  isplit
  · ipureintro
    rfl
  iapply ord_later_intro
  imod mstate_var_split _ done $$ hx with ⟨hx,hx'⟩
  imodintro
  iapply switch_mod_elim_suspended $$ hx hs
  iapply sim_tgt_switch_in γ $$ ht
  iintro %he hr hy
  subst b
  iapply sim_gen_step_end
  simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  iexists (¿a), (fun x => x = done)
  isplit
  · ipureintro
    exact ⟨trivial,⟨a,rfl⟩,rfl⟩
  iintro !> %y %he
  subst y
  imod mstate_var_split _ done $$ hy with ⟨hy,-⟩
  imodintro
  iapply switch_mod_elim (sim_src_handler γ) (sim_tgt_handler γ) (¿a) (Γ_tgt γ none) $$ hy [hr]
  · iapply sim_src_switch_in $$ hr
    iintro h
    iexact h
  iintro %z hz -
  icases mstate_var_merge $$ hz hx' with ⟨%he,-⟩
  subst z
  iapply sim_tgt_step_end
  iintro %κ %p %h
  cases h.1

end

theorem input_adequate : trefines receiver receiver := by
  apply sim_io_adequacy (toBundled «dimsumΣ».{1}) Bool receiver receiver
  intro inv ord
  letI : DimsumGS (toBundled «dimsumΣ».{1}) := ⟨inv,ord,inferInstance⟩
  imodintro
  exact input

#print axioms DimSum.sim_gen_sim_alloc_state
#print axioms DimSum.sim_tgtP_elim_weak
#print axioms DimSum.sim_tgt_handler_elim
#print axioms DimSum.switch_mod_redirect
#print axioms DimSum.switch_recv_elim_tgt
#print axioms DimSum.sim_src_switch_out
#print axioms DimSum.sim_tgt_switch_in_continue
#print axioms DimSum.sim_io_intro
#print axioms DimSum.sim_io_adequacy'
#print axioms DimSum.sim_io_adequacy
#print axioms input_adequate

end DimSumTest.Sim
