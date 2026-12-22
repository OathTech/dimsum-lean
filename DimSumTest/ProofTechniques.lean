module

public import DimSum.ProofTechniques
public import DimSumTest.TRefines

@[expose] public section

namespace DimSumTest.ProofTechniques

open DimSum DimSumTest.TRefines

example (m : ModTrans Nat) (x : m.m_state) (P : m.m_state → Prop) (xs : Trace Nat) :
    x ~{m,xs}~>ₜ P = thas_trace m x xs P := rfl

-- Work directly with the greatest fixed point, including arbitrary branching.
theorem self (m : ModTrans Nat) (i : m.m_state) : sim m m i i := by
  refine sim.coinduct m m Eq ?_ i i rfl
  rintro x _ rfl P k hs
  refine ⟨P,?_,fun y hy => ⟨y,hy,rfl⟩⟩
  refine TTraceStep (xs' := tnil) hs (fun _ h => TTraceEnd h .nil) ?_
  rw [tapp_tnil_r]
  exact subtrace.refl _

-- The source simulation constructor and case analysis are available to clients.
example (mi ms : ModTrans Nat) (x : mi.m_state) (y : ms.m_state) (h : sim mi ms x y) :
    simF mi ms (sim mi ms) x y := by
  cases h with
  | sim_step step => exact step

example (mi ms : ModTrans Nat) (x : mi.m_state) (y : ms.m_state)
    (h : simF mi ms (sim mi ms) x y) : sim mi ms x y :=
  sim_step mi ms h

example (m : Module Nat) : trefines m m :=
  (sim_trefines m m).mp (self m.m_trans m.m_init)

example : sim stop.m_trans run.m_trans stop.m_init run.m_init :=
  (sim_trefines stop run).mpr ⟨fun xs h => TTraceEnd trivial (stop_below xs h)⟩

example : ¬sim run.m_trans stop.m_trans run.m_init stop.m_init := by
  intro h
  have href := (sim_trefines run stop).mp h
  have ht := href.tref_subset (tcons 7 tnil)
    (thas_trace_mono _ _ _ _ _ delayed_emit (subtrace.refl _) (fun _ _ => trivial))
  cases stop_below _ ht

example (m₁ m₂ : Module.{1,0} Nat) :
    sim m₁.m_trans m₂.m_trans m₁.m_init m₂.m_init ↔ trefines m₁ m₂ :=
  sim_trefines m₁ m₂

example (m₁ m₂ : Module.{1,1} Type) :
    sim m₁.m_trans m₂.m_trans m₁.m_init m₂.m_init ↔ trefines m₁ m₂ :=
  sim_trefines.{1,1} m₁ m₂

-- A true progress flag rules out an implementation trace at zero.
example (i : two.m_state) (xs : Trace Nat) :
    i ⪯{two, stop.m_trans, oO, true, xs} stop.m_init := by
  intro _ _ h
  cases h

example (m : ModTrans Nat) (x : m.m_state) (n : Ordinal) :
    x ⪯{m, m, n, false} x := by
  tstep_both
  apply steps_impl_end
  exact TTraceEnd ⟨x,rfl,trefines_implies_tsim m m x x n _ (trefines.refl _)⟩ .nil

example (m : ModTrans Nat) (x : m.m_state) : x -{m}-> (fun _ _ _ => True) := by
  tstep_i
  apply steps_impl_end
  exact fun _ _ _ => ⟨x,rfl,fun _ => trivial⟩

-- A precise local rule should take precedence over the generic rule.
section
local instance : TStepS two true (fun G => G (some 7) (fun Q => Q true)) where
  tsteps_proof _ h := ⟨some 7,_,h,fun Q hq =>
    steps_spec_step_end two true Q _ _ emit fun _ he => he ▸ hq⟩

example : TStepS two true
    (fun G => ∃ k, G k (fun Q => true -{two,k}->ₛ Q)) := inferInstance

example : true -{two, some 7}->ₛ (true = ·) := by
  tstep_s
  exact ⟨rfl,rfl⟩

example (n : Ordinal) : true ⪯{two,two,n,false,tcons 7 tnil} true := by
  tstep_s
  exact ⟨rfl,trefines_implies_tsim _ _ _ _ n _ (trefines.refl _)⟩
end

example (m : ModTrans Nat) (x : m.m_state) (n : Ordinal) : x ⪯{m,m,n,false} x := by
  tsim_mirror m x
  · tstep_s
    exact ⟨none,by assumption⟩
  · intro y j _ e Q hs
    apply TTraceStepSome m y Q _ _ _ hs
    intro z hz
    exact TTraceEnd ⟨z,hz,trefines_implies_tsim _ _ _ _ j _ (trefines.refl _)⟩ .nil

-- A genuinely nested occurrence of both the module and its state.
def wrap (m : ModTrans Nat) : ModTrans Nat :=
  ⟨fun (x : Unit × m.m_state) k P => ∃ Q, m.m_step x.2 k Q ∧ P = fun y => Q y.2⟩

local instance (m : ModTrans Nat) (x : m.m_state) :
    TStepI (wrap m) ((),x) (fun G =>
      x -{m}-> (fun b k Q => G b k (fun R => ∃ y, Q y ∧ R ((),y)))) where
  tstepi_proof _ h := by
    refine steps_impl_submodule m (wrap m) (fun y => ((),y)) x _ _ h ?_ ?_
    · intro b y hy
      refine ⟨b,_,hy,id,?_⟩
      rintro R ⟨_,rfl,hr⟩
      exact ⟨_,rfl,hr⟩
    · rintro y k _ ⟨Q,hs,rfl⟩
      refine ⟨k,Q,hs,?_,fun hk => ⟨hk,fun _ => id⟩⟩
      intro hg
      refine ⟨true,_,hg,id,?_⟩
      rintro R ⟨z,hz,hr⟩
      exact ⟨((),z),hz,hr⟩

example (m : ModTrans Nat) (x : m.m_state) (n : Ordinal) :
    ((),x) ⪯{wrap m,m,n,false} x := by
  tsim_mirror m x
  · tstep_s
    exact ⟨none,by assumption⟩
  intro y j _ e Q hs
  apply TTraceStepSome m y Q _ _ _ hs
  intro z hz
  refine TTraceEnd ⟨z,hz,trefines_implies_tsim _ _ _ _ j _ ?_⟩ .nil
  refine inv_implies_trefines _ _ (fun a b => a.2 = b) rfl ?_
  rintro ⟨_,v⟩ _ _ k rfl ⟨P,hp,rfl⟩
  exact TTraceStep (xs' := tnil) hp (fun u hu => TTraceEnd ⟨((),u),hu,rfl⟩ .nil)
    (by rw [tapp_tnil_r]; exact subtrace.refl _)

-- Like the library's transition constructors, expose the state type
-- when matching a concrete pair against the generic rule's state.
attribute [local instance_reducible] wrap in
example (m : ModTrans Nat) (x : m.m_state) :
    TStepI (wrap m) ((),x) (fun G => ((),x) -{wrap m}->
      (fun b k Q => G b k (fun R => ∃ y, Q y ∧ R y))) := inferInstance

-- Unlike the trace premises, both arguments below can return data.
theorem dataPremises (X Y : Nat → Type _) (hx : ∀ i, X i) (hy : ∀ i, Y i) (i : Nat) :
    Nonempty (X i × Y i) := by
  refine forall_to_ex2 Unit Nat Nat (fun _ => True) (fun _ a _ => X a)
    (fun a b => Nonempty (X a × Y b)) (fun _ b => Y b) ?_ i i (hy i) (fun _ _ => hx i)
  refine ⟨(),trivial,fun a b y x => ?_⟩
  exact forall_to_ex1 Unit Nat (fun _ => True) (fun _ c => X c × Y b)
    (fun c => Nonempty (X c × Y b)) ⟨(),trivial,fun _ p => ⟨p⟩⟩ a (fun _ _ => (x,y))

#print axioms dataPremises
#print axioms DimSum.forall_to_ex1
#print axioms DimSum.forall_to_ex2
#print axioms DimSum.inv'_implies_trefines
#print axioms DimSum.wp.unfold
#print axioms DimSum.wp_implies_refines
#print axioms DimSum.wp_complete
#print axioms DimSum.sim.coinduct
#print axioms DimSum.sim_wp
#print axioms DimSum.wp_sim_inner
#print axioms DimSum.wp_sim
#print axioms DimSum.sim_trefines
#print axioms DimSum.tsim_implies_trefines
#print axioms DimSum.tsim_remember_call
#print axioms DimSum.tsim_tstep_i
#print axioms DimSum.tsim_tstep_both
#print axioms DimSum.tsim_tstep_s
#print axioms DimSum.trefines_implies_trefines
#print axioms DimSum.trefines1_implies_trefines2

end DimSumTest.ProofTechniques
