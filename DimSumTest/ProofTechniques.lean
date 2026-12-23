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
  apply steps_impl_tstep_i; dsimp only
  apply steps_impl_end
  exact fun _ _ _ => ⟨x,rfl,fun _ => trivial⟩

-- An abstract continuation has no beta redexes. A step still applies,
-- and neither specification shorthand accepts the other judgment.
section
variable {EV : Type} {mi ms : ModTrans EV} (i : mi.m_state) (t : ms.m_state) (n : Ordinal) (b : Bool)

example {P} [TStepI mi i P]
    (h : P (fun b' κ Q => Q (fun x => x ⪯{mi, ms, n, b' || b, option_trace κ} t))) :
    i ⪯{mi,ms,n,b} t := by
  tstep_i
  exact h

example {P} [TStepI mi i P]
    (h : P (fun b' κ Q => t ~{ms, option_trace κ}~>ₜ
      (fun y => Q (fun x => x ⪯{mi, ms, n, b' || b, tnil} y)))) :
    i ⪯{mi,ms,n,b} t := by
  tstep_both
  exact h

example (xs : Trace EV) {P} [TStepS ms t P]
    (h : P (fun κ Q => match κ with
      | some e => match xs with
        | tcons e' ys => e = e' ∧ Q (fun y => i ⪯{mi, ms, n, b, ys} y)
        | _ => False
      | none => Q (fun y => i ⪯{mi, ms, n, b, xs} y))) :
    i ⪯{mi,ms,n,b,xs} t := by
  fail_if_success tstep_trace
  tstep_s
  exact h

example (xs : Trace EV) (R : ms.m_state → Prop) {P} [TStepS ms t P]
    (h : P (fun κ Q => match κ with
      | some e => ∃ ys, tcons e ys ⊆ xs ∧ Q (fun y => y ~{ms, ys}~>ₜ R)
      | none => Q (fun y => y ~{ms, xs}~>ₜ R))) :
    t ~{ms, xs}~>ₜ R := by
  fail_if_success tstep_s
  tstep_trace
  exact h
end

-- A single silent delay preserves tree refinement in both directions.
-- The two instances override the generic rules inside this section.
section
local instance stepI (b : Bool) :
    TStepI two b (fun G => G true (if b then some 7 else none) (fun Q => Q true)) where
  tstepi_proof _ h := by
    apply steps_impl_step_end
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨true, _, h, id, fun _ hQ => ⟨true, rfl, hQ⟩⟩

local instance stepS (b : Bool) :
    TStepS two b (fun G => G (if b then some 7 else none) (fun Q => Q true)) where
  tsteps_proof _ h := by
    refine ⟨_, _, h, ?_⟩
    intro Q hQ
    apply steps_spec_step_end
    · exact ⟨rfl, rfl⟩
    rintro _ rfl
    exact hQ

-- The first implementation step is silent. The second emits 7.
theorem delayed_refines_ready : trefines ⟨two, false⟩ ⟨two, true⟩ := by
  apply tsim_implies_trefines
  intro n
  tstep_i
  tstep_i
  tstep_s
  exact ⟨rfl, trefines_implies_tsim _ _ _ _ _ _ (trefines.refl _)⟩

-- Here the specification needs two steps to match one visible event.
theorem ready_refines_delayed : trefines ⟨two, true⟩ ⟨two, false⟩ := by
  apply tsim_implies_trefines
  intro n
  tstep_both
  tstep_trace
  tstep_trace
  refine ⟨tnil, subtrace.refl _, TTraceEnd ?_ .nil⟩
  exact trefines_implies_tsim _ _ _ _ _ _ (trefines.refl _)

example : TStepS two true
    (fun G => ∃ k, G k (fun Q => true -{two,k}->ₛ Q)) := tstep_s_generic _ _ _

example : true -{two, some 7}->ₛ (true = ·) := by
  apply steps_spec_tstep_s; dsimp only
  exact ⟨rfl,rfl⟩

example (n : Ordinal) : true ⪯{two,two,n,false,tcons 7 tnil} true := by
  tstep_s
  exact ⟨rfl,trefines_implies_tsim _ _ _ _ n _ (trefines.refl _)⟩
end

example (m : ModTrans Nat) (x : m.m_state) (n : Ordinal) : x ⪯{m,m,n,false} x := by
  refine tsim_mirror m x id id id id n false ?_
  intro y j _ step
  tstep_both
  apply step
  rintro (_|e) Q hs hloop
  · tstep_trace
    exact ⟨none,tsim_mirror_s _ _ (fun _ => _) (fun _ => _) _ _ _ _ hs hloop⟩
  · apply TTraceStepSome m y Q _ _ _ hs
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
  refine tsim_mirror m x wrap id (fun y => ((),y)) id n false ?_
  intro y j _ step
  tstep_both
  apply step
  rintro (_|e) Q hs hloop
  · tstep_trace
    exact ⟨none,tsim_mirror_s _ _ (fun _ => _) (fun _ => _) _ _ _ _ hs hloop⟩
  apply TTraceStepSome m y Q _ _ _ hs
  intro z hz
  refine TTraceEnd ⟨z,hz,trefines_implies_tsim _ _ _ _ j _ ?_⟩ .nil
  refine inv_implies_trefines _ _ (fun a b => a.2 = b) rfl ?_
  rintro ⟨_,v⟩ _ _ k rfl ⟨P,hp,rfl⟩
  exact TTraceStep (xs' := tnil) hp (fun u hu => TTraceEnd ⟨((),u),hu,rfl⟩ .nil)
    (by rw [tapp_tnil_r]; exact subtrace.refl _)

-- Unlike the trace premises, both arguments below can return data.
theorem dataPremises (X Y : Nat → Type _) (hx : ∀ i, X i) (hy : ∀ i, Y i) (i : Nat) :
    Nonempty (X i × Y i) := by
  refine forall_to_ex2 Unit Nat Nat (fun _ => True) (fun _ a _ => X a)
    (fun a b => Nonempty (X a × Y b)) (fun _ b => Y b) ?_ i i (hy i) (fun _ _ => hx i)
  refine ⟨(),trivial,fun a b y x => ?_⟩
  exact forall_to_ex1 Unit Nat (fun _ => True) (fun _ c => X c × Y b)
    (fun c => Nonempty (X c × Y b)) ⟨(),trivial,fun _ p => ⟨p⟩⟩ a (fun _ _ => (x,y))

#print axioms delayed_refines_ready
#print axioms ready_refines_delayed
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
