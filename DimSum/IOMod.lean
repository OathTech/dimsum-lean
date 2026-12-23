/-
DimSum, dimsum/io_mod.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques

/-! Incoming and outgoing events, and the proofs of the I/O discipline. -/

@[expose] public section

namespace DimSum

universe s e
variable {EV : Type e}

@[rocq_alias dimsum.core.io_mod.io_case]
inductive IOCase {EV : Type e} where
  | IOOutside
  | IORecv (e : EV)
  | IOInside

attribute [rocq_alias dimsum.core.io_mod.IOOutside] IOCase.IOOutside
attribute [rocq_alias dimsum.core.io_mod.IORecv] IOCase.IORecv
attribute [rocq_alias dimsum.core.io_mod.IOInside] IOCase.IOInside
export IOCase (IOOutside IORecv IOInside)

@[rocq_alias dimsum.core.io_mod.io_case_inhabited]
instance io_case_inhabited : Inhabited (@IOCase EV) := ⟨IOOutside⟩

@[rocq_alias dimsum.core.io_mod.io_mod_step]
inductive io_mod_step (m : ModTrans (io_event EV)) :
    @IOCase EV × m.m_state → Option (io_event EV) → (@IOCase EV × m.m_state → Prop) → Prop where
  | IOOutsideS {e σ} :
    io_mod_step m (IOOutside,σ) none (· = (IORecv e,σ))
  | IORecvS {e e' σ P} :
    m.m_step σ e' P →
    (match e' with | some a => a = (Incoming,e) | none => True) →
    io_mod_step m (IORecv e,σ) e'
      (fun x => x.1 = (match e' with | some _ => IOInside | none => IORecv e) ∧ P x.2)
  | IOInsideS {e σ P} :
    m.m_step σ e P →
    (match e with | some a => a.1 = Outgoing | none => True) →
    io_mod_step m (IOInside,σ) e
      (fun x => x.1 = (match e with | some _ => IOOutside | none => IOInside) ∧ P x.2)

attribute [rocq_alias dimsum.core.io_mod.IOOutsideS] io_mod_step.IOOutsideS
attribute [rocq_alias dimsum.core.io_mod.IORecvS] io_mod_step.IORecvS
attribute [rocq_alias dimsum.core.io_mod.IOInsideS] io_mod_step.IOInsideS
export io_mod_step (IOOutsideS IORecvS IOInsideS)

@[rocq_alias dimsum.core.io_mod.io_trans, instance_reducible]
def io_trans (m : ModTrans (io_event EV)) : ModTrans (io_event EV) := ⟨io_mod_step m⟩

@[rocq_alias dimsum.core.io_mod.io_mod]
abbrev io_mod (m : Module (io_event EV)) : Module (io_event EV) :=
  ⟨io_trans m.m_trans,(IOOutside,m.m_init)⟩

-- The upstream name is also used for the sequential product instance.
@[rocq_alias dimsum.core.io_mod.seq_product_vis_no_all]
instance IOMod.seq_product_vis_no_all (m : ModTrans (io_event EV)) [VisNoAng m] :
    VisNoAng (io_trans m) where
  vis_no_all _ _ _ hs := by
    cases hs with
    | IORecvS hs _ =>
      obtain ⟨y,hy⟩ := vis_no_all (m := m) _ _ _ hs
      refine ⟨(IOInside,y),?_⟩
      rintro ⟨a,b⟩
      constructor
      · rintro ⟨rfl,h⟩
        rw [(hy b).mp h]
      · intro h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact ⟨rfl,(hy _).mpr rfl⟩
    | IOInsideS hs _ =>
      obtain ⟨y,hy⟩ := vis_no_all (m := m) _ _ _ hs
      refine ⟨(IOOutside,y),?_⟩
      rintro ⟨a,b⟩
      constructor
      · rintro ⟨rfl,h⟩
        rw [(hy b).mp h]
      · intro h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact ⟨rfl,(hy _).mpr rfl⟩

@[rocq_alias dimsum.core.io_mod.io_mod_nil_recv]
theorem io_mod_nil_recv (m : ModTrans (io_event EV))
    (σ : m.m_state) (P : m.m_state → Prop) (xs : Trace (io_event EV)) (e : EV) :
    σ ~{m, xs}~>ₜ P → xs ⊆ tnil →
    (IORecv e,σ) ~{io_trans m, tnil}~>ₜ (fun x => x.1 = IORecv e ∧ P x.2) := by
  intro ht
  induction ht with
  | TTraceEnd hp _ => exact fun _ => TTraceEnd ⟨rfl,hp⟩ .nil
  | @TTraceStep _ _ _ k _ _ hs _ he ih =>
    intro h
    have hsub := subtrace.trans he h
    cases k with
    | some _ => cases hsub
    | none =>
      refine TTraceStepNone _ _ _ _ _ (IORecvS hs trivial) ?_
      rintro ⟨_,y⟩ ⟨rfl,hy⟩
      exact ih y hy hsub
  | TTraceAll _ he ih =>
    intro h
    obtain ⟨a,ha⟩ := subtrace_all_nil_inv _ _ _ (subtrace.trans he h)
    exact ih a ha

@[rocq_alias dimsum.core.io_mod.io_mod_nil_inside]
theorem io_mod_nil_inside (m : ModTrans (io_event EV))
    (σ : m.m_state) (P : m.m_state → Prop) (xs : Trace (io_event EV)) :
    σ ~{m, xs}~>ₜ P → xs ⊆ tnil →
    (IOInside,σ) ~{io_trans m, tnil}~>ₜ (fun x => x.1 = IOInside ∧ P x.2) := by
  intro ht
  induction ht with
  | TTraceEnd hp _ => exact fun _ => TTraceEnd ⟨rfl,hp⟩ .nil
  | @TTraceStep _ _ _ k _ _ hs _ he ih =>
    intro h
    have hsub := subtrace.trans he h
    cases k with
    | some _ => cases hsub
    | none =>
      refine TTraceStepNone _ _ _ _ _ (IOInsideS hs trivial) ?_
      rintro ⟨_,y⟩ ⟨rfl,hy⟩
      exact ih y hy hsub
  | TTraceAll _ he ih =>
    intro h
    obtain ⟨a,ha⟩ := subtrace_all_nil_inv _ _ _ (subtrace.trans he h)
    exact ih a ha

@[rocq_alias dimsum.core.io_mod.io_trans_step_Outside_i]
instance (priority := 960) io_trans_step_Outside_i (m : ModTrans (io_event EV))
    (σ : m.m_state) :
    TStepI (io_trans m) (IOOutside,σ) (fun G => ∀ e, G true none (fun G' => G' (IORecv e,σ))) where
  tstepi_proof _ hg := by
    apply steps_impl_tstep_i; dsimp only
    apply steps_impl_step_end
    intro k Q hs
    cases hs with
    | @IOOutsideS e _ =>
      intro b R hb
      exact ⟨(IORecv e,σ),rfl,fun h => ⟨true,_,hg e,hb,fun _ h' => ⟨_,h,h'⟩⟩⟩

@[rocq_alias dimsum.core.io_mod.io_trans_step_Recv_i]
instance (priority := 960) io_trans_step_Recv_i (m : ModTrans (io_event EV))
    (σ : m.m_state) (e : EV) (P) [h : TStepI m σ P] :
    TStepI (io_trans m) (IORecv e,σ) (fun G => P (fun b κ Q =>
      (match κ with | some a => a = (Incoming,e) | none => True) →
        G b κ (fun G' => Q (fun x =>
          G' ((match κ with | some _ => IOInside | none => IORecv e),x))))) where
  tstepi_proof _ hp := by
    refine steps_impl_submodule m (io_trans m) (fun u => (IORecv e,u)) σ _ _
      (h.tstepi_proof _ hp) ?_ ?_
    · rintro b u ⟨b',Q,hg,hb,hg'⟩
      refine ⟨b',_,hg trivial,hb,?_⟩
      intro R hr
      obtain ⟨_,rfl,h'⟩ := hg' _ hr
      exact ⟨_,rfl,h'⟩
    intro u k Q hs
    cases hs with
    | IORecvS hs he =>
      refine ⟨k,_,hs,?_,?_⟩
      · rintro ⟨b,P',hg,hb,hg'⟩
        refine ⟨b,_,hg he,hb,?_⟩
        intro S hs'
        obtain ⟨v,hv,hv'⟩ := hg' _ hs'
        exact ⟨(_,v),⟨rfl,hv⟩,hv'⟩
      · rintro rfl
        exact ⟨rfl,fun _ hv => ⟨rfl,hv⟩⟩

@[rocq_alias dimsum.core.io_mod.io_trans_step_Inside_i]
instance (priority := 960) io_trans_step_Inside_i (m : ModTrans (io_event EV))
    (σ : m.m_state) (P) [h : TStepI m σ P] :
    TStepI (io_trans m) (IOInside,σ) (fun G => P (fun b κ Q =>
      (match κ with | some a => a.1 = Outgoing | none => True) →
        G b κ (fun G' => Q (fun x =>
          G' ((match κ with | some _ => IOOutside | none => IOInside),x))))) where
  tstepi_proof _ hp := by
    refine steps_impl_submodule m (io_trans m) (fun u => (IOInside,u)) σ _ _
      (h.tstepi_proof _ hp) ?_ ?_
    · rintro b u ⟨b',Q,hg,hb,hg'⟩
      refine ⟨b',_,hg trivial,hb,?_⟩
      intro R hr
      obtain ⟨_,rfl,h'⟩ := hg' _ hr
      exact ⟨_,rfl,h'⟩
    intro u k Q hs
    cases hs with
    | IOInsideS hs he =>
      refine ⟨k,_,hs,?_,?_⟩
      · rintro ⟨b,P',hg,hb,hg'⟩
        refine ⟨b,_,hg he,hb,?_⟩
        intro S hs'
        obtain ⟨v,hv,hv'⟩ := hg' _ hs'
        exact ⟨(_,v),⟨rfl,hv⟩,hv'⟩
      · rintro rfl
        exact ⟨rfl,fun _ hv => ⟨rfl,hv⟩⟩

@[rocq_alias dimsum.core.io_mod.io_trans_step_Outside_s]
instance (priority := 960) io_trans_step_Outside_s (m : ModTrans (io_event EV))
    (σ : m.m_state) :
    TStepS (io_trans m) (IOOutside,σ) (fun G => ∃ e, G none (fun G' => G' (IORecv e,σ))) where
  tsteps_proof _ hp := by
    obtain ⟨e,hg⟩ := hp
    refine ⟨_,_,hg,?_⟩
    intro Q h
    refine steps_spec_step_end _ _ _ _ _ (IOOutsideS (e := e)) ?_
    rintro _ rfl
    exact h

@[rocq_alias dimsum.core.io_mod.io_trans_step_Recv_s]
instance (priority := 960) io_trans_step_Recv_s (m : ModTrans (io_event EV))
    (σ : m.m_state) (e : EV) (P) [h : TStepS m σ P] :
    TStepS (io_trans m) (IORecv e,σ) (fun G => P (fun κ Q =>
      (match κ with | some a => a = (Incoming,e) | none => True) ∧
        G κ (fun G' => Q (fun x =>
          G' ((match κ with | some _ => IOInside | none => IORecv e),x))))) where
  tsteps_proof _ hp := by
    obtain ⟨k,Q,⟨he,hg⟩,hg'⟩ := h.tsteps_proof _ hp
    refine ⟨_,_,hg,?_⟩
    intro R hr
    have ht := steps_spec_has_trace_1 m σ k _ (hg' _ hr)
    apply steps_spec_has_trace_elim
    refine thas_trace_mono _ _ _ _ _ (io_mod_nil_recv m σ _ _ e ht .nil) .nil ?_
    rintro ⟨_,u⟩ ⟨rfl,hu⟩
    cases k with
    | none => exact steps_spec_end _ _ _ hu
    | some a =>
      obtain ⟨L,hl,hc⟩ := hu
      refine steps_spec_step_end _ _ _ _ _ (IORecvS hl he) ?_
      rintro ⟨_,v⟩ ⟨rfl,hv⟩
      exact hc v hv

@[rocq_alias dimsum.core.io_mod.io_trans_step_Inside_s]
instance (priority := 960) io_trans_step_Inside_s (m : ModTrans (io_event EV))
    (σ : m.m_state) (P) [h : TStepS m σ P] :
    TStepS (io_trans m) (IOInside,σ) (fun G => P (fun κ Q =>
      (match κ with | some a => a.1 = Outgoing | none => True) ∧
        G κ (fun G' => Q (fun x =>
          G' ((match κ with | some _ => IOOutside | none => IOInside),x))))) where
  tsteps_proof _ hp := by
    obtain ⟨k,Q,⟨he,hg⟩,hg'⟩ := h.tsteps_proof _ hp
    refine ⟨_,_,hg,?_⟩
    intro R hr
    have ht := steps_spec_has_trace_1 m σ k _ (hg' _ hr)
    apply steps_spec_has_trace_elim
    refine thas_trace_mono _ _ _ _ _ (io_mod_nil_inside m σ _ _ ht .nil) .nil ?_
    rintro ⟨_,u⟩ ⟨rfl,hu⟩
    cases k with
    | none => exact steps_spec_end _ _ _ hu
    | some a =>
      obtain ⟨L,hl,hc⟩ := hu
      refine steps_spec_step_end _ _ _ _ _ (IOInsideS hl he) ?_
      rintro ⟨_,v⟩ ⟨rfl,hv⟩
      exact hc v hv

@[rocq_alias dimsum.core.io_mod.RespectfulIO]
class RespectfulIO (m : Module.{max s e,e} (io_event EV)) : Prop where
  respectfulIO : trefines m (io_mod m)

attribute [rocq_alias dimsum.core.io_mod.Build_RespectfulIO] RespectfulIO.mk
attribute [rocq_alias dimsum.core.io_mod.respectfulIO] RespectfulIO.respectfulIO
export RespectfulIO (respectfulIO)

@[rocq_alias dimsum.core.io_mod.io_proof_multi]
theorem io_proof_multi (m : ModTrans.{max s e,e} (io_event EV)) (σ : m.m_state)
    (Precv Psend : m.m_state → Prop) (n : Ordinal) :
    Precv σ →
    (∀ x, Precv x → x -{m}-> (fun b κ P =>
      ∃ a, κ = ¿a ∧ b = true ∧ x -{m, κ}->ₛ (fun y => P y ∧ Psend y))) →
    (∀ x κ P, Psend x → m.m_step x κ P →
      (κ = none ∧ ∀ y, P y → Psend y) ∨ (∃ a, κ = ¡a ∧ ∀ y, P y → Precv y)) →
    σ ⪯{m, io_trans m, n, false} (IOOutside,σ) := by
  intro hi hrecv hsend
  refine tsim_remember (fun _ x y => (y = (IOOutside,x) ∧ Precv x) ∨
    (y = (IOInside,x) ∧ Psend x)) _ _ _ _ (.inl ⟨rfl,hi⟩) (fun _ _ _ _ _ => id) ?_
  rintro j _ loop x _ (⟨rfl,hx⟩ | ⟨rfl,hx⟩)
  · tstep_both
    refine steps_impl_mono _ _ _ _ (hrecv _ hx) ?_
    rintro _ _ P ⟨a,rfl,rfl,hs⟩
    tstep_trace
    refine ⟨a,?_⟩
    tstep_trace
    refine ⟨¿a,rfl,tnil,.cons .nil,steps_spec_mono _ _ _ _ _ hs ?_⟩
    rintro y ⟨hp,hy⟩
    exact TTraceEnd ⟨y,hp,loop j _ _ (o_le.refl _) (.inr ⟨rfl,hy⟩)⟩ .nil
  · tstep_both
    apply steps_impl_step_end
    intro k P hs
    rcases hsend x k P hx hs with ⟨rfl,hp⟩ | ⟨a,rfl,hp⟩
    · tstep_trace
      refine ⟨none,trivial,steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro y hy
      exact TTraceEnd ⟨y,hy,loop j _ _ (o_le.refl _) (.inr ⟨rfl,hp _ hy⟩)⟩ .nil
    · tstep_trace
      refine ⟨¡a,rfl,tnil,.cons .nil,steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro y hy
      exact TTraceEnd ⟨y,hy,loop j _ _ (o_le.refl _) (.inl ⟨rfl,hp _ hy⟩)⟩ .nil

@[rocq_alias dimsum.core.io_mod.io_proof_multi_recv]
theorem io_proof_multi_recv (m : ModTrans.{max s e,e} (io_event EV)) (σ : m.m_state)
    (Precv : m.m_state → Prop) (n : Ordinal) :
    Precv σ →
    (∀ x, Precv x → x -{m}-> (fun b κ P =>
      ∃ a, κ = ¿a ∧ b = true ∧ x -{m, κ}->ₛ (fun y => P y ∧ ¬Precv y))) →
    (∀ x κ P, ¬Precv x → m.m_step x κ P →
      (κ = none ∧ ∀ y, P y → ¬Precv y) ∨ (∃ a, κ = ¡a ∧ ∀ y, P y → Precv y)) →
    σ ⪯{m, io_trans m, n, false} (IOOutside,σ) :=
  io_proof_multi m σ Precv (fun x => ¬Precv x) n

@[rocq_alias dimsum.core.io_mod.io_proof]
theorem io_proof (m : ModTrans.{max s e,e} (io_event EV)) (σ : m.m_state)
    (Precv Psend : m.m_state → Prop) (n : Ordinal) :
    Precv σ →
    (∀ x κ P, Precv x → m.m_step x κ P →
      ∃ a, κ = ¿a ∧ ∀ y, P y → Psend y) →
    (∀ x κ P, Psend x → m.m_step x κ P →
      (κ = none ∧ ∀ y, P y → Psend y) ∨ (∃ a, κ = ¡a ∧ ∀ y, P y → Precv y)) →
    σ ⪯{m, io_trans m, n, false} (IOOutside,σ) := by
  intro hi hrecv hsend
  refine io_proof_multi m σ Precv Psend n hi ?_ hsend
  intro x hx
  apply steps_impl_step_end
  intro k P hs
  obtain ⟨a,rfl,ha⟩ := hrecv x k P hx hs
  exact ⟨a,rfl,rfl,steps_spec_step_end _ _ _ _ _ hs (fun y hy => ⟨hy,ha y hy⟩)⟩

@[rocq_alias dimsum.core.io_mod.io_proof_recv]
theorem io_proof_recv (m : ModTrans.{max s e,e} (io_event EV)) (σ : m.m_state)
    (Precv : m.m_state → Prop) (n : Ordinal) :
    Precv σ →
    (∀ x κ P, Precv x → m.m_step x κ P →
      ∃ a, κ = ¿a ∧ ∀ y, P y → ¬Precv y) →
    (∀ x κ P, ¬Precv x → m.m_step x κ P →
      (κ = none ∧ ∀ y, P y → ¬Precv y) ∨ (∃ a, κ = ¡a ∧ ∀ y, P y → Precv y)) →
    σ ⪯{m, io_trans m, n, false} (IOOutside,σ) :=
  io_proof m σ Precv (fun x => ¬Precv x) n

end DimSum
