module

public import DimSum.Link
public import DimSumTest.IOMod

@[expose] public section

namespace DimSumTest.Link

open DimSum DimSumTest.IOMod

-- External request, private handoff, then external reply.
inductive route : SeqProductCase → Unit → Nat → SeqProductCase → Unit → Nat → Bool → Prop where
  | request : route none () 4 (some SPLeft) () 0 true
  | handoff : route (some SPLeft) () 1 (some SPRight) () 0 true
  | reply : route (some SPRight) () 1 none () 9 true

example : RespectfulIO (link_mod route alternating alternating ()) := inferInstance

theorem twoPulses :
    (((MLFRun none,()),true),true) ~{link_trans route pulse pulse,
      tcons (Incoming,0) (tcons (Outgoing,9) tnil)}~>ₜ (· = (((MLFRun none,()),true),true)) := by
  tstep_trace
  refine ⟨4,SPLeft,(),0,true,route.request,_,subtrace.refl _,?_⟩
  simp only [link_to_case, ↓reduceIte]
  tstep_trace
  refine ⟨¿0,rfl,steps_spec_step_end pulse true _ _ _ ⟨rfl,rfl⟩ ?_⟩
  rintro _ rfl
  tstep_trace
  refine ⟨¡1,some SPRight,(),0,true,route.handoff,steps_spec_step_end pulse false _ _ _ ⟨rfl,rfl⟩ ?_⟩
  rintro _ rfl
  simp only [link_to_case, ↓reduceIte]
  tstep_trace
  refine ⟨¿0,rfl,steps_spec_step_end pulse true _ _ _ ⟨rfl,rfl⟩ ?_⟩
  rintro _ rfl
  tstep_trace
  refine ⟨¡1,none,(),9,true,route.reply,_,subtrace.refl _,
    steps_spec_step_end pulse false _ _ _ ⟨rfl,rfl⟩ ?_⟩
  rintro _ rfl
  exact TTraceEnd rfl .nil

-- A rejected transfer produces no external output and disables the mapper.
def reject : LinkRel Nat Unit :=
  fun p _ a q _ b ok => p = some SPLeft ∧ a = 1 ∧ q = none ∧ b = 9 ∧ ok = false

example : (((MLFRun (some SPLeft),()),false),true) -{link_trans reject pulse pulse}->
    (fun _ k Q => k = none ∧ Q (((MLFUb none,()),true),true)) := by
  apply steps_impl_tstep_i; dsimp only
  apply steps_impl_step_end
  rintro _ _ ⟨rfl,rfl⟩
  rintro _ ⟨⟩ _ _ ⟨_,_,rfl,rfl,rfl⟩ _ _ _ _
  exact ⟨true,rfl,fun h => ⟨rfl,h⟩⟩

example (xs : Trace (io_event Nat)) :
    (((MLFUb none,()),true),true) ~{link_trans reject pulse pulse,xs}~>ₜ (fun _ => False) := by
  tstep_trace

example (P : Prop) [Decidable P] (s : SeqProductCase) :
    (((link_to_case (decide P) s 2,()),true),true) -{link_trans route pulse pulse,none}->ₛ
      (· = (((link_to_case true s 2,()),true),true)) := by
  apply steps_spec_tstep_s; dsimp only
  exact ⟨rfl,fun _ => rfl⟩

-- The implementation assumptions suffice even with a small routing state.
example (R : LinkRel Nat Unit) (i₁ i₂ s₁ s₂ : Module.{1} (io_event Nat))
    [VisNoAng i₁.m_trans] [VisNoAng i₂.m_trans] (h₁ : trefines i₁ s₁) (h₂ : trefines i₂ s₂) :
    trefines (link_mod R i₁ i₂ ()) (link_mod R s₁ s₂ ()) :=
  link_mod_trefines R i₁ i₂ s₁ s₂ () h₁ h₂

example (R : LinkRel Nat Unit) (i₁ : ModTrans.{1} (io_event Nat)) (x : i₁.m_state) :
    (((MLFRecv SPRight 0,()),x),true) -{link_trans R i₁ pulse,none}->ₛ
      (· = (((MLFRun (some SPRight),()),x),false)) := by
  apply steps_spec_tstep_s; dsimp only
  exact ⟨¿0,rfl,rfl,steps_spec_step_end pulse true _ _ _ ⟨rfl,rfl⟩ (by rintro _ rfl; rfl)⟩

#print axioms DimSum.link_trans_transform_wf
#print axioms DimSum.link_vis_no_all
#print axioms DimSum.link_mod_trefines
#print axioms DimSum.link_trans_step_none_i
#print axioms DimSum.link_trans_step_ub_s
#print axioms DimSum.link_trans_step_link_to_case_s
#print axioms DimSum.link_comm
#print axioms DimSum.link_assoc1
#print axioms DimSum.link_mod_respectfulIO
#print axioms twoPulses

end DimSumTest.Link
