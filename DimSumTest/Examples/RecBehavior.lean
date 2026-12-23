module

public import DimSum.Examples.Rec
public import DimSum.RefinesMeta
public import DimSumTest.Examples.Rec

/-!
Negative control for Rec contextual refinement. Run a closed nullary
function via the actual closing filter and distinguish integer results.
-/

@[expose] public section
namespace DimSumTest.RecBehavior

open DimSum DimSum.Examples Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap

universe s e

section Traces
variable {E : Type e} {m : ModTrans.{s,e} E}

/-- The specification can take a weak step and continue with the suffix. -/
private theorem emit {x : m.m_state} {xs : List E} (k : Option E) :
    x -{m,k}->ₛ (fun y => y ~{m,xs}~>ₗ -) →
    x ~{m,k.toList ++ xs}~>ₗ - := by
  apply prop_least_fixpoint_ind (steps_spec_rec m k (fun y => y ~{m,xs}~>ₗ -))
    (fun z => z ~{m,k.toList ++ xs}~>ₗ -)
  rintro z (⟨rfl,h⟩ | ⟨l,Q,hs,he,hq⟩)
  · exact h
  cases l with
  | some a =>
    change k = some a at he
    subst k
    refine LTraceStep hs ?_ rfl
    intro y hy
    rcases hq y hy with ⟨_,h⟩ | ⟨hn,_⟩
    · exact h
    · cases hn
  | none =>
    refine LTraceStep (xs := k.toList ++ xs) hs ?_ rfl
    intro y hy
    rcases hq y hy with ⟨rfl,h⟩ | ⟨_,h⟩ <;> exact h

private theorem excludeStep {x : m.m_state} {xs : List E} {F : m.m_state → Prop} (ne : xs ≠ [])
    (hs : x -{m}-> (fun _ k Q => ∀ ys, xs = k.toList ++ ys →
      ∃ y, Q y ∧ ¬ y ~{m,ys}~>ₗ F)) : ¬ x ~{m,xs}~>ₗ F := by
  intro ht
  induction ht with
  | LTraceEnd => exact ne rfl
  | LTraceStep step next eq ih =>
    rcases (steps_impl_unfold _ _ _).mp hs with stop | more
    · obtain ⟨_,rfl,h⟩ := stop _ rfl
      exact h (LTraceStep step next eq)
    rcases more _ _ step with done | ⟨y,hy,rfl,h⟩
    · obtain ⟨y,hy,h⟩ := done _ eq
      exact h (next y hy)
    subst_vars
    exact ih y hy ne h

/-- All matching steps must have a successor that excludes the suffix. -/
theorem exclude {x : m.m_state} {e : E} {xs : List E} {P} [h : TStepI m x P] :
    P (fun _ k R => ∀ ys, e :: xs = k.toList ++ ys →
      R (fun y => ¬ y ~{m,ys}~>ₗ -)) →
    ¬ x ~{m,e::xs}~>ₗ - := by
  intro hp
  refine excludeStep (by simp) (steps_impl_mono m x _ _ (h.tstepi_proof _ hp) ?_)
  rintro _ _ _ ⟨_,_,hg,_,hr⟩ ys he
  exact hr _ (hg ys he)

end Traces

variable [RecLabelParams]

def constFn (z : Int) : FnDef := ⟨[],[],[],Val (ValNum z),rfl⟩

abbrev closedFn (h : HeapState) (f : Ident) (z : Int) :=
  rec_closed h (rec_mod.{s} (<[f := constFn z]>∅))

/-- The incoming call and the answer are the two visible events. -/
theorem returns (h : HeapState) (f : Ident) (z : Int) :
    (closedFn.{s} h f z).m_init ~{(closedFn.{s} h f z).m_trans,
      [ERCStart f [], ERCEnd (ValNum z)] }~>ₗ - := by
  unfold closedFn rec_closed rec_mod rec_closed_filter seq_map_mod rec_init
  refine emit (some (ERCStart f [])) ?_
  apply steps_spec_tstep_s; dsimp only
  refine ⟨some (SMEEmit (ERCStart f [])),rfl,?_⟩
  refine steps_spec_step_end _ _ _ _ _ RCStartS ?_
  rintro _ rfl
  refine emit none ?_
  apply steps_spec_tstep_s; dsimp only
  refine ⟨some (SMEReturn (¿ERCall f [] h initial_label_state)),rfl,?_⟩
  refine steps_spec_step_end _ _ _ _ _ RCRecvStartS ?_
  rintro _ rfl
  refine emit none ?_
  apply steps_spec_tstep_s; dsimp only
  -- Pass the request to Waiting, enter the body and allocate its empty frame.
  refine .inl ⟨f,constFn z,[],h,initial_label_state,get?_insert_eq rfl,rfl,rfl,?_⟩
  refine emit none ?_
  apply steps_spec_tstep_s; dsimp only
  obtain ⟨ς,hs⟩ := label_state_call_inhabited f initial_label_state
  refine .inl ⟨constFn z,ς,get?_insert_eq rfl,hs,rfl,fun _ => ?_⟩
  dsimp only [constFn,subst_static,subst_l,List.map_nil]
  refine emit none ?_
  apply steps_spec_tstep_s; dsimp only
  obtain ⟨ιs,ς',ha⟩ := label_state_alloc_list_inhabited [] [] ς rfl
  refine ⟨rfl,[],ιs,h,ς',⟨rfl,rfl⟩,ha,fun _ => ?_⟩
  simp only [List.map_nil,List.nil_append,subst_l,List.zip_nil_right]
  refine emit none ?_
  apply steps_spec_tstep_s; dsimp only
  refine ⟨rfl,?_⟩
  intro h' ς'' _ _
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
  refine emit none ?_
  apply steps_spec_tstep_s; dsimp only
  refine ⟨rfl,?_⟩
  refine emit none ?_
  apply steps_spec_tstep_s; dsimp only
  -- The outgoing return reaches the closing filter, which checks for ValNum.
  refine ⟨some (SMERecv (Outgoing,ERReturn (ValNum z) h' ς'')),rfl,rfl,?_⟩
  refine steps_spec_step_end _ _ _ _ _ RCRunningEndS ?_
  rintro _ rfl
  refine emit none ?_
  apply steps_spec_tstep_s; dsimp only
  refine ⟨none,rfl,?_⟩
  refine steps_spec_step_end _ _ _ _ _ RCRecvEnd1EndS ?_
  rintro _ ⟨u,he,rfl⟩
  cases he
  refine emit (some (ERCEnd (ValNum z))) ?_
  apply steps_spec_tstep_s; dsimp only
  refine ⟨some (SMEEmit (ERCEnd (ValNum z))),rfl,?_⟩
  refine steps_spec_step_end _ _ _ _ _ RCEndS ?_
  exact fun _ _ => LTraceEnd trivial

/-- Once the input has passed through the filter, the next event
from the constant function must be the corresponding return. Each
filter supplies its own reason for excluding the proposed response. -/
theorem exclude_const {E : Type} {m : ModTrans.{s,0} (SMEvent rec_event E)} {u : m.m_state}
    {h : HeapState} {f : Ident} {z : Int} {ς₀ : label_state} {e : E}
    (reject : ∀ (h' : HeapState) (ς : label_state) (σ : RecState.{s}),
      ¬ ((SMFilterRecv (Outgoing,ERReturn (ValNum z) h' ς),σ),u)
        ~{seq_map_trans rec_trans.{s} m,[e] }~>ₗ -) :
    ¬ ((SMProgRecv (Incoming,ERCall f [] h ς₀),rec_init (<[f := constFn z]>∅)),u)
      ~{seq_map_trans rec_trans.{s} m,[e] }~>ₗ - := by
  unfold rec_init
  refine exclude ?_
  dsimp only
  constructor
  case right => intro _ _ _ hfalse; cases hfalse
  intro _ _ _ _ _ _ he
  cases he
  rintro _ rfl
  refine exclude ?_
  dsimp only [List.map_nil]
  constructor
  case right =>
    intro he
    rw [get?_insert_eq rfl] at he
    contradiction
  intro fn ς he _ _ hxs
  rw [get?_insert_eq rfl] at he
  cases he
  cases hxs
  refine ⟨rfl,?_⟩
  dsimp only [constFn,subst_static,subst_l,List.map_nil]
  refine exclude ?_
  dsimp only
  rintro ls ιs h' ς' ha hl _ rfl
  obtain ⟨rfl,rfl⟩ := ha
  refine ⟨by simp,?_⟩
  simp only [List.map_nil,List.nil_append,subst_l,List.zip_nil_right]
  refine exclude ?_
  dsimp only
  rintro _ rfl
  -- Free picks a whole predicate of successors. Exhibit one that still
  -- rules out the claimed suffix, for any label parameters.
  obtain ⟨ς'',hfree⟩ := label_state_free_list_inhabited [] ς'
  refine ⟨h',ς'',rfl,hfree,?_⟩
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
  refine exclude ?_
  dsimp only
  rintro _ rfl
  exact reject _ _ _

/-- Inverting the same run must rule out every alternative step,
including the possibility of an outgoing call. -/
theorem wrong_return (h : HeapState) (f : Ident) (z w : Int) (hne : z ≠ w) :
    ¬ (closedFn.{s} h f z).m_init ~{(closedFn.{s} h f z).m_trans,
      [ERCStart f [], ERCEnd (ValNum w)] }~>ₗ - := by
  unfold closedFn rec_closed rec_mod rec_closed_filter seq_map_mod
  refine exclude ?_
  apply steps_impl_step_end
  intro _ _ hs
  cases hs
  dsimp only
  rintro ys he
  cases he
  refine ⟨_,rfl,?_⟩
  refine exclude ?_
  apply steps_impl_step_end
  intro _ _ hs
  cases hs
  dsimp only
  rintro _ rfl
  refine ⟨_,rfl,?_⟩
  refine exclude_const ?_
  intro h' ς σ
  refine exclude ?_
  apply steps_impl_step_end
  intro _ _ hs
  -- RCRunning can receive a call or a return. Only the latter matches.
  cases hs <;> dsimp only
  · intro he; cases he
  intro he
  cases he
  rintro _ rfl
  refine ⟨_,rfl,?_⟩
  refine exclude ?_
  apply steps_impl_step_end
  intro _ _ hs
  cases hs
  dsimp only
  rintro _ rfl
  refine ⟨_,⟨z,rfl,rfl⟩,?_⟩
  refine exclude ?_
  apply steps_impl_step_end
  intro _ _ hs
  cases hs
  dsimp only
  intro _ he
  cases he
  exact (hne rfl).elim

theorem const_contextual (f : Ident) (z w : Int) :
    rec_ctx_refines.{s} (<[f := constFn z]>∅) (<[f := constFn w]>∅) ↔ z = w := by
  constructor
  · intro ctx
    apply Classical.byContradiction
    intro ne
    -- The empty context satisfies the static-variable side condition.
    have hr := ctx ∅ (by
      intro _ _ lookup
      rw [get?_empty] at lookup
      contradiction)
    unfold rec_syn_link at hr
    rw [map_union_empty,map_union_empty] at hr
    exact wrong_return _ f w z (Ne.symm ne)
      ((trefines_lrefines _ _ hr).lref_subset _ (returns _ f z))
  rintro rfl _ _
  exact trefines.refl _

/-- Folding 10 + 11 to any other integer fails even in the empty context. -/
theorem bad_fold (f : Ident) (z : Int) (ne : z ≠ 21) :
    ¬ rec_ctx_refines.{1} (<[f := constFn z]>∅) (<[f := DimSumTest.Rec.sumFn]>∅) := by
  intro bad
  apply ne
  apply (const_contextual f z 21).mp
  intro C hc
  exact trefines.trans (bad C hc) (DimSumTest.Rec.fold_constants_contextual f C hc)

#print axioms returns
#print axioms wrong_return
#print axioms const_contextual
#print axioms bad_fold

end DimSumTest.RecBehavior
