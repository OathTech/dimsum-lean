module

public import DimSum.Examples.Compiler.Compiler
public import DimSum.Examples.Asm
public import DimSum.Examples.RecToAsm2
import DimSum.Examples.PrintProofs
public import DimSumTest.Examples.RecBehavior
public import DimSum.RefinesMeta

/-!
Observe the result of a compiled nullary function at the assembly interface.
Inverting the same trace as we construct it checks all permitted successors.
Check the return both directly and through the wrapper in compile_correct.
-/

@[expose] public section
namespace DimSumTest.Compiler.Behavior

open DimSum DimSum.Examples Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap
local prefix:max "ι" => Ident.ofString

section Steps
variable {ins : GMap Int asm_instr} {rs : GMap Ident Int} {mem : GMap Int (Option Int)}
  {es : asm_instr} {e : asm_event}

private def emits (ins : GMap Int asm_instr) (rs : GMap Ident Int) (mem : GMap Int (Option Int))
    (es : asm_instr) (e : asm_event) : Prop :=
  ⟨ARunning es,rs,mem,ins⟩ ~{asm_trans.{0},[e] }~>ₗ -

private theorem enter {i : asm_instr} (h : ins !! (rs !!! ι"PC") = some i) :
    asm_init ins ~{asm_trans.{0},[(Incoming,EAJump rs mem),e] }~>ₗ - ↔ emits ins rs mem [] e := by
  constructor
  · intro ht
    obtain ⟨_,_,_,hs,he,hn⟩ := lhas_trace_cons_iff.mp ht
    cases hs
    cases he
    exact hn _ rfl
  · exact fun ht => LTraceStep (xs := [e]) (SRecvJump rfl h) (by rintro _ rfl; exact ht) rfl

private theorem fetch (h : ins !! (rs !!! ι"PC") = some es) :
    emits ins rs mem [] e ↔ emits ins rs mem es e := by
  constructor
  · intro ht
    obtain ⟨_,_,_,hs,he,hn⟩ := lhas_trace_cons_iff.mp ht
    cases hs with
    | SJumpInternal hp hi =>
      rw [← hp,h] at hi
      cases hi
      cases he
      exact hn _ rfl
    | SJumpExternal hp hi => rw [← hp,h] at hi; contradiction
  · exact fun ht => LTraceStep (xs := [e]) (SJumpInternal rfl h) (by rintro _ rfl; exact ht) rfl

private theorem leave (h : ins !! (rs !!! ι"PC") = none) :
    emits ins rs mem [] e ↔ e = (Outgoing,EAJump rs mem) := by
  constructor
  · intro ht
    obtain ⟨_,_,_,hs,he,_⟩ := lhas_trace_cons_iff.mp ht
    cases hs with
    | SJumpInternal hp hi => rw [← hp,h] at hi; contradiction
    | SJumpExternal => cases he; rfl
  · rintro rfl
    exact LTraceStep (xs := []) (SJumpExternal rfl h) (fun _ _ => LTraceEnd trivial) rfl

private theorem write {r f} :
    emits ins rs mem (WriteReg r f :: es) e ↔ emits ins (<[r := f rs]>rs) mem es e := by
  constructor
  · intro ht
    obtain ⟨_,_,_,hs,he,hn⟩ := lhas_trace_cons_iff.mp ht
    cases hs
    cases he
    exact hn _ rfl
  · exact fun ht => LTraceStep (xs := [e]) SWriteReg (by rintro _ rfl; exact ht) rfl

private theorem load {r b f v} (h : mem !! f (rs !!! b) = some (some v)) :
    emits ins rs mem (ReadMem r b f :: es) e ↔ emits ins (<[r := v]>rs) mem es e := by
  constructor
  · intro ht
    obtain ⟨_,_,_,hs,he,hn⟩ := lhas_trace_cons_iff.mp ht
    cases hs
    cases he
    exact hn _ ⟨_,h,rfl⟩
  · intro ht
    refine LTraceStep (xs := [e]) SReadMem ?_ rfl
    rintro _ ⟨u,hu,rfl⟩
    rw [h] at hu
    cases hu
    exact ht

private theorem store {r b f v} (h : mem !! f (rs !!! b) = some (some v)) :
    emits ins rs mem (WriteMem r b f :: es) e ↔
      emits ins rs (<[f (rs !!! b) := some (rs !!! r)]>mem) es e := by
  constructor
  · intro ht
    obtain ⟨_,_,_,hs,he,hn⟩ := lhas_trace_cons_iff.mp ht
    cases hs
    cases he
    exact hn _ ⟨_,h,rfl⟩
  · intro ht
    refine LTraceStep (xs := [e]) SWriteMem ?_ rfl
    rintro _ ⟨u,hu,rfl⟩
    rw [h] at hu
    cases hu
    exact ht

end Steps

attribute [local instance] default_rec_label_params

def table : GMap Ident Int := <[ι"main" := 100]>∅

def code (z : Int) : List DeepAsmInstr :=
  [Aload ι"R17" ι"SP" (-1), Astore ι"R30" ι"SP" (-1),
   Aadd ι"SP" ι"SP" (ImmediateOp (-1)), Amov ι"R0" (ImmediateOp z),
   Aadd ι"SP" ι"SP" (ImmediateOp 1), Aload ι"R30" ι"SP" (-1), Aret]

theorem compiled (z : Int) :
    compile table 0 (DimSumTest.RecBehavior.constFn z) = CSuccess (code z) := by cbv

def instructions (z : Int) := deep_to_asm_instrs 100 (code z)

def initial : GMap Ident Int := <[ι"PC" := 100]>(<[ι"SP" := 1]>(<[ι"R30" := 50]>∅))

private theorem at_pc {z : Int} {rs : GMap Ident Int} (n : Nat) (hn : n < 7)
    (hp : rs !!! ι"PC" = 100 + n) :
    instructions z !! (rs !!! ι"PC") = some (deep_to_asm_instr (getElem (code z) n hn)) := by
  rw [instructions,deep_to_asm_instrs_lookup_nat n _ _ _ hp,List.getElem?_eq_getElem hn]
  rfl

private theorem entry (z : Int) :
    instructions z !! (initial !!! ι"PC") =
      some (deep_to_asm_instr (Aload ι"R17" ι"SP" (-1))) :=
  at_pc 0 (by decide) (by rw [initial,lookup_total_insert_eq]; rfl)

private theorem advance {z : Int} {rs : GMap Ident Int} {mem : GMap Int (Option Int)}
    {e : asm_event} (n : Nat) (hn : n < 7) (hp : rs !!! ι"PC" = 100 + n) :
    emits (instructions z) rs mem [] e ↔
      emits (instructions z) rs mem (deep_to_asm_instr (getElem (code z) n hn)) e :=
  fetch (at_pc n hn hp)

local macro "simpl_regs" : tactic =>
  `(tactic| simp (disch := decide) only [initial,lookup_total_insert_ne,lookup_total_insert_eq,
    op_lookup, Int.reduceAdd, and_self])

local macro "fetch_at " n:num : tactic =>
  `(tactic| (refine (advance $n (by decide) ?_).trans ?_; · simpl_regs; rfl))

/-- A mapped stack cell suffices. There is exactly one possible second
event, returning the result in R0 with the stack pointer restored. -/
theorem run (z : Int) (mem : GMap Int (Option Int)) (v : Int) (hm : mem !! 0 = some (some v)) :
    ∃ rs : GMap Ident Int, (∀ e, asm_init (instructions z) ~{asm_trans.{0},
      [(Incoming,EAJump initial mem),e] }~>ₗ - ↔
        e = (Outgoing,EAJump rs (<[0 := some 50]>mem))) ∧
      rs !!! ι"R0" = z ∧ rs !!! ι"SP" = 1 ∧ rs !!! ι"PC" = 50 := by
  apply Exists.intro
  constructor
  · intro e
    rw [enter (entry z),fetch (entry z)]
    refine (load (v := v) ?_).trans ?_
    · simpl_regs
      exact hm
    refine write.trans ?_
    fetch_at 1
    refine (store (v := v) ?_).trans ?_
    · simpl_regs
      exact hm
    refine write.trans ?_
    fetch_at 2
    refine write.trans (write.trans ?_)
    fetch_at 3
    refine write.trans (write.trans ?_)
    fetch_at 4
    refine write.trans (write.trans ?_)
    fetch_at 5
    refine (load (v := 50) ?_).trans ?_
    · simpl_regs
      exact get?_insert_eq rfl
    refine write.trans ?_
    fetch_at 6
    refine write.trans ?_
    simpl_regs
    apply leave
    rw [lookup_total_insert_eq,instructions,deep_to_asm_instrs,lookup_map_seqZ_None]
    exact .inl (by decide)
  · simpl_regs

/-- Use the public compiler projection, which requires a successful compilation. -/
def binary (z : Int) : Module.{0} asm_event :=
  asm_mod (deep_to_asm_instrs 100 (r2a_compile table 0 (DimSumTest.RecBehavior.constFn z)))

private theorem binary_eq (z : Int) : binary z = asm_mod (instructions z) := by
  have h := (r2a_compile_success table 0 (DimSumTest.RecBehavior.constFn z)).symm.trans (compiled z)
  unfold binary
  rw [CompilerSuccess.CSuccess.inj h]
  rfl

/-- Even one concrete call distinguishes the actual compiler outputs. -/
theorem compiled_refines_iff (z w : Int) : trefines (binary z) (binary w) ↔ z = w := by
  constructor
  · rw [binary_eq,binary_eq]
    intro h
    let mem : GMap Int (Option Int) := <[0 := some 0]>∅
    have hm : mem !! 0 = some (some 0) := get?_insert_eq rfl
    obtain ⟨r,hr,hz,_⟩ := run z mem 0 hm
    obtain ⟨s,hs,hw,_⟩ := run w mem 0 hm
    have ht := (trefines_lrefines _ _ h).lref_subset _ ((hr _).mpr rfl)
    have he := (hs _).mp ht
    cases he
    exact hz.symm.trans hw
  · rintro rfl
    exact trefines.refl _

/-- For these nullary functions, the comparison of open assembly modules agrees
with the contextual judgment on the Rec functions under the default labels. -/
theorem agrees_with_rec (z w : Int) :
    trefines (binary z) (binary w) ↔
      rec_ctx_refines.{0} (<[ι"main" := DimSumTest.RecBehavior.constFn z]>∅)
        (<[ι"main" := DimSumTest.RecBehavior.constFn w]>∅) :=
  (compiled_refines_iff z w).trans (DimSumTest.RecBehavior.const_contextual _ _ _).symm

/-- An absent slot leaves no successors to check. A mapped guard page
halts the machine. Neither can be used to test the returned value. -/
theorem stack_controls (z : Int) (e : asm_event) :
    (asm_init (instructions z) ~{asm_trans.{0},[(Incoming,EAJump initial ∅),e] }~>ₗ -) ∧
    ¬ asm_init (instructions z) ~{asm_trans.{0},
      [(Incoming,EAJump initial (<[0 := none]>∅)),e] }~>ₗ - := by
  rw [enter (entry z),fetch (entry z),enter (entry z),fetch (entry z)]
  constructor
  · refine LTraceStep (xs := [e]) SReadMem ?_ rfl
    rintro _ ⟨_,h,_⟩
    rw [get?_empty] at h
    contradiction
  · intro ht
    obtain ⟨_,_,_,hs,he,hn⟩ := lhas_trace_cons_iff.mp ht
    cases hs
    cases he
    have halt := hn _ ⟨none,by simpl_regs; exact get?_insert_eq rfl,rfl⟩
    obtain ⟨_,_,_,step,_⟩ := lhas_trace_cons_iff.mp halt
    cases step

section Wrapper
open Iris Iris.BI Iris.ORA Iris.Std.LawfulFiniteMap BigSepL2 DimSumTest.RecBehavior
local stepindex Nat
local bi (UPred rec_to_asmUR)

/-- The specification has a fixed address range and no static data.
It depends only on the source function, independently of the compiler. -/
noncomputable abbrev wrapped (w : Int) : Module.{0} asm_event :=
  rec_to_asm (LawfulSet.ofList (seqZ 100 7)) table ∅ ∅
    (rec_mod (<[ι"main" := constFn w]>∅))

private theorem accepts (z : Int) : trefines (binary z) (wrapped z) := by
  have layout : (FiniteMap.dom_set (instructions z) : GSet Int) =
      LawfulSet.ofList (seqZ 100 7) := by
    apply LawfulSet.ext
    intro i
    rw [mem_dom_set,instructions,deep_to_asm_instrs_is_Some,← LawfulSet.mem_ofList,elem_of_seqZ]
    rfl
  rw [binary_eq,wrapped,← layout]
  refine compile_correct 0 _ _ _ (code z) _ 100 _ _ (compiled z) rfl
    (get?_insert_eq rfl) ?_ ?_ rfl rfl
  · intro f pc h
    simp only [table,get?_insert_some_iff,get?_empty,reduceCtorEq,and_false,or_false] at h
    obtain ⟨rfl,rfl⟩ := h
    have he : (instructions z !! 100).isSome :=
      (deep_to_asm_instrs_is_Some 100 (code z) 100).mpr (by simp [code])
    simp [Option.ne_none_iff_isSome.mpr he]
  · simp [constFn]

-- The wrapper needs a guard page below the mapped slot. Reason about
-- the range of the guard without reducing its 4,096 entries.
private theorem stack_zero : r2a_mem_stack_mem 1 1 !! 0 = some (some 0) := by
  unfold r2a_mem_stack_mem
  rw [lookup_union_r,lookup_map_seqZ_Some]
  · exact ⟨by decide,rfl⟩
  · rw [lookup_map_seqZ_None,List.length_replicate,← lock Int.toNat]
    exact .inr (by decide)

private theorem wrapper_return (w : Int) (rs : GMap Ident Int) (mem : GMap Int (Option Int))
    (ht : (wrapped w).m_init ~{(wrapped w).m_trans,
      [(Incoming,EAJump initial (r2a_mem_stack_mem 1 1)),(Outgoing,EAJump rs mem)] }~>ₗ -) :
    rs !!! ι"R0" = w := by
  apply Decidable.byContradiction
  intro hbad
  revert ht
  unfold wrapped rec_to_asm rec_to_asm_trans rec_mod
  refine exclude ?_
  dsimp only
  intro e ys he
  cases he
  refine exclude ?_
  dsimp only [rec_to_asm_pre,pp_to_ex]
  have hp : initial !!! ι"PC" = 100 := by simpl_regs
  have hs : initial !!! ι"SP" = 1 := by simpl_regs
  have hl : initial !!! ι"R30" = 50 := by simpl_regs
  -- Select the legal call with no arguments and an empty Rec heap.
  refine ⟨true,∅,1,[],[],ι"main",?_,?_,?_,r2a_f2i_full table,?_,?_⟩
  · simp [r2a_args_pure]
  · rw [hp,← LawfulSet.mem_ofList,elem_of_seqZ]
    decide
  · rw [hl,← LawfulSet.mem_ofList,elem_of_seqZ]
    decide
  · refine PrintProofs.initial_sat _ _ _ _ _ _ ?_ (disjoint_empty_right _) ?_
    · rw [hp,table,get?_insert_eq rfl]
    · rw [hs,map_union_empty]
  rintro _ rfl
  refine exclude_const ?_
  intro h ς σ
  refine exclude ?_
  dsimp only [rec_to_asm_post,pp_to_all]
  intro _ rs' mem' sz avs old cs _ hreg _ rest hsat _ he
  cases he
  intro _
  apply hbad
  -- The calling convention puts the head of the result list in R0.
  -- Satisfiability of the value relation determines that head.
  rw [hreg.1]
  simp only [vals_of_event] at hsat
  iSatStart hsat
  iintro ⟨-,⟨⟨-,-,hv⟩,-⟩,-⟩
  icases bigSepL2_cons_inv_left.mp $$ hv with ⟨%a,%as',%ha,hv,-⟩
  rw [r2a_val_rel]
  icases hv with %hv
  iSatStop
  subst avs
  exact hv

/-- The conclusion of compile_correct distinguishes every wrong
integer result even after wrapping the Rec function. -/
theorem wrapper_refines_iff (z w : Int) : trefines (binary z) (wrapped w) ↔ z = w := by
  constructor
  · intro h
    rw [binary_eq] at h
    obtain ⟨rs,hr,hz,_⟩ := run z _ 0 stack_zero
    have ht := (trefines_lrefines _ _ h).lref_subset _ ((hr _).mpr rfl)
    exact hz.symm.trans (wrapper_return w rs _ ht)
  · rintro rfl
    exact accepts _

end Wrapper

#print axioms compiled
#print axioms run
#print axioms compiled_refines_iff
#print axioms agrees_with_rec
#print axioms stack_controls
#print axioms wrapper_refines_iff

end DimSumTest.Compiler.Behavior
