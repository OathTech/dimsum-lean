/-
DimSum, dimsum/itree/asm.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ITree.Upstream
public import DimSum.ITree.Events
import DimSum.Universes
import DimSum.Module
import DimSum.Axioms
public import DimSum.ITreeMod
public import DimSum.Examples.Asm

/-! The interaction-tree interpreter for assembly and both directions of trace refinement. -/

@[expose] public section

noncomputable section
namespace DimSum.ITree

open DimSum.Examples Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap

local prefix:max "ι" => Ident.ofString
local notation "Regs" => GMap Ident Int
local notation "Mem" => GMap Int (Option Int)
local notation "Code" => GMap Int asm_instr
local notation "AS" => (AsmState : Type)
local notation "AsmE" => moduleE asm_event AS
local notation "Tree" => itree AsmE void
local notation "AT" => itree_trans asm_event AS

section State

variable {E : Type → Type _} [stateE AS -< E]

@[rocq_alias dimsum.core.itree.asm.set_asm_run_state]
def set_asm_run_state (i : AsmRunState) : itree E PUnit :=
  ITree.bind (get_state (S := AS)) fun σ =>
    set_state (AsmState.mk i σ.asm_regs σ.asm_mem σ.asm_instrs : AS)

@[rocq_alias dimsum.core.itree.asm.set_asm_regs]
def set_asm_regs (rs : Regs) : itree E PUnit :=
  ITree.bind (get_state (S := AS)) fun σ =>
    set_state (AsmState.mk σ.asm_cur_instr rs σ.asm_mem σ.asm_instrs : AS)

@[rocq_alias dimsum.core.itree.asm.set_asm_mem]
def set_asm_mem (mem : Mem) : itree E PUnit :=
  ITree.bind (get_state (S := AS)) fun σ =>
    set_state (AsmState.mk σ.asm_cur_instr σ.asm_regs mem σ.asm_instrs : AS)

end State

@[rocq_alias dimsum.core.itree.asm.asm_itree]
def asm_itree : Tree :=
  ITree.forever (ITree.bind (get_state (S := AS)) fun s =>
    match s.asm_cur_instr with
    | ARunning (WriteReg r f :: es) =>
      ITree.bind (set_asm_regs (<[r := f s.asm_regs]>s.asm_regs)) fun _ =>
      set_asm_run_state (ARunning es)
    | ARunning (ReadMem r₁ r₂ f :: es) =>
      ITree.bind ((s.asm_mem !! f (s.asm_regs !!! r₂)) ?ᵢ) fun v =>
      ITree.bind (v !ᵢ) fun v' =>
      ITree.bind (set_asm_regs (<[r₁ := v']>s.asm_regs)) fun _ =>
      set_asm_run_state (ARunning es)
    | ARunning (WriteMem r₁ r₂ f :: es) =>
      ITree.bind ((s.asm_mem !! f (s.asm_regs !!! r₂)) ?ᵢ) fun mv =>
      ITree.bind (mv !ᵢ) fun _ =>
      ITree.bind (set_asm_mem (<[f (s.asm_regs !!! r₂) := some (s.asm_regs !!! r₁)]>s.asm_mem)) fun _ =>
      set_asm_run_state (ARunning es)
    | ARunning (Syscall :: es) =>
      ITree.bind (visible (EV := asm_event) (Outgoing,EASyscallCall (extract_syscall_args s.asm_regs) s.asm_mem)) fun _ =>
      ITree.bind (demonic Int) fun ret => ITree.bind (demonic Mem) fun mem' =>
      ITree.bind (visible (EV := asm_event) (Incoming,EASyscallRet ret mem')) fun _ =>
      ITree.bind (set_asm_regs (<[ι"R0" := ret]>s.asm_regs)) fun _ =>
      ITree.bind (set_asm_mem mem') fun _ =>
      set_asm_run_state (ARunning es)
    | ARunning [] =>
      let pc := s.asm_regs !!! ι"PC"
      match s.asm_instrs !! pc with
      | some es => set_asm_run_state (ARunning es)
      | none =>
        ITree.bind (visible (EV := asm_event) (Outgoing,EAJump s.asm_regs s.asm_mem)) fun _ =>
        set_asm_run_state AWaiting
    | AWaiting =>
      ITree.bind (demonic Regs) fun regs' =>
      ITree.bind (demonic Mem) fun mem' =>
      let pc := regs' !!! ι"PC"
      ITree.bind ((s.asm_instrs !! pc) !ᵢ) fun _ =>
      ITree.bind (visible (EV := asm_event) (Incoming,EAJump regs' mem')) fun _ =>
      ITree.bind (set_asm_regs regs') fun _ =>
      ITree.bind (set_asm_mem mem') fun _ =>
      set_asm_run_state (ARunning [])
    | AHalted => NB
    | _ => UB)

private def asm_loop (ins : Code) (_ : Ordinal.{1}) (x : ITreeState asm_event AS) (y : AsmState.{1}) : Prop :=
  let (t,⟨i₁,rs₁,m₁,ins₁⟩) := x
  let ⟨i₂,rs₂,m₂,ins₂⟩ := y
  t ⊒ ↓ᵢasm_itree ∧ i₁ = i₂ ∧ rs₁ = rs₂ ∧ m₁ = m₂ ∧ ins₁ = ins₂ ∧ ins₁ = ins ∧
    match i₁ with
    | AWaitingSyscall _ => False
    | _ => True

@[rocq_alias dimsum.core.itree.asm.asm_itree_refines_asm]
theorem asm_itree_refines_asm (ins : Code) :
    trefines (itree_mod asm_itree (asm_init ins)) (asm_mod.{1} ins) := by
  apply tsim_implies_trefines
  intro n₀
  refine tsim_remember (asm_loop ins) _ _ _ _ ?_ (fun _ _ _ _ _ h => h) ?_
  · exact ⟨Std.Refl.refl _,rfl,rfl,rfl,rfl,rfl,trivial⟩
  rintro n _ loop ⟨t,⟨i₁,rs₁,m₁,ins₁⟩⟩ ⟨i,rs,m,ins₂⟩ h
  dsimp only [asm_loop] at h
  obtain ⟨ht,rfl,rfl,rfl,rfl,rfl,h⟩ := h
  unfold asm_itree at ht
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_i
  rw [← asm_itree]
  intro_itree
  tstep_i
  unfold itree_mod_rel
  dsimp only [set_asm_run_state,set_asm_regs,set_asm_mem]
  intro u hu
  cases i₁ with
  | AWaitingSyscall => contradiction
  | AHalted =>
    dsimp only at hu
    haveI : ITreeModEq u _ := ⟨hu⟩
    tstep_i
  | AWaiting =>
    dsimp only at hu
    haveI : ITreeModEq u _ := ⟨hu⟩
    tstep_i
    intro regs'
    intro_itree
    tstep_i
    intro mem'
    intro_itree
    tstep_i
    intro i' hi
    intro_itree
    tstep_i; intro_itree
    tstep_s
    refine ⟨_,_,regs',mem',rfl,hi,rfl,?_⟩
    iterate 7 (tstep_i; intro_itree)
    exact loop _ _ _ (o_le.refl _) ⟨itree_mod_eq_proof,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | ARunning is =>
    rcases is with _ | ⟨op,es⟩
    · dsimp only at hu
      cases hi : ins₁ !! (rs₁ !!! ι"PC") with
      | some is =>
        simp only [hi] at hu
        haveI : ITreeModEq u _ := ⟨hu⟩
        iterate 3 (tstep_i; intro_itree)
        tstep_s
        refine ⟨_,rfl,?_⟩
        rw [hi]
        exact loop _ _ _ (o_le.refl _) ⟨itree_mod_eq_proof,rfl,rfl,rfl,rfl,rfl,trivial⟩
      | none =>
        simp only [hi] at hu
        haveI : ITreeModEq u _ := ⟨hu⟩
        tstep_i; intro_itree
        tstep_s
        refine ⟨_,rfl,?_⟩
        rw [hi]
        refine ⟨rfl,?_⟩
        iterate 3 (tstep_i; intro_itree)
        exact loop _ _ _ (o_le.refl _) ⟨itree_mod_eq_proof,rfl,rfl,rfl,rfl,rfl,trivial⟩
    cases op <;> dsimp only at hu <;> haveI : ITreeModEq u _ := ⟨hu⟩
    case WriteReg =>
      iterate 5 (tstep_i; intro_itree)
      tstep_s
      exact loop _ _ _ (o_le.refl _) ⟨itree_mod_eq_proof,rfl,rfl,rfl,rfl,rfl,trivial⟩
    case ReadMem | WriteMem =>
      tstep_s
      intro mv hm
      tstep_i
      refine ⟨mv,hm,?_⟩
      intro_itree
      tstep_i
      rintro v rfl
      intro_itree
      iterate 5 (tstep_i; intro_itree)
      exact loop _ _ _ (o_le.refl _) ⟨itree_mod_eq_proof,rfl,rfl,rfl,rfl,rfl,trivial⟩
    case Syscall =>
      tstep_i; intro_itree
      tstep_s
      refine ⟨rfl,?_⟩
      tstep_i
      intro ret
      intro_itree
      tstep_i
      intro mem'
      intro_itree
      tstep_i; intro_itree
      tstep_s
      refine ⟨ret,mem',rfl,?_⟩
      iterate 7 (tstep_i; intro_itree)
      exact loop _ _ _ (o_le.refl _) ⟨itree_mod_eq_proof,rfl,rfl,rfl,rfl,rfl,trivial⟩

@[rocq_alias dimsum.core.itree.asm.asm_refines_asm_itree]
theorem asm_refines_asm_itree (ins : Code) :
    trefines (asm_mod.{1} ins) (itree_mod asm_itree (asm_init ins)) := by
  apply tsim_implies_trefines
  intro n₀
  refine tsim_remember (mi := asm_trans.{1}) (ms := AT)
    (fun n y x => asm_loop ins n x y) _ _ _ _ ?_ (fun _ _ _ _ _ h => h) ?_
  · exact ⟨Std.Refl.refl _,rfl,rfl,rfl,rfl,rfl,trivial⟩
  rintro n _ loop ⟨i,rs,m,ins₂⟩ ⟨t,⟨i₁,rs₁,m₁,ins₁⟩⟩ h
  dsimp only [asm_loop] at h
  obtain ⟨ht,rfl,rfl,rfl,rfl,rfl,h⟩ := h
  unfold asm_itree at ht
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_s
  rw [← asm_itree]
  intro_itree
  tstep_s
  unfold itree_mod_rel
  dsimp only [set_asm_run_state,set_asm_regs,set_asm_mem]
  intro u hu
  cases i₁ with
  | AWaitingSyscall => contradiction
  | AHalted =>
    tstep_i
  | AWaiting =>
    dsimp only at hu
    haveI : ITreeModEq u _ := ⟨hu⟩
    tstep_i
    rintro _ i' regs' mem' rfl hi
    tstep_s
    refine ⟨regs',?_⟩
    intro_itree
    tstep_s
    refine ⟨mem',?_⟩
    intro_itree
    tstep_s
    refine ⟨i',hi,?_⟩
    intro_itree
    tstep_s
    refine ⟨rfl,?_⟩
    intro_itree
    iterate 7 (tstep_s; intro_itree)
    exact loop _ _ _ (o_le.refl _) ⟨itree_mod_eq_proof,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | ARunning is =>
    rcases is with _ | ⟨op,es⟩
    · dsimp only at hu
      tstep_i
      rintro _ rfl
      cases hi : ins₁ !! (rs₁ !!! ι"PC") with
      | some is =>
        simp only [hi] at hu
        haveI : ITreeModEq u _ := ⟨hu⟩
        iterate 3 (tstep_s; intro_itree)
        exact loop _ _ _ (o_le.refl _) ⟨itree_mod_eq_proof,rfl,rfl,rfl,rfl,rfl,trivial⟩
      | none =>
        simp only [hi] at hu
        haveI : ITreeModEq u _ := ⟨hu⟩
        tstep_s
        refine ⟨rfl,?_⟩
        intro_itree
        iterate 3 (tstep_s; intro_itree)
        exact loop _ _ _ (o_le.refl _) ⟨itree_mod_eq_proof,rfl,rfl,rfl,rfl,rfl,trivial⟩
    cases op <;> dsimp only at hu <;> haveI : ITreeModEq u _ := ⟨hu⟩
    case WriteReg =>
      tstep_i
      iterate 5 (tstep_s; intro_itree)
      exact loop _ _ _ (o_le.refl _) ⟨itree_mod_eq_proof,rfl,rfl,rfl,rfl,rfl,trivial⟩
    case ReadMem | WriteMem =>
      tstep_s
      intro mv hm
      intro_itree
      tstep_i
      refine ⟨mv,hm,?_⟩
      cases mv with
      | none => tstep_i
      | some v =>
        tstep_s
        refine ⟨v,rfl,?_⟩
        intro_itree
        iterate 5 (tstep_s; intro_itree)
        exact loop _ _ _ (o_le.refl _) ⟨itree_mod_eq_proof,rfl,rfl,rfl,rfl,rfl,trivial⟩
    case Syscall =>
      tstep_i
      tstep_s
      refine ⟨rfl,?_⟩
      intro_itree
      tstep_i
      intro ret mem'
      tstep_s
      refine ⟨ret,?_⟩
      intro_itree
      tstep_s
      refine ⟨mem',?_⟩
      intro_itree
      tstep_s
      refine ⟨rfl,?_⟩
      intro_itree
      iterate 7 (tstep_s; intro_itree)
      exact loop _ _ _ (o_le.refl _) ⟨itree_mod_eq_proof,rfl,rfl,rfl,rfl,rfl,trivial⟩

end DimSum.ITree
