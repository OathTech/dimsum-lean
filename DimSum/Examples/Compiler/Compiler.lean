/-
DimSum, dimsum_examples/compiler/compiler.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
public import DimSum.Examples.Rec
public import DimSum.Examples.Asm
public import DimSum.Examples.RecToAsm2
public import DimSum.Examples.R2ABijVertical2
public import DimSum.Examples.Compiler.Monad
public import DimSum.Examples.Compiler.LinearRec
public import DimSum.Examples.Compiler.SSA
public import DimSum.Examples.Compiler.Linearize
public import DimSum.Examples.Compiler.Mem2Reg
public import DimSum.Examples.Compiler.Codegen

/-! Compiling Rec functions to Asm and composing the pass proofs. -/

@[expose] public section

namespace DimSum.Examples

open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap
attribute [local instance] default_rec_label_params
local prefix:max "ι" => Ident.ofString
universe s

@[rocq_alias dimsum.examples.compiler.compiler.tmp_var_ne_ssa_var]
theorem tmp_var_ne_ssa_var (n₁ : Nat) (s : Ident) (n₂ : Nat) :
    tmp_var n₁ ≠ ssa_var s n₂ := by
  intro he
  rw [string_list_eq,tmp_var,ssa_var,string_to_list_app,string_to_list_app] at he
  have h := congrArg List.getLast? he
  have hl : (pretty_N n₂).getLast? = some (pretty_N_char (n₂ % 10)) := pretty_N_last n₂
  simp only [string_to_list,List.getLast?_append,hl] at h
  have hc : (36 : UInt8) = pretty_N_char (n₂ % 10) := Option.some.inj h
  exact (by decide : (36 : UInt8) ∉ digits) (hc.symm ▸ pretty_N_char_digits _)

@[rocq_alias dimsum.examples.compiler.compiler.compile_error]
inductive CompileError where
  | CodegenError (e : cr2a_codegen.Error)

attribute [rocq_alias dimsum.examples.compiler.compiler.CodegenError] CompileError.CodegenError
export CompileError (CodegenError)

@[rocq_alias dimsum.examples.compiler.compiler.compile_ssa]
def compile_ssa (fn : FnDef) : StaticFnDef :=
  let st := fndef_to_static_fndef fn
  cr2a_ssa.pass_fn st

@[rocq_alias dimsum.examples.compiler.compiler.compile_linear]
def compile_linear (fn : FnDef) : CompilerSuccess CompileError LFnDef :=
  let ssa := compile_ssa fn
  compiler_success_fmap_error (fun x : cr2a_linearize.Error => nomatch x) (cr2a_linearize.pass_fn ssa)

@[rocq_alias dimsum.examples.compiler.compiler.compile_mem2reg]
def compile_mem2reg (fn : FnDef) : CompilerSuccess CompileError LFnDef :=
  cr2a_mem2reg.pass_fn <$> compile_linear fn

@[rocq_alias dimsum.examples.compiler.compiler.compile]
def compile (f2i : GMap Ident Int) (statics_base : Int) (fn : FnDef) :
    CompilerSuccess CompileError (List DeepAsmInstr) :=
  compile_mem2reg fn >>= fun opt =>
    compiler_success_fmap_error CodegenError (cr2a_codegen.pass_fn f2i statics_base opt)

/-- Project the code for a concrete example. A compilation error fails elaboration. -/
@[rocq_alias dimsum.examples.compiler.compiler.r2a_compile]
def r2a_compile (f2i : GMap Ident Int) (statics_base : Int) (f : FnDef)
    (ok : (match compile f2i statics_base f with | CSuccess _ => True | CError _ => False) := by cbv) :
    List DeepAsmInstr :=
  match he : compile f2i statics_base f with
  | CSuccess i => i
  | CError _ => False.elim (by rw [he] at ok; exact ok)

theorem r2a_compile_success (f2i : GMap Ident Int) (statics_base : Int) (f : FnDef)
    (ok : (match compile f2i statics_base f with | CSuccess _ => True | CError _ => False) := by cbv) :
    compile f2i statics_base f = CSuccess (r2a_compile f2i statics_base f ok) := by
  unfold r2a_compile
  split
  · assumption
  next he => rw [he] at ok; contradiction

@[rocq_alias dimsum.examples.compiler.compiler.compile_correct]
theorem compile_correct (statics_base : Int) (f2i : GMap Ident Int) (f : Ident) (fn : FnDef)
    (dins : List DeepAsmInstr) (ins : GMap Int asm_instr) (a : Int)
    (minit : GMap Int (Option Int)) (hinit : GMap Prov (GMap Int RecVal))
    (hc : compile f2i statics_base fn = CSuccess dins)
    (he : ins = deep_to_asm_instrs a dins)
    (ha : f2i !! f = some a)
    (hf : map_Forall (fun f' i' => ins !! i' = none ↔ f' ≠ f) f2i)
    (hs : ∀ z ∈ fn.fd_static_vars.map Prod.snd, 0 ≤ z)
    (hm : minit = cr2a_codegen.init_mem_statics statics_base fn.fd_static_vars)
    (hh : hinit = fd_init_heap f fn.fd_static_vars) :
    trefines (asm_mod.{s} ins)
      (rec_to_asm (FiniteMap.dom_set ins) f2i minit hinit (rec_mod (<[f := fn]>∅))) := by
  unfold compile at hc
  obtain ⟨x,hx,hg⟩ := (compiler_success_bind_success CompileError LFnDef (List DeepAsmInstr) _ _ _).mp hc
  unfold compile_mem2reg at hx
  obtain ⟨y,hy,rfl⟩ := (compiler_success_fmap_success CompileError LFnDef LFnDef _ _ _).mp hx
  have hl := (compiler_success_fmap_error_success cr2a_linearize.Error CompileError LFnDef _ _ _).mp hy
  have hcg := (compiler_success_fmap_error_success cr2a_codegen.Error CompileError
    (List DeepAsmInstr) _ _ _).mp hg
  subst minit hinit
  have hd : (y.lfd_args ++ (y.lfd_static_vars.map Prod.fst ++ y.lfd_vars.map Prod.fst)).Nodup := by
    rw [cr2a_linearize.pass_fn_args _ _ hl,cr2a_linearize.pass_fn_vars _ _ hl,
      cr2a_linearize.pass_fn_statics _ _ hl]
    exact cr2a_ssa.pass_fn_args_NoDup _
  have hsize : (compile_ssa fn).sfd_static_vars.map Prod.snd = fn.fd_static_vars.map Prod.snd :=
    cr2a_ssa.pass_fn_statics_eq_snd (fndef_to_static_fndef fn)
  refine trefines.trans (cr2a_codegen.pass_fn_correct _ _ _ _ _ _ _ hcg he ha
    (cr2a_mem2reg.NoDup_pass_fn _ hd) hf ?_) ?_
  · rw [cr2a_mem2reg.pass_fn_statics,cr2a_linearize.pass_fn_statics _ _ hl,hsize]
    exact hs
  refine trefines.trans (rec_to_asm_trefines _ _ _ _ _ _ (cr2a_mem2reg.pass_fn_correct _ _ hd)) ?_
  rw [cr2a_mem2reg.pass_fn_statics]
  refine trefines.trans (r2a_bij_vertical_N _ _ _ _ _ _) ?_
  rw [cr2a_linearize.pass_fn_statics _ _ hl,fd_init_heap_ext _ _ _ hsize,
    cr2a_codegen.init_mem_statics_ext _ _ _ hsize]
  apply rec_to_asm_trefines
  refine trefines.trans (cr2a_linearize.pass_fn_correct f _ _ hl ?_ ?_) ?_
  · rw [compile_ssa,cr2a_ssa.pass_fn_vars]
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj hij
    rw [List.getElem_mapIdx,List.getElem_mapIdx] at hij
    exact (ssa_var_inj.inj2 _ _ _ _ hij).2
  · rw [compile_ssa,cr2a_ssa.pass_fn_vars]
    intro i h
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_mapIdx] at he
    exact tmp_var_ne_ssa_var _ _ _ he.symm
  refine trefines.trans (cr2a_ssa.pass_fn_correct f _) ?_
  unfold rec_static_mod rec_mod rec_static_init
  rw [map_insert,map_empty,static_fndef_to_fndef_to_static_fndef]
  exact trefines.refl _

namespace cr2a_test

@[rocq_alias dimsum.examples.compiler.compiler.cr2a_test.test_fn_1]
def test_fn_1 : FnDef :=
  ⟨[ι"x"],[(ι"s",42)],[(ι"y",1)],
    BinOp (BinOp (Var ι"x") OffsetOp (Val (ValNum 2))) AddOp
      (Call (Val (ValFn ι"f")) [Load (Var ι"x"),Load (Var ι"y"),Val (ValNum 1)]),rfl⟩

@[rocq_alias dimsum.examples.compiler.compiler.cr2a_test.test_sum]
def test_sum : FnDef :=
  ⟨[ι"n"],[],[],
    If (BinOp (Var ι"n") EqOp (Val (ValNum 0))) (Val (ValNum 0))
      (LetE ι"rec" (Call (Val (ValFn ι"sum")) [BinOp (Var ι"n") AddOp (Val (ValNum (-1)))])
        (BinOp (Var ι"n") AddOp (Var ι"rec"))),rfl⟩

end cr2a_test

end DimSum.Examples
