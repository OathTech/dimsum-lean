module

public import DimSum.ITree.Rec
public import DimSum.ITree.Asm
public import DimSum.Examples.Compiler.Compiler

@[expose] public section

namespace DimSumTest.ITree.Rec

open DimSum DimSum.ITree DimSum.Examples Iris.Std Iris.Std.PartialMap

example [RecLabelParams] (e : RecExpr) (h : is_static_expr false e) :
    DimSum.ITree.rec_itree_expr_inv e := by
  fail_if_success exact is_static_expr_rec_itree_expr_inv e h
  exact DimSum.ITree.is_static_expr_rec_itree_expr_inv e h

-- Transfer specifications without fixing the label discipline.
theorem rec_spec [RecLabelParams] (fns : GMap Ident FnDef) (S : Module.{1} rec_event) :
    trefines (itree_mod rec_itree (rec_init fns)) S ↔ trefines (rec_mod fns) S :=
  ⟨fun h => (rec_refines_rec_itree fns).trans h,fun h => (rec_itree_refines_rec fns).trans h⟩

attribute [local instance] default_rec_label_params

-- The existing compiler proof and the wrapper give the same refinement on the two interpreters.
theorem compile_interpreters (statics_base : Int) (f2i : GMap Ident Int) (f : Ident) (fn : FnDef)
    (dins : List DeepAsmInstr) (ins : GMap Int asm_instr) (a : Int)
    (minit : GMap Int (Option Int)) (hinit : GMap Prov (GMap Int RecVal))
    (hc : compile f2i statics_base fn = CSuccess dins)
    (he : ins = deep_to_asm_instrs a dins)
    (ha : f2i !! f = some a)
    (hf : map_Forall (fun f' i' => ins !! i' = none ↔ f' ≠ f) f2i)
    (hs : ∀ z ∈ fn.fd_static_vars.map Prod.snd, 0 ≤ z)
    (hm : minit = cr2a_codegen.init_mem_statics statics_base fn.fd_static_vars)
    (hh : hinit = fd_init_heap f fn.fd_static_vars) :
    trefines (itree_mod asm_itree (asm_init ins))
      (rec_to_asm (FiniteMap.dom_set ins) f2i minit hinit
        (itree_mod rec_itree (rec_init (<[f := fn]>∅)))) := by
  refine (asm_itree_refines_asm ins).trans ?_
  exact (compile_correct statics_base f2i f fn dins ins a minit hinit hc he ha hf hs hm hh).trans
    (rec_to_asm_trefines _ _ _ _ _ _ (rec_refines_rec_itree _))

#print axioms rec_itree_refines_rec_call
#print axioms rec_itree_refines_rec
#print axioms rec_refines_rec_itree_call
#print axioms rec_refines_rec_itree
#print axioms rec_spec
#print axioms compile_interpreters

end DimSumTest.ITree.Rec
