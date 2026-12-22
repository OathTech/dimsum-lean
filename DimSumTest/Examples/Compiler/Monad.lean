module

public import DimSum.Examples.Compiler.Monad

@[expose] public section

namespace DimSumTest.Compiler.Monad
open DimSum DimSum.Examples

open compiler_test

-- The three upstream computations end in Abort.
example : crun 0 test_fn = CResult 1 [1, 2] (CSuccess 8) := by rfl
example : crun 0 test_error = CResult 0 [] (CError (Ident.ofString "a")) := by rfl
example : crun 0 test_fn2 = CResult 0 (fun x => 0 :: 1 :: x) (CSuccess 1) := by rfl

-- The outer run retains state and unscoped output even on error.
example : crun 0 (show M_test Int from do
    cappend [1]
    let _ ← cscope (do let _ ← cput 5; cappend [2]; cerror (R := Unit) (Ident.ofString "a"))
    pure 4) = CResult 5 [1] (CError (Ident.ofString "a")) := by rfl

theorem step (f : M_test Int) (s s' : Int) (p : List Int) (r : Int)
    (h : crun s ((do
      let _ ← cput (s+1)
      let y ← f
      cappend [y]
      pure (y+1)) : M_test Int) = CResult s' p (CSuccess r)) :
    ∃ y, ∃ xs : List Int, crun (s+1) f = CResult s' xs (CSuccess y) ∧
      p = xs ++ [y] ∧ r = y+1 := by
  simplify_crun_eq
  exact ⟨_, _, by assumption, rfl, rfl⟩

#print axioms DimSum.Examples.compiler_success_bind_success
#print axioms DimSum.Examples.run_cbind_cbind
#print axioms DimSum.Examples.cmap_S
#print axioms DimSum.Examples.cbind_success
#print axioms DimSum.Examples.cscope_success
#print axioms step

end DimSumTest.Compiler.Monad
