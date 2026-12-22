module

public import DimSum.Examples.Compiler.Monad

@[expose] public section

namespace DimSumTest.Compiler.Monad
open DimSum DimSum.Examples

open compiler_test

-- Both error sorts keep small results in Type and use the same operations.
example (E : Prop) : Type := CompilerSuccess E Nat
example (E : Type) : Type := CompilerSuccess E Nat
example (E : Prop) : Type := compiler_monad Nat (list_compiler_monoid Nat) E Nat
example (E : Type) : Type := compiler_monad Nat (list_compiler_monoid Nat) E Nat

example (E : Prop) : ((CSuccess 1 >>= fun x => CSuccess (x+1)) : CompilerSuccess E Nat) =
    CSuccess 2 := rfl

example (E : Type _) (e : E) : (Nat.succ <$> (CError e : CompilerSuccess E Nat)) = CError e := rfl

example (E : Sort _) (e : E) :
    Stdpp.FMap.fmap Nat.succ (CError e : CompilerSuccess E Nat) = CError e := rfl

example (E : Prop) : crun 0 (show compiler_monad Nat (list_compiler_monoid Nat) E Nat from do
    cappend [1]
    let x ← cget
    pure (x+1)) = CResult 0 [1] (CSuccess 1) := rfl

-- The three upstream computations end in Abort.
example : crun 0 test_fn = CResult 1 [1, 2] (CSuccess 8) := by rfl
example : crun 0 test_error = CResult 0 [] (CError (Ident.ofString "a")) := by rfl
example : crun 0 test_fn2 = CResult 0 (fun x => 0 :: 1 :: x) (CSuccess 1) := by rfl

-- The outer run retains state and unscoped output even on error.
example : crun 0 (show M_test Int from do
    cappend [1]
    let _ ← cscope (do let _ ← cput 5; cappend [2]; cerror (R := Unit) (Ident.ofString "a"))
    pure 4) = CResult 5 [1] (CError (Ident.ofString "a")) := by rfl

-- The impossible branch closes only this goal.
example (h : crun 0 (cerror (Ident.ofString "a") : M_test Int) = CResult 0 [] (CSuccess 1)) :
    False ∧ crun 0 (cerror (Ident.ofString "a") : M_test Int) = CResult 0 [] (CSuccess 1) := by
  constructor
  simplify_crun_eq
  exact h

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
