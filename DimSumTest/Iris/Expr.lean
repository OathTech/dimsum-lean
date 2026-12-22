module

public import DimSum.Iris.Expr

@[expose] public section

/-! Additional Lean clients of the expression rules. -/

noncomputable section
namespace DimSumTest.Expr

open DimSum DimSum.IrisAdapter Iris Iris.BI
open scoped DimSum.Hotpot
local stepindex Nat

section generic
universe s e u v
variable {EV : Type e} {GF : BundledGFunctors.{s+1,s+1,s+1}} {Λ : ModLang.{s,e,u,v} EV GF}
  [DimsumGS GF] {ts : TgtSrc}
local bi (IProp GF)

example (a : Λ.mexpr) (π : DSHandler (GF := GF) true Src Λ.mtrans) :
    SRC a @ π {{ - }} = WP a @ π {{ _x, False }} := rfl

example (a : Λ.mexpr) (π : DSHandler (GF := GF) true Tgt Λ.mtrans) (P : Λ.mexpr → IProp GF) :
    TGT a @ π {{ b, P b }} = WP a @ π {{ P }} := rfl

theorem resume (a : Λ.mexpr) (π : DSHandler (GF := GF) true ts Λ.mtrans) (P : Λ.mexpr → IProp GF) :
    ⊢ (|~[- @ π]~> P a) -∗ WP a @ π {{ P }} := by
  iintro h
  imod h with h
  iapply sim_gen_expr_stop $$ h

end generic

section contexts
variable {GF : BundledGFunctors.{1,1,1}} [DimsumGS GF]
local bi (IProp GF)

abbrev prefixes (GF : BundledGFunctors.{1,1,1}) : ModLang.{0,0,0,0} Unit GF where
  mexpr := List Bool
  mectx := List Bool
  mfill K a := K ++ a
  mcomp_ectx K L := K ++ L
  mtrans := ⟨fun (_ : List Bool) _ _ => False⟩
  mexpr_rel σ a K := σ = K ++ a
  mstate_interp _ := iprop(emp)
  mfill_comp := by
    intro σ K L a
    simp only [List.append_assoc]

theorem nested (π : DSHandler (GF := GF) true Tgt (prefixes GF).mtrans) (K L a : List Bool) :
    ⊢ π.ds_handler_name ⤳ - -∗ (K ++ (L ++ a)) ≈≈> π := by
  iintro hv
  iapply sim_gen_expr_elim (Λ := prefixes GF) K (L ++ a) π _ rfl $$ hv []
  · iapply (show ⊢@{IProp GF} emp from .rfl)
  iapply sim_gen_expr_bind (Λ := prefixes GF) L a
  iapply sim_gen_expr_stop
  iapply sim_gen_expr_stop
  unfold sim_post
  iintro %σ %_ - -
  iapply sim_tgt_step_end
  iintro %κ %p %h
  exact False.elim h

end contexts

#print axioms DimSum.sim_gen_expr_pre_mono
#print axioms DimSum.sim_gen_expr_ind
#print axioms DimSum.sim_gen_expr_wand_strong
#print axioms DimSum.sim_gen_expr_bind
#print axioms DimSum.sim_gen_expr_bind0
#print axioms DimSum.sim_gen_expr_elim
#print axioms DimSum.sim_gen_expr_steps
#print axioms DimSum.sim_gen_expr_None
#print axioms resume
#print axioms nested

end DimSumTest.Expr
