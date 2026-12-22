module

public import DimSum.ITree.Adapter.Eqit

@[expose] public section

namespace DimSumTest.ITree

open DimSum.ITree

universe u v r
variable {E : Type u → Type v} {R : Type r}

theorem spin_not_ret (x : R) : ¬ eutt (E := E) Eq spin (Ret x) := by
  intro h
  have hh := eqit.unfold.mp h
  rw [unfold_spin,observe_tau,observe_ret] at hh
  generalize hp : TauF (spin (E := E) (R := R)) = p at hh
  generalize hq : RetF x = q at hh
  induction hh with
  | EqTauL _ _ ih =>
    cases hp
    apply ih _ hq
    conv => rhs; rw [unfold_spin,observe_tau]
  | EqRet | EqVis | EqTau | EqTauR => contradiction

theorem skip_left (x : R) : euttge (E := E) Eq (Tau (Tau (Ret x))) (Ret x) :=
  eqit.trans (tau_euttge _) (tau_euttge _)

theorem no_skip_right (x : R) : ¬ euttge (E := E) Eq (Ret x) (Tau (Ret x)) := by
  intro h
  have hh := eqit.unfold.mp h
  rw [observe_ret,observe_tau] at hh
  cases hh with | EqTauR hb => contradiction

theorem resumption {X : Type u} (e : E X) (k : X → itree E R) :
    (bind (Tau (trigger e)) (fun x => Tau (k x))) ≈ᵢ Vis e k := by
  rw [← bind_trigger]
  exact eqit_bind (tau_eutt _) (fun _ => tau_eutt _)

#print axioms eqit.coinduct
#print axioms eqit.unfold
#print axioms eq_itree_eq
#print axioms eqit_trans
#print axioms eqit_bind'
#print axioms coind_bind
#print axioms spin_not_ret
#print axioms no_skip_right
#print axioms resumption

end DimSumTest.ITree
