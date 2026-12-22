module

import DimSum.ProofTechniques
import DimSum.LRefines
import DimSum.SRefines
import DimSum.DemModule
import DimSum.Spec
import DimSum.ITree.Events
import DimSum.ITree.SmallITree
import DimSum.Ordinal
import DimSum.Iris.Sim

namespace NotationTests

open DimSum
section
variable {E : Type} (m : ModTrans.{1,0} E) (x : m.m_state) (P : m.m_state → Prop)
    (xs : Trace E) (n : Ordinal.{1}) (k : Option E)
example : x ~{m,xs}~>ₜ P = thas_trace m x xs P := rfl
example : x ~{m,xs,n}~>ₜ P = tnhas_trace m x xs n P := rfl
example : x -{m,k}->ₛ P = steps_spec m x k P := rfl
example (Q : Bool → Option E → (m.m_state → Prop) → Prop) :
    x -{m}-> Q = steps_impl m x Q := rfl
example (ys : List E) : x ~{m,ys}~>ₗ P = lhas_trace m x ys P := rfl
example : x ~{m,xs}~>ₜₛ P = thas_trace_simple m x xs P := rfl
example (K : List (Event E) → Prop) : x ~{m,K}~>ₛ P = shas_trace m x K P := rfl
example (d : DemModTrans.{1,0} E) (y : d.dem_state) (ys : List (DemEvent E))
    (R : d.dem_state → Prop) : y ~{d,ys}~>ₘ R = dem_has_trace d y ys R := rfl
example (f : E → E) (e : E) : ¿f e = some (Incoming,f e) := rfl
example (f : E → E) (e : E) : ¡f e = some (Outgoing,f e) := rfl
end

open DimSum.ITree

abbrev E := moduleE Nat Nat

example (b : Bool) (n : Nat) : (Tau? b Ret n : itree E Nat) = Tau_maybe b (Ret n) := rfl
example (b c : Bool) (t : itree E Nat) : Tau? b Tau? c t = Tau_maybe b (Tau_maybe c t) := rfl
example (b : Bool) (n : Ordinal) : oS? b oS n = oS_maybe b (oS n) := rfl
example (b c : Bool) (n : Ordinal) : oS? b oS? c n = oS_maybe b (oS_maybe c n) := rfl
example (ts : List (itree E Nat)) : ts.map (↓ᵢ) = ts.map SmallITree.from_itree := rfl
example (ts : List (SmallITree.itree E Nat)) : ts.map (↑ᵢ) = ts.map SmallITree.to_itree := rfl

section
open scoped SpecNotations
variable (t : spec Nat Bool Nat) (f g : Nat → spec Nat Bool Nat)
example : (t >>= f) = Spec.bind t f := rfl
example : f ≫= g ≫= t = Spec.bind (Spec.bind t g) f := rfl
example : (t ;; t ;; t) = Spec.bind t (fun _ => Spec.bind t (fun _ => t)) := rfl
example : f ≫= t = Spec.bind t f := by
  fail_if_success have _ : spec Nat Bool Nat := t ≫= f
  rfl
example : (∀ₛ (x : Bool) y, ∃ₛ z, (TRet ((x,y),z) : spec Nat Bool ((Bool × Nat) × Nat))) =
    Spec.bind (TAll Bool) (fun x => Spec.bind (TAll Nat) (fun y =>
      Spec.bind (TExist Nat) (fun z => TRet ((x,y),z)))) := rfl
example : (∀ₛ x : Nat, ∃ₛ (y : Nat) (z : Nat), (TRet (x+y+z) : spec Nat Bool Nat)) =
    Spec.bind (TAll Nat) (fun x => Spec.bind (TExist Nat) (fun y =>
      Spec.bind (TExist Nat) (fun z => TRet (x+y+z)))) := rfl
example : (∀ₛ (x y : Nat), ∃ₛ z : Nat, (TRet (x+y+z) : spec Nat Bool Nat)) =
    Spec.bind (TAll Nat) (fun x => Spec.bind (TAll Nat) (fun y =>
      Spec.bind (TExist Nat) (fun z => TRet (x+y+z)))) := rfl
end

section
open scoped ITreeStdppNotations
variable (t : itree E Nat) (f g : Nat → itree E Nat)
example : (t >>= f) = ITree.bind t f := rfl
example : f ≫= g ≫= t = ITree.bind (ITree.bind t g) f := rfl
example : (t ;; t ;; t) = ITree.bind t (fun _ => ITree.bind t (fun _ => t)) := rfl
example : f ≫= t = ITree.bind t f := by
  fail_if_success have _ : itree E Nat := t ≫= f
  rfl
end

example (o : Option Nat) : (o ?ᵢ : itree E Nat) = assume_option o := rfl
example (o : Option Nat) : (o !ᵢ : itree E Nat) = assert_option o := rfl

section
open scoped SpecNotations ITreeStdppNotations
example (s : spec Nat Bool Nat) (f : Nat → spec Nat Bool Nat) : f ≫= s = Spec.bind s f := rfl
example (t : itree E Nat) (g : Nat → itree E Nat) : g ≫= t = ITree.bind t g := rfl
example (s : spec Nat Bool Nat) : (s ;; s) = Spec.bind s (fun _ => s) := rfl
example (t : itree E Nat) : (t ;; t) = ITree.bind t (fun _ => t) := rfl
end

noncomputable section
open DimSum.IrisAdapter Iris Iris.BI
local stepindex Nat
universe s
variable {GF : BundledGFunctors.{s+1,s+1,s+1}}
section
variable [MStateG GF] {S : Type s} (a : MName S) (x : S)

example : a ⤳ x = mstate_var (GF := GF) a x := rfl
example : a ⤳@{S} - = mstate_var_full (GF := GF) a := rfl
end

section
variable [DimsumGS GF] (P Q R : IProp GF) (ts : TgtSrc)
local bi (IProp GF)
example : ▷ₒ P = ord_later P := rfl
example : ▷ₒ? ts P = ts_ord_later ts P := rfl
example : ▷ₒ? ts ▷ₒ P = ts_ord_later ts (ord_later P) := rfl
example (F : Nat → Nat → IProp GF) :
    (∀/∃{.Tgt} (x y : Nat), F x y) =
    ts_all_ex Tgt (fun x => ts_all_ex Tgt (fun y => F x y)) := rfl
example : iprop(P ∗/-∗{ts} Q ∗/-∗{ts} R) = ts_star_wand ts P (ts_star_wand ts Q R) := rfl
example : iprop(P ∗ Q ∗/-∗{ts} R) = iprop(P ∗ (ts_star_wand ts Q R)) := rfl
example : iprop(P ∗/-∗{ts} Q ∗ R) = ts_star_wand ts P iprop(Q ∗ R) := rfl
example : iprop(P ∧ Q ∨/∧{ts} R) = iprop(P ∧ ts_or_and ts Q R) := rfl
-- Lean keeps the side supplied outside the binder list.
example (F : Nat → Nat → IProp GF) :
    (∀/∃{ts} (ts : Nat) y, F ts y) =
    ts_all_ex ts (fun x => ts_all_ex ts (fun y => F x y)) := rfl
example (F : Nat → Nat → IProp GF) :
    (∀/∃{ts} (x y : Nat), F x y) =
    ts_all_ex ts (fun x => ts_all_ex ts (fun y => F x y)) := rfl
example (F : TgtSrc → Nat → IProp GF) :
    (∀/∃{ts} (ts : TgtSrc) y, F ts y) =
    ts_all_ex ts (fun x => ts_all_ex ts (fun y => F x y)) := by
  fail_if_success
    have : (∀/∃{ts} (ts : TgtSrc) y, F ts y) =
      ts_all_ex ts (fun x => ts_all_ex x (fun y => F x y)) := rfl
  rfl
example (F : TgtSrc → Nat → IProp GF) :
    (∃/∀{ts} (ts : TgtSrc) y, F ts y) =
    ts_ex_all ts (fun x => ts_ex_all ts (fun y => F x y)) := rfl
example : iprop(P ∧/∨{ts} Q ∨ R) = iprop(ts_and_or ts P Q ∨ R) := rfl
end

end
end NotationTests
