/-
DimSum, dimsum/prepost.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
public import DimSum.Satisfiable
public import DimSum.SeqProduct
public import DimSum.Link
import DimSum.IOMod
import DimSum.Iris.WeakEmbed
public import DimSum.Iris.Sat
import DimSum.Axioms

/-! Precondition and postcondition wrappers, linking, composition and implementation. -/

@[expose] public section

namespace DimSum

open Iris Iris.BI Iris.ORA
local stepindex Nat
universe q r u b e₁ e₂ s

/-! ## Preposts and their logical interpretations (10–107) -/

@[rocq_alias dimsum.core.prepost.prepost]
inductive Prepost (R : Type r) (M : Type u) [UCMRA M] where
  | pp_end (r : R)
  | pp_prop (P : Prop) (pp : Prepost R M)
  | pp_quant {T : Type q} (pp : T → Prepost R M)
  | pp_star (P : UPred M) (pp : Prepost R M)

attribute [rocq_alias dimsum.core.prepost.pp_end] Prepost.pp_end
attribute [rocq_alias dimsum.core.prepost.pp_prop] Prepost.pp_prop
attribute [rocq_alias dimsum.core.prepost.pp_quant] Prepost.pp_quant
attribute [rocq_alias dimsum.core.prepost.pp_star] Prepost.pp_star
export Prepost (pp_end pp_prop pp_quant pp_star)

section prepost
variable {R : Type r} {M : Type u} [UCMRA M]

@[rocq_alias dimsum.core.prepost.pp_to_ex]
def pp_to_ex (pp : Prepost R M) (Q : R → UPred M → Prop) : Prop :=
  match pp with
  | pp_end x => Q x iprop(True)
  | pp_prop P pp' => P ∧ pp_to_ex pp' Q
  | pp_quant pp' => ∃ y, pp_to_ex (pp' y) Q
  | pp_star P pp' => pp_to_ex pp' fun x y => Q x iprop(P ∗ y)

@[rocq_alias dimsum.core.prepost.pp_to_all]
def pp_to_all (pp : Prepost R M) (Q : R → UPred M → Prop) : Prop :=
  match pp with
  | pp_end x => Q x iprop(True)
  | pp_prop P pp' => P → pp_to_all pp' Q
  | pp_quant pp' => ∀ y, pp_to_all (pp' y) Q
  | pp_star P pp' => pp_to_all pp' fun x y => Q x iprop(P ∗ y)

@[rocq_alias dimsum.core.prepost.pp_to_ex_exists]
theorem pp_to_ex_exists (pp : Prepost R M) (Q : R → UPred M → Prop) :
    pp_to_ex pp Q ↔ ∃ x y, Q x y ∧ pp_to_ex pp (fun x' y' => x' = x ∧ y' = y) := by
  induction pp generalizing Q with
  | pp_end x =>
    simp only [pp_to_ex]
    exact ⟨fun h => ⟨_,_,h,rfl,rfl⟩, fun ⟨_,_,h,rfl,rfl⟩ => h⟩
  | pp_prop _ pp ih =>
    simp only [pp_to_ex]
    rw [ih Q]
    exact ⟨fun ⟨hp,x,y,hq,he⟩ => ⟨x,y,hq,hp,he⟩, fun ⟨x,y,hq,hp,he⟩ => ⟨hp,x,y,hq,he⟩⟩
  | pp_quant pp ih =>
    simp only [pp_to_ex]
    constructor
    · rintro ⟨t,h⟩
      obtain ⟨x,y,hq,he⟩ := (ih t Q).mp h
      exact ⟨x,y,hq,t,he⟩
    · rintro ⟨x,y,hq,t,he⟩
      exact ⟨t,(ih t Q).mpr ⟨x,y,hq,he⟩⟩
  | pp_star P pp ih =>
    simp only [pp_to_ex]
    rw [ih]
    constructor
    · rintro ⟨x,y,hq,he⟩
      exact ⟨x,iprop(P ∗ y),hq,(ih _).mpr ⟨x,y,⟨rfl,rfl⟩,he⟩⟩
    · rintro ⟨x,y,hq,he⟩
      obtain ⟨x',y',⟨rfl,rfl⟩,hev⟩ := (ih _).mp he
      exact ⟨x',y',hq,hev⟩

@[rocq_alias dimsum.core.prepost.pp_to_all_forall]
theorem pp_to_all_forall (pp : Prepost R M) (Q : R → UPred M → Prop) :
    pp_to_all pp Q ↔ ∀ x y, pp_to_ex pp (fun x' y' => x' = x ∧ y' = y) → Q x y := by
  induction pp generalizing Q with
  | pp_end x =>
    simp only [pp_to_all,pp_to_ex]
    exact ⟨fun h _ _ ⟨rfl,rfl⟩ => h, fun h => h _ _ ⟨rfl,rfl⟩⟩
  | pp_prop _ pp ih =>
    simp only [pp_to_all,pp_to_ex,ih]
    exact ⟨fun h x y ⟨hp,he⟩ => h hp x y he, fun h hp x y he => h x y ⟨hp,he⟩⟩
  | pp_quant pp ih =>
    simp only [pp_to_all,pp_to_ex,ih]
    exact ⟨fun h x y ⟨t,he⟩ => h t x y he, fun h t x y he => h x y ⟨t,he⟩⟩
  | pp_star P pp ih =>
    simp only [pp_to_all,pp_to_ex,ih]
    constructor
    · intro h x y he
      obtain ⟨x',y',⟨rfl,rfl⟩,hev⟩ := (pp_to_ex_exists _ _).mp he
      exact h x' y' hev
    · intro h x y he
      exact h x iprop(P ∗ y) ((pp_to_ex_exists _ _).mpr ⟨x,y,⟨rfl,rfl⟩,he⟩)

@[rocq_alias dimsum.core.prepost.pp_to_all_forall_2]
theorem pp_to_all_forall_2 (pp : Prepost R M) (Q : R → UPred M → Prop) :
    pp_to_all pp Q → ∀ x y, pp_to_ex pp (fun x' y' => x' = x ∧ y' = y) → Q x y :=
  (pp_to_all_forall pp Q).mp

@[rocq_alias dimsum.core.prepost.pp_to_all_mono]
theorem pp_to_all_mono (pp : Prepost R M) (Q₁ Q₂ : R → UPred M → Prop) :
    pp_to_all pp Q₁ → (∀ x y, Q₁ x y → Q₂ x y) → pp_to_all pp Q₂ := by
  rw [pp_to_all_forall,pp_to_all_forall]
  exact fun h hm x y he => hm x y (h x y he)

@[rocq_alias dimsum.core.prepost.pp_to_ex_mono]
theorem pp_to_ex_mono (pp : Prepost R M) (Q₁ Q₂ : R → UPred M → Prop) :
    pp_to_ex pp Q₁ → (∀ x y, Q₁ x y → Q₂ x y) → pp_to_ex pp Q₂ := by
  rw [pp_to_ex_exists,pp_to_ex_exists pp Q₂]
  exact fun ⟨x,y,h,he⟩ hm => ⟨x,y,hm x y h,he⟩

@[rocq_alias dimsum.core.prepost.pp_to_all_ex]
theorem pp_to_all_ex (pp : Prepost R M) (Q₁ Q₂ : R → UPred M → Prop) :
    pp_to_all pp Q₁ → pp_to_ex pp Q₂ → ∃ y x, Q₁ x y ∧ Q₂ x y := by
  rw [pp_to_all_forall,pp_to_ex_exists pp Q₂]
  exact fun h ⟨x,y,hq,he⟩ => ⟨y,x,h x y he,hq⟩

variable {PROP : Type _} [BI PROP]
local bi PROP

@[rocq_alias dimsum.core.prepost.pp_to_ex_bi]
def pp_to_ex_bi (W : BiWeakEmbed (UPred M) PROP) (pp : Prepost R M) (Q : R → PROP) : PROP :=
  match pp with
  | pp_end x => Q x
  | pp_prop P pp' => iprop(⌜P⌝ ∗ pp_to_ex_bi W pp' Q)
  | pp_quant pp' => iprop(∃ y, pp_to_ex_bi W (pp' y) Q)
  | pp_star P pp' => iprop(⌈P @ᵂ W⌉ ∗ pp_to_ex_bi W pp' Q)

@[rocq_alias dimsum.core.prepost.pp_to_ex_bi_to_ex]
theorem pp_to_ex_bi_to_ex (W : BiWeakEmbed (UPred M) PROP)
    (pp : Prepost R M) (Q : R → PROP) [BIAffine PROP] :
    ⊢ pp_to_ex_bi W pp Q -∗
      ∃ x y, ⌜pp_to_ex pp (fun x' y' => x = x' ∧ y = y')⌝ ∗ ⌈y @ᵂ W⌉ ∗ Q x := by
  iintro hp
  iinduction pp generalizing hp with
  | pp_end x =>
    simp only [pp_to_ex_bi, pp_to_ex]
    iexists x,(iprop(True) : UPred M)
    isplitr
    · ipureintro
      exact ⟨rfl,rfl⟩
    isplitr
    · itrivial
    · iexact hp
  | pp_prop _ pp ih =>
    simp only [pp_to_ex_bi,pp_to_ex]
    icases hp with ⟨%hp,h⟩
    ihave ⟨%x,%y,%he,hy,hq⟩ := ih $$ h
    iexists x,y
    isplitr
    · ipureintro
      exact ⟨hp,he⟩
    iframe
  | pp_quant _ pp ih =>
    simp only [pp_to_ex_bi,pp_to_ex]
    icases hp with ⟨%t,h⟩
    ihave ⟨%x,%y,%he,hy,hq⟩ := ih $$ %t h
    iexists x,y
    isplitr
    · ipureintro
      exact ⟨t,he⟩
    iframe
  | pp_star P pp ih =>
    simp only [pp_to_ex_bi,pp_to_ex]
    icases hp with ⟨hp,h⟩
    ihave ⟨%x,%y,%he,hy,hq⟩ := ih $$ h
    iexists x,iprop(P ∗ y)
    isplitr
    · ipureintro
      apply pp_to_ex_mono pp _ _ he
      rintro _ _ ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
    iframe

end prepost

/-! ## Small representatives for resources (111–147) -/

@[rocq_alias dimsum.core.prepost.Shrink]
class Shrink (X : TypeOfe.{u}) where
  mk ::
  small_car : TypeBelowState.{b}
  type_to_small : X → small_car
  small_to_type : small_car → X
  type_to_small_bij (x : small_car) : type_to_small (small_to_type x) = x
  small_to_type_bij (x : X) : small_to_type (type_to_small x) = x

attribute [rocq_alias dimsum.core.prepost.MkShrink] Shrink.mk
attribute [rocq_alias dimsum.core.prepost.small_car] Shrink.small_car
attribute [rocq_alias dimsum.core.prepost.type_to_small] Shrink.type_to_small
attribute [rocq_alias dimsum.core.prepost.small_to_type] Shrink.small_to_type
attribute [rocq_alias dimsum.core.prepost.type_to_small_bij] Shrink.type_to_small_bij
attribute [rocq_alias dimsum.core.prepost.small_to_type_bij] Shrink.small_to_type_bij

abbrev small_car (X : TypeOfe.{u}) [Shrink.{u,b} X] := Shrink.small_car (X := X)
abbrev type_to_small (X : TypeOfe.{u}) [Shrink.{u,b} X] := Shrink.type_to_small (X := X)
abbrev small_to_type (X : TypeOfe.{u}) [Shrink.{u,b} X] := Shrink.small_to_type (X := X)
theorem type_to_small_bij (X : TypeOfe.{u}) [Shrink.{u,b} X] (x : small_car X) :
    type_to_small X (small_to_type X x) = x := Shrink.type_to_small_bij x
theorem small_to_type_bij (X : TypeOfe.{u}) [Shrink.{u,b} X] (x : X) :
    small_to_type X (type_to_small X x) = x := Shrink.small_to_type_bij x

/-- Use the same carrier when it already fits below the state.
Keep this choice local so clients can supply other witnesses. -/
abbrev Shrink.refl (X : TypeOfe.{u}) : Shrink.{u,u} X :=
  ⟨X,id,id,fun _ => rfl,fun _ => rfl⟩

@[instance, rocq_alias dimsum.core.prepost.unitUR_shrink]
opaque unitUR_shrink : Shrink.{0,0} Unit := Shrink.refl Unit

@[instance, rocq_alias dimsum.core.prepost.prod_shrink]
opaque prod_shrink (X Y : Type _) [Shrink.{_,b} X] [Shrink.{_,b} Y] :
    Shrink.{_,b} (X × Y) := {
  small_car := small_car X × small_car Y
  type_to_small x := (type_to_small X x.1, type_to_small Y x.2)
  small_to_type x := (small_to_type X x.1, small_to_type Y x.2)
  type_to_small_bij x := by
    cases x
    simp only [type_to_small_bij]
  small_to_type_bij x := by
    cases x
    simp only [small_to_type_bij]
}

/-! ## Shrinking predicates (148–197) -/

@[rocq_alias dimsum.core.prepost.uPred_small]
structure uPred_small (M : TypeOfe.{u}) [UCMRA M] [Shrink.{u,b} M] : TypeBelowState.{b} where
  uPred_small_holds : Nat → small_car M → Prop
  uPred_small_mono (n₁ n₂ : Nat) (x₁ x₂ : small_car M) :
    uPred_small_holds n₁ x₁ → small_to_type M x₁ ≼{n₂} small_to_type M x₂ →
    n₂ ≤ n₁ → uPred_small_holds n₂ x₂

attribute [rocq_alias dimsum.core.prepost.UPred_small] uPred_small.mk
attribute [rocq_alias dimsum.core.prepost.uPred_small_holds] uPred_small.uPred_small_holds
attribute [rocq_alias dimsum.core.prepost.uPred_small_mono] uPred_small.uPred_small_mono
export uPred_small (uPred_small_holds uPred_small_mono)

section small
variable {M : TypeOfe.{u}} [UCMRA M]

/-- Extend a predicate to raw resources by testing all lower indices at
which the resource is valid. This also covers a drop from invalid to valid. -/
def uPred_holds (P : UPred M) (n : Nat) (x : M) : Prop :=
  ∀ k, k ≤ n → ∀ hv, P.holds_unpacked k x hv

theorem uPred_holds_valid (P : UPred M) (n : Nat) (x : M) (hv : ✓{n} x) :
    uPred_holds P n x ↔ P.holds_unpacked n x hv :=
  ⟨fun h => h n (Nat.le_refl n) hv,
   fun h _ hle hv' => P.mono_unpacked hv hv' h (ordN_refl x) hle⟩

variable [Shrink.{u,b} M]

@[rocq_alias dimsum.core.prepost.uPred_shrink]
def uPred_shrink (P : UPred M) : uPred_small M where
  uPred_small_holds n x := uPred_holds P n (small_to_type M x)
  uPred_small_mono n₁ n₂ x₁ x₂ hp h hle k hk hv := by
    have ho := ordN_of_ordN_le hk (IncOrd.incN_ordN h)
    have hv₁ := validN_of_ordN ho hv
    exact P.mono_unpacked hv₁ hv (hp k (Nat.le_trans hk hle) hv₁) ho (Nat.le_refl k)

@[rocq_alias dimsum.core.prepost.uPred_expand]
def uPred_expand (P : uPred_small M) : UPred M where
  holds n x := P.uPred_small_holds n (type_to_small M x.val)
  mono {_ _} {x₁ x₂} hp h hle := by
    refine P.uPred_small_mono _ _ _ _ hp ?_ hle
    rw [small_to_type_bij,small_to_type_bij]
    exact OrdIncN.ordN_incN h

omit [Shrink.{u,b} M] in
@[rocq_alias dimsum.core.prepost.uPred_eq]
theorem uPred_eq (P Q : UPred M) :
    P = Q ↔ ∀ n x, uPred_holds P n x = uPred_holds Q n x := by
  constructor
  · rintro rfl n x
    rfl
  · intro h
    apply UPred.ext
    funext n
    apply AxFunctionalExtensionality
    rintro ⟨x,hv⟩
    exact propext (((uPred_holds_valid P n x hv).symm.trans (Iff.of_eq (h n x))).trans
      (uPred_holds_valid Q n x hv))

@[rocq_alias dimsum.core.prepost.uPred_expand_shrink]
theorem uPred_expand_shrink (P : UPred M) : uPred_expand (uPred_shrink P) = P := by
  apply (uPred_eq _ _).mpr
  intro n x
  apply propext
  constructor
  · intro h k hk hv
    have hh : uPred_holds P k (small_to_type M (type_to_small M x)) := h k hk hv
    rw [small_to_type_bij] at hh
    exact (uPred_holds_valid _ _ _ hv).mp hh
  · intro h k hk hv
    change uPred_holds P k (small_to_type M (type_to_small M x))
    rw [small_to_type_bij]
    exact (uPred_holds_valid _ _ _ hv).mpr (h k hk hv)

end small

@[rocq_alias dimsum.core.prepost.uPred_shrink_inj]
instance uPred_shrink_inj (M : TypeOfe.{u}) [UCMRA M] [Shrink.{u,b} M] :
    Inj Eq Eq (uPred_shrink (M := M)) where
  inj x y h := by
    rw [← uPred_expand_shrink x, ← uPred_expand_shrink y, h]

@[rocq_alias dimsum.core.prepost.uPred_small_inhabited]
instance uPred_small_inhabited {M : TypeOfe.{u}} [UCMRA M] [Shrink.{u,b} M] :
    Inhabited (uPred_small M) := ⟨uPred_shrink default⟩

/-! ## The filter and its lifting to a module (199–257) -/

universe t

@[rocq_alias dimsum.core.prepost.pp_case]
inductive PPCase {EV₁ : Type e₁} {EV₂ : Type e₂} : Type (max s e₁ e₂) where
  | PPOutside
  | PPRecv1 (e : EV₂)
  | PPRecv2 (e : EV₁)
  | PPInside
  | PPSend1 (e : EV₁)
  | PPSend2 (e : EV₂)

attribute [rocq_alias dimsum.core.prepost.PPOutside] PPCase.PPOutside
attribute [rocq_alias dimsum.core.prepost.PPRecv1] PPCase.PPRecv1
attribute [rocq_alias dimsum.core.prepost.PPRecv2] PPCase.PPRecv2
attribute [rocq_alias dimsum.core.prepost.PPInside] PPCase.PPInside
attribute [rocq_alias dimsum.core.prepost.PPSend1] PPCase.PPSend1
attribute [rocq_alias dimsum.core.prepost.PPSend2] PPCase.PPSend2
export PPCase (PPOutside PPRecv1 PPRecv2 PPInside PPSend1 PPSend2)

section wrapper
variable {EV₁ : Type e₁} {EV₂ : Type e₂} {S : Type t} {M : Type u} [UCMRA M] [Shrink.{u,b} M]

@[rocq_alias dimsum.core.prepost.pp_case_inhabited]
instance pp_case_inhabited : Inhabited (@PPCase.{e₁,e₂,s} EV₁ EV₂) := ⟨PPOutside⟩

variable (i : EV₂ → S → Prepost.{q,_,u} (EV₁ × S) M)
  (o : EV₁ → S → Prepost.{q,_,u} (EV₂ × S) M)

@[rocq_alias dimsum.core.prepost.pp_filter_step]
inductive pp_filter_step :
    (@PPCase.{e₁,e₂,s} EV₁ EV₂ × S) × uPred_small M →
    Option (SMEvent (io_event EV₁) (io_event EV₂)) →
    ((@PPCase.{e₁,e₂,s} EV₁ EV₂ × S) × uPred_small M → Prop) → Prop where
  | PPOutsideS {a x e} :
    pp_filter_step ((PPOutside,a),x) (some (SMEEmit (Incoming,e))) (· = ((PPRecv1 e,a),x))
  | PPRecv1S {a x e} :
    pp_filter_step ((PPRecv1 e,a),x) none (fun σ =>
      pp_to_ex (i e a) (fun r y => ∃ x', satisfiable iprop(uPred_expand x ∗ y ∗ x') ∧
        σ = ((PPRecv2 r.1,r.2),uPred_shrink x')))
  | PPRecv2S {a x e} :
    pp_filter_step ((PPRecv2 e,a),x) (some (SMEReturn (¿ e))) (· = ((PPInside,a),x))
  | PPInsideS {a x e} :
    pp_filter_step ((PPInside,a),x) (some (SMERecv (Outgoing,e))) (· = ((PPSend1 e,a),x))
  | PPSend1S {a x e} {r : EV₂ × S} {y x' : UPred M} :
    satisfiable iprop(x' ∗ y ∗ uPred_expand x) →
    pp_to_ex (o e a) (fun r' y' => r' = r ∧ y' = y) →
    pp_filter_step ((PPSend1 e,a),x) none (· = ((PPSend2 r.1,r.2),uPred_shrink x'))
  | PPSend2S {a x e} :
    pp_filter_step ((PPSend2 e,a),x) (some (SMEEmit (Outgoing,e))) (· = ((PPOutside,a),x))

attribute [rocq_alias dimsum.core.prepost.PPOutsideS] pp_filter_step.PPOutsideS
attribute [rocq_alias dimsum.core.prepost.PPRecv1S] pp_filter_step.PPRecv1S
attribute [rocq_alias dimsum.core.prepost.PPRecv2S] pp_filter_step.PPRecv2S
attribute [rocq_alias dimsum.core.prepost.PPInsideS] pp_filter_step.PPInsideS
attribute [rocq_alias dimsum.core.prepost.PPSend1S] pp_filter_step.PPSend1S
attribute [rocq_alias dimsum.core.prepost.PPSend2S] pp_filter_step.PPSend2S
export pp_filter_step (PPOutsideS PPRecv1S PPRecv2S PPInsideS PPSend1S PPSend2S)

@[instance_reducible, rocq_alias dimsum.core.prepost.prepost_filter_trans]
def prepost_filter_trans : ModTrans.{max s t b e₁ e₂,_} (SMEvent (io_event EV₁) (io_event EV₂)) :=
  ⟨pp_filter_step.{q,u,b,e₁,e₂,s,t} i o⟩

@[rocq_alias dimsum.core.prepost.prepost_filter_vis_no_all]
instance prepost_filter_vis_no_all : VisNoAng (prepost_filter_trans.{q,u,b,e₁,e₂,s,t} i o) where
  vis_no_all _ _ _ hs := by
    cases hs <;> exact ⟨_,fun _ => Iff.rfl⟩

@[rocq_alias dimsum.core.prepost.prepost_trans]
abbrev prepost_trans (m : ModTrans.{s,e₁} (io_event EV₁)) : ModTrans (io_event EV₂) :=
  seq_map_trans m (prepost_filter_trans.{q,u,b,e₁,e₂,s,t} i o)

@[rocq_alias dimsum.core.prepost.prepost_vis_no_all]
instance prepost_vis_no_all (m : ModTrans (io_event EV₁)) [VisNoAng m] :
    VisNoAng (prepost_trans i o m) :=
  seq_map_vis_no_all _ _

@[rocq_alias dimsum.core.prepost.prepost_mod]
abbrev prepost_mod (m : Module (io_event EV₁)) (a : S) (x : UPred M) : Module (io_event EV₂) :=
  ⟨prepost_trans i o m.m_trans, ((SMFilter,m.m_init),((PPOutside,a),uPred_shrink x))⟩

@[rocq_alias dimsum.core.prepost.prepost_mod_trefines]
theorem prepost_mod_trefines (m m' : Module.{max s t b e₁ e₂,e₁} (io_event EV₁)) (σm : S)
    (x : UPred M) [VisNoAng m.m_trans] :
    trefines m m' → trefines (prepost_mod i o m σm x) (prepost_mod i o m' σm x) :=
  seq_map_mod_trefines.{max s t b,e₁,e₂} m m'
    ⟨prepost_filter_trans.{q,u,b,e₁,e₂,max s t b e₁ e₂,t} i o,
      ((PPOutside,σm),uPred_shrink x)⟩ SMFilter

/-! ## Implementation and specification steps (259–341) -/

@[rocq_alias dimsum.core.prepost.prepost_trans_step_Outside_i]
instance (priority := 980) prepost_trans_step_Outside_i (m : ModTrans (io_event EV₁))
    (σ : m.m_state) (a : S) (x : uPred_small M) :
    TStepI (prepost_trans i o m) ((SMFilter,σ),((PPOutside,a),x)) (fun G =>
      ∀ e, G true (¿ e) (fun G' => G' ((SMFilter,σ),((PPRecv1 e,a),x)))) where
  tstepi_proof _ hg := by
    unfold prepost_trans
    apply steps_impl_tstep_i; dsimp only
    apply steps_impl_step_end
    intro k Q hs
    cases hs with
    | @PPOutsideS _ _ e =>
      intro b R hb
      exact ⟨_,rfl,fun hr => ⟨true,_,hg e,hb,fun _ h => ⟨_,hr,h⟩⟩⟩

@[rocq_alias dimsum.core.prepost.prepost_trans_step_Recv1_i]
instance (priority := 980) prepost_trans_step_Recv1_i (m : ModTrans (io_event EV₁))
    (σ : m.m_state) (a : S) (e : EV₂) (x : UPred M) :
    TStepI (prepost_trans i o m) ((SMFilter,σ),((PPRecv1 e,a),uPred_shrink x)) (fun G =>
      pp_to_ex (i e a) (fun r y => ∃ x', satisfiable iprop(x ∗ y ∗ x') ∧
        G true none (fun G' => G' ((SMProgRecv (Incoming,r.1),σ),((PPInside,r.2),uPred_shrink x'))))) where
  tstepi_proof _ hg := by
    obtain ⟨r,y,⟨x',hsat,hg'⟩,he⟩ := (pp_to_ex_exists _ _).mp hg
    unfold prepost_trans
    apply steps_impl_tstep_i; dsimp only
    apply steps_impl_step_next
    intro k Q hs
    cases hs
    refine ⟨((PPRecv2 r.1,r.2),uPred_shrink x'),?_,rfl,?_⟩
    · apply (pp_to_ex_exists _ _).mpr
      rw [uPred_expand_shrink]
      exact ⟨r,y,⟨x',hsat,rfl⟩,he⟩
    apply steps_impl_step_end
    intro k Q hs
    cases hs
    intro b R hb
    exact ⟨_,rfl,fun hr => ⟨true,_,hg',hb,fun _ h => ⟨_,hr,h⟩⟩⟩

@[rocq_alias dimsum.core.prepost.prepost_trans_step_Inside_i]
instance (priority := 980) prepost_trans_step_Inside_i (m : ModTrans (io_event EV₁))
    (σ : m.m_state) (a : S) (e : io_event EV₁) (x : UPred M) :
    TStepI (prepost_trans i o m) ((SMFilterRecv e,σ),((PPInside,a),uPred_shrink x)) (fun G =>
      e.1 = Outgoing → pp_to_all (o e.2 a) (fun r y => ∀ x', satisfiable iprop(x' ∗ y ∗ x) →
        G true (¡ r.1) (fun G' => G' ((SMFilter,σ),((PPOutside,r.2),uPred_shrink x'))))) where
  tstepi_proof _ hg := by
    unfold prepost_trans
    apply steps_impl_step_trans
    apply steps_impl_tstep_i; dsimp only
    apply steps_impl_step_end
    intro k Q hs
    cases hs
    intro he b R hb
    cases he
    refine ⟨_,rfl,fun hr => ⟨_,rfl,hr,?_⟩⟩
    apply steps_impl_tstep_i; dsimp only
    apply steps_impl_step_next
    intro k Q hs
    cases hs with
    | @PPSend1S _ _ _ r y x' hsat hpp =>
      refine ⟨_,rfl,rfl,?_⟩
      apply steps_impl_step_end
      intro k Q hs
      cases hs
      intro b' R' hb'
      obtain ⟨_,_,hq,hr,hy⟩ := pp_to_all_ex _ _ _ (hg rfl) hpp
      subst_vars
      rw [uPred_expand_shrink] at hsat
      refine ⟨_,rfl,fun h => ⟨true,_,hq _ hsat,?_,fun _ h' => ⟨_,h,h'⟩⟩⟩
      intro _
      simp only [hb rfl, Bool.true_or]

@[rocq_alias dimsum.core.prepost.prepost_trans_step_Outside_s]
instance (priority := 980) prepost_trans_step_Outside_s
    (m : ModTrans (io_event EV₁))
    (σ : m.m_state) (a : S) (x : uPred_small M) :
    TStepS (prepost_trans i o m) ((SMFilter,σ),((PPOutside,a),x)) (fun G =>
      ∃ e, G (¿ e) (fun G' => G' ((SMFilter,σ),((PPRecv1 e,a),x)))) where
  tsteps_proof _ hg := by
    obtain ⟨e,hg'⟩ := hg
    refine ⟨_,_,hg',?_⟩
    intro R hr
    unfold prepost_trans
    apply steps_spec_tstep_s; dsimp only
    refine ⟨some (SMEEmit (Incoming,e)),rfl,?_⟩
    refine steps_spec_step_end _ _ _ _ _ PPOutsideS ?_
    rintro _ rfl
    exact hr

@[rocq_alias dimsum.core.prepost.prepost_trans_step_Recv1_s]
instance (priority := 980) prepost_trans_step_Recv1_s
    (m : ModTrans (io_event EV₁))
    (σ : m.m_state) (a : S) (e : EV₂) (x : UPred M) :
    TStepS (prepost_trans i o m) ((SMFilter,σ),((PPRecv1 e,a),uPred_shrink x)) (fun G =>
      G none (fun G' => pp_to_all (i e a) (fun r y => ∀ x', satisfiable iprop(x ∗ y ∗ x') →
        G' ((SMProgRecv (Incoming,r.1),σ),((PPInside,r.2),uPred_shrink x'))))) where
  tsteps_proof _ hg := by
    refine ⟨_,_,hg,?_⟩
    intro R hr
    unfold prepost_trans
    apply steps_spec_step_trans
    apply steps_spec_tstep_s; dsimp only
    refine ⟨none,rfl,?_⟩
    refine steps_spec_step_end _ _ _ _ _ PPRecv1S ?_
    intro z hz
    obtain ⟨y,r,hq,x',hsat,rfl⟩ := pp_to_all_ex _ _ _ hr hz
    apply steps_spec_tstep_s; dsimp only
    refine ⟨some (SMEReturn (¿ r.1)),rfl,?_⟩
    rw [uPred_expand_shrink] at hsat
    refine steps_spec_step_end _ _ _ _ _ PPRecv2S ?_
    rintro _ rfl
    exact hq x' hsat

@[rocq_alias dimsum.core.prepost.prepost_trans_step_Inside_s]
instance (priority := 980) prepost_trans_step_Inside_s
    (m : ModTrans (io_event EV₁))
    (σ : m.m_state) (a : S) (e : io_event EV₁) (x : UPred M) :
    TStepS (prepost_trans i o m) ((SMFilterRecv e,σ),((PPInside,a),uPred_shrink x)) (fun G =>
      pp_to_ex (o e.2 a) (fun r y => ∃ x', satisfiable iprop(x' ∗ y ∗ x) ∧ e.1 = Outgoing ∧
        G (¡ r.1) (fun G' => G' ((SMFilter,σ),((PPOutside,r.2),uPred_shrink x'))))) where
  tsteps_proof _ hg := by
    obtain ⟨r,y,⟨x',hsat,hd,hg'⟩,hpp⟩ := (pp_to_ex_exists _ _).mp hg
    refine ⟨_,_,hg',?_⟩
    intro R hr
    unfold prepost_trans
    apply steps_spec_step_trans
    apply steps_spec_tstep_s; dsimp only
    obtain ⟨d,e⟩ := e
    change d = Outgoing at hd
    subst d
    refine ⟨some (SMERecv (Outgoing,e)),rfl,rfl,?_⟩
    refine steps_spec_step_end _ _ _ _ _ PPInsideS ?_
    rintro _ rfl
    apply steps_spec_tstep_s; dsimp only
    refine ⟨some (SMEEmit (Outgoing,r.1)),rfl,?_⟩
    refine steps_spec_step _ _ _ _ _ (PPSend1S (x' := x') ?_ hpp) ?_
    · rw [uPred_expand_shrink]
      exact hsat
    rintro _ rfl
    refine steps_spec_step_end _ _ _ _ _ PPSend2S ?_
    rintro _ rfl
    exact hr

end wrapper

/-! ## Identity wrapper (343–389) -/

@[rocq_alias dimsum.core.prepost.prepost_id]
def prepost_id {EV : Type e₁} : EV → Unit → Prepost.{q,e₁,0} (EV × Unit) Unit :=
  fun e _ => pp_end (e,())

@[rocq_alias dimsum.core.prepost.prepost_id_l]
theorem prepost_id_l (M : Type u) [UCMRA M] [Shrink.{u,b} M] (S : Type t)
    (EV₁ : Type e₁) (EV₂ : Type e₂) (m : Module.{max s t b e₁ e₂,e₁} (io_event EV₁))
    (i : EV₂ → S → Prepost.{q,_,u} (EV₁ × S) M)
    (o : EV₁ → S → Prepost.{q,_,u} (EV₂ × S) M) (a : S) (x : UPred M) :
    trefines (prepost_mod i o (prepost_mod prepost_id.{q,e₁} prepost_id m () iprop(True)) a x)
      (prepost_mod i o m a x) := by
  apply tsim_implies_trefines
  intro n
  dsimp only [prepost_mod]
  tstep_i
  intro e
  tstep_s
  refine ⟨e,rfl,?_⟩
  tstep_s
  apply (pp_to_all_forall _ _).mpr
  intro r y he x' hs
  tstep_i
  apply pp_to_ex_mono _ _ _ he
  rintro r' y' ⟨hr,hy⟩
  subst r' y'
  refine ⟨x',hs,?_⟩
  tstep_i
  rintro _ ⟨rfl⟩
  tstep_i
  refine ⟨iprop(True),?_,?_⟩
  · apply satisfiable_emp_valid
    isplit
    · ipureintro
      trivial
    isplit <;> ipureintro <;> trivial
  refine tsim_remember
    (mi := prepost_trans i o (prepost_trans prepost_id.{q,e₁} prepost_id m.m_trans))
    (ms := prepost_trans i o m.m_trans) (fun _ l r =>
    match l,r with
    | ((p,((p',σ),((c',_),xf))),((c₁,a₁),x₁)), ((p₂,σ₂),((c₂,a₂),x₂)) =>
      ∃ rx : UPred M, xf = uPred_shrink (M := Unit) iprop(True) ∧ p = SMProg ∧
        p' = p₂ ∧ σ = σ₂ ∧ c₁ = PPInside ∧ x₁ = x₂ ∧ x₁ = uPred_shrink rx ∧
        c' = PPInside ∧ c₂ = PPInside ∧ a₁ = a₂ ∧
        ((∃ e, p' = SMProgRecv e) ∨ p' = SMProg)) _ _ _ _
    ⟨x',rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,.inl ⟨_,rfl⟩⟩ (fun _ _ _ _ _ => id) ?_
  rintro j _ loop ⟨⟨p,⟨⟨p',σ⟩,⟨⟨c',_⟩,xf⟩⟩⟩,⟨⟨c₁,a₁⟩,x₁⟩⟩
    ⟨⟨_,_⟩,⟨⟨c₂,_⟩,_⟩⟩ ⟨rx,hf,hp,rfl,rfl,hc₁,rfl,hx,hc',hc₂,rfl,hp'⟩
  subst xf p c₁ x₁ c' c₂
  rcases hp' with ⟨e,rfl⟩|rfl
  · tstep_both
    apply steps_impl_step_end
    intro k Q h
    cases k with
    | some e' =>
      intro he
      subst e'
      tstep_trace
      refine ⟨some e,rfl,steps_spec_step_end _ _ _ _ _ h ?_⟩
      intro z hz
      refine TTraceEnd ⟨z,hz,loop _ _ _ (o_le.refl _) ?_⟩ .nil
      exact ⟨rx,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,.inr rfl⟩
    | none =>
      tstep_trace
      refine ⟨none,steps_spec_step_end _ _ _ _ _ h ?_⟩
      intro z hz
      refine TTraceEnd ⟨z,hz,loop _ _ _ (o_le.refl _) ?_⟩ .nil
      exact ⟨rx,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,.inl ⟨_,rfl⟩⟩
  · tstep_both
    apply steps_impl_step_end
    intro k Q h
    tstep_trace
    refine ⟨k,steps_spec_step_end _ _ _ _ _ h ?_⟩
    intro z hz
    cases k with
    | none =>
      refine TTraceEnd ⟨z,hz,loop _ _ _ (o_le.refl _) ?_⟩ .nil
      exact ⟨rx,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,.inr rfl⟩
    | some e =>
      refine TTraceEnd ⟨z,hz,?_⟩ .nil
      tstep_i
      intro hout xu hxu
      tstep_i
      intro _
      apply (pp_to_all_forall _ _).mpr
      intro r y he xn hn
      tstep_s
      apply pp_to_ex_mono _ _ _ he
      rintro r' y' ⟨hr,hy⟩
      subst r' y'
      refine ⟨xn,hn,hout,rfl,?_⟩
      tstep_i
      intro e'
      tstep_s
      refine ⟨e',rfl,?_⟩
      tstep_s
      apply (pp_to_all_forall _ _).mpr
      intro r' y' he' x'' hs'
      tstep_i
      apply pp_to_ex_mono _ _ _ he'
      rintro r'' y'' ⟨hr,hy⟩
      subst r'' y''
      refine ⟨x'',hs',?_⟩
      tstep_i
      rintro _ ⟨rfl⟩
      tstep_i
      refine ⟨iprop(True),hxu,loop _ _ _ (o_le.refl _) ?_⟩
      exact ⟨x'',rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,.inl ⟨_,rfl⟩⟩

/-! ## Linking wrappers (393–624) -/

universe t₁ t₂ r₁ r₂
section prepostLink
variable {EV₁ : Type e₁} {EV₂ : Type e₂} {S₁ : Type t₁} {S₂ : Type t₂} {S : Type t}
    {Sr₁ : Type r₁} {Sr₂ : Type r₂} {M : Type u} [UCMRA M] [Shrink.{u,b} M]
    (INV : SeqProductCase → S₁ → S₂ → S → UPred M → UPred M → UPred M → Sr₁ → Sr₂ → Prop)
    (i₁ : EV₂ → S₁ → Prepost.{q,_,u} (EV₁ × S₁) M)
    (o₁ : EV₁ → S₁ → Prepost.{q,_,u} (EV₂ × S₁) M)
    (i₂ : EV₂ → S₂ → Prepost.{q,_,u} (EV₁ × S₂) M)
    (o₂ : EV₁ → S₂ → Prepost.{q,_,u} (EV₂ × S₂) M)
    (i : EV₂ → S → Prepost.{q,_,u} (EV₁ × S) M)
    (o : EV₁ → S → Prepost.{q,_,u} (EV₂ × S) M)
    (R₁ : LinkRel EV₂ Sr₁) (R₂ : LinkRel EV₁ Sr₂)
    (m₁ m₂ : Module.{max s t₁ t₂ t r₁ r₂ b e₁ e₂,e₁} (io_event EV₁))

private def prepostLinkInv
    (l : (link_trans R₁ (prepost_trans i₁ o₁ m₁.m_trans) (prepost_trans i₂ o₂ m₂.m_trans)).m_state)
    (r : (prepost_trans i o (link_trans R₂ m₁.m_trans m₂.m_trans)).m_state) : Prop :=
  match l,r with
  | (((l₁,sr₁),((f₁,σ₁),((c₁,s₁),x₁))),((f₂,σ₂),((c₂,s₂),x₂))),
      ((f,(((l₂,sr₂),σ₁'),σ₂')),((c,s),x)) =>
    ∃ sp rx₁ rx₂ rx,
      x₁ = uPred_shrink rx₁ ∧ x₂ = uPred_shrink rx₂ ∧ x = uPred_shrink rx ∧
      σ₁ = σ₁' ∧ σ₂ = σ₂' ∧ INV sp s₁ s₂ s rx₁ rx₂ rx sr₁ sr₂ ∧
      ((sp = none ∧ l₁ = MLFRun none ∧ f = SMFilter ∧
        c₁ = PPOutside ∧ c₂ = PPOutside ∧ c = PPOutside ∧
        f₁ = SMFilter ∧ f₂ = SMFilter ∧ l₂ = MLFRun none) ∨
       (sp = some SPLeft ∧
        ((∃ e, l₂ = MLFRecv SPLeft e ∧ f₁ = SMProgRecv (Incoming,e)) ∨
          (l₂ = MLFRun (some SPLeft) ∧ f₁ = SMProg)) ∧
        c₁ = PPInside ∧ c₂ = PPOutside ∧ c = PPInside ∧
        f = SMProg ∧ f₂ = SMFilter ∧ l₁ = MLFRun (some SPLeft)) ∨
       (sp = some SPRight ∧
        ((∃ e, l₂ = MLFRecv SPRight e ∧ f₂ = SMProgRecv (Incoming,e)) ∨
          (l₂ = MLFRun (some SPRight) ∧ f₂ = SMProg)) ∧
        c₁ = PPOutside ∧ c₂ = PPInside ∧ c = PPInside ∧
        f = SMProg ∧ f₁ = SMFilter ∧ l₁ = MLFRun (some SPRight)))

@[rocq_alias dimsum.core.prepost.prepost_link]
theorem prepost_link (s₁ : S₁) (s₂ : S₂) (x₁ x₂ x : UPred M) (sr₁ : Sr₁) (sr₂ : Sr₂) (s : S)
    [VisNoAng m₁.m_trans] [VisNoAng m₂.m_trans] :
    (∀ p s e p' s' e' ok₁, R₁ p s e p' s' e' ok₁ → p ≠ p') →
    INV none s₁ s₂ s x₁ x₂ x sr₁ sr₂ →
    (∀ s₁ s₂ s x₁ x₂ x sr₁ sr₂ e sr₁' e' ok₁,
       INV none s₁ s₂ s x₁ x₂ x sr₁ sr₂ →
       R₁ none sr₁ e (some SPLeft) sr₁' e' ok₁ →
       pp_to_all (i e' s) (fun r₁ y₁ =>
       ∀ x', satisfiable iprop(x ∗ y₁ ∗ x') →
       ok₁ ∧
       pp_to_ex (i₁ e' s₁) (fun r₂ y₂ => ∃ e₀ sr₂' x₂' ok₂,
         satisfiable iprop(x₁ ∗ y₂ ∗ x₂') ∧
         r₁.1 = r₂.1 ∧
         R₂ none sr₂ e₀ (some SPLeft) sr₂' r₁.1 ok₂ ∧
         (ok₂ → INV (some SPLeft) r₂.2 s₂ r₁.2 x₂' x₂ x' sr₁' sr₂')))) →
    (∀ s₁ s₂ s x₁ x₂ x sr₁ sr₂ e sr₁' e' ok₁,
       INV none s₁ s₂ s x₁ x₂ x sr₁ sr₂ →
       R₁ none sr₁ e (some SPRight) sr₁' e' ok₁ →
       pp_to_all (i e' s) (fun r₁ y₁ =>
       ∀ x', satisfiable iprop(x ∗ y₁ ∗ x') →
       ok₁ ∧
       pp_to_ex (i₂ e' s₂) (fun r₂ y₂ => ∃ e₀ sr₂' x₂' ok₂,
         satisfiable iprop(x₂ ∗ y₂ ∗ x₂') ∧
         r₁.1 = r₂.1 ∧
         R₂ none sr₂ e₀ (some SPRight) sr₂' r₁.1 ok₂ ∧
         (ok₂ → INV (some SPRight) s₁ r₂.2 r₁.2 x₁ x₂' x' sr₁' sr₂')))) →
    (∀ s₁ s₂ s x₁ x₂ x sr₁ sr₂ e ok₁,
        INV (some SPLeft) s₁ s₂ s x₁ x₂ x sr₁ sr₂ →
        pp_to_all (o₁ e s₁) (fun r₁ y₁ => ∀ sr₁' e' x',
          satisfiable iprop(x' ∗ y₁ ∗ x₁) →
          R₁ (some SPLeft) sr₁ r₁.1 (some SPRight) sr₁' e' ok₁ →
          ok₁ ∧
          pp_to_ex (i₂ e' s₂) (fun r₂ y₂ => ∃ sr₂' x₂' ok₂,
            satisfiable iprop(x₂ ∗ y₂ ∗ x₂') ∧
            R₂ (some SPLeft) sr₂ e (some SPRight) sr₂' r₂.1 ok₂ ∧
            (ok₂ → INV (some SPRight) r₁.2 r₂.2 s x' x₂' x sr₁' sr₂')))) →
    (∀ s₁ s₂ s x₁ x₂ x sr₁ sr₂ e ok₁,
        INV (some SPLeft) s₁ s₂ s x₁ x₂ x sr₁ sr₂ →
        pp_to_all (o₁ e s₁) (fun r₁ y₁ => ∀ sr₁' e' x',
          satisfiable iprop(x' ∗ y₁ ∗ x₁) →
          R₁ (some SPLeft) sr₁ r₁.1 none sr₁' e' ok₁ →
          ∃ e'' sr₂' ok₂,
            R₂ (some SPLeft) sr₂ e none sr₂' e'' ok₂ ∧
            ok₁ ∧
            ok₂ ∧
            pp_to_ex (o e'' s) (fun r₂ y₂ => ∃ x₂',
              satisfiable iprop(x₂' ∗ y₂ ∗ x) ∧
              r₂.1 = e' ∧
              INV none r₁.2 s₂ r₂.2 x' x₂ x₂' sr₁' sr₂'))) →
    (∀ s₁ s₂ s x₁ x₂ x sr₁ sr₂ e ok₁,
        INV (some SPRight) s₁ s₂ s x₁ x₂ x sr₁ sr₂ →
        pp_to_all (o₂ e s₂) (fun r₁ y₁ => ∀ sr₁' e' x',
          satisfiable iprop(x' ∗ y₁ ∗ x₂) →
          R₁ (some SPRight) sr₁ r₁.1 (some SPLeft) sr₁' e' ok₁ →
          ok₁ ∧
          pp_to_ex (i₁ e' s₁) (fun r₂ y₂ => ∃ sr₂' x₂' ok₂,
            satisfiable iprop(x₁ ∗ y₂ ∗ x₂') ∧
            R₂ (some SPRight) sr₂ e (some SPLeft) sr₂' r₂.1 ok₂ ∧
            (ok₂ → INV (some SPLeft) r₂.2 r₁.2 s x₂' x' x sr₁' sr₂')))) →
    (∀ s₁ s₂ s x₁ x₂ x sr₁ sr₂ e ok₁,
        INV (some SPRight) s₁ s₂ s x₁ x₂ x sr₁ sr₂ →
        pp_to_all (o₂ e s₂) (fun r₁ y₁ => ∀ sr₁' e' x',
          satisfiable iprop(x' ∗ y₁ ∗ x₂) →
          R₁ (some SPRight) sr₁ r₁.1 none sr₁' e' ok₁ →
          ∃ e'' sr₂' ok₂,
            R₂ (some SPRight) sr₂ e none sr₂' e'' ok₂ ∧
            ok₁ ∧
            ok₂ ∧
            pp_to_ex (o e'' s) (fun r₂ y₂ => ∃ x₂',
              satisfiable iprop(x₂' ∗ y₂ ∗ x) ∧
              r₂.1 = e' ∧
              INV none s₁ r₁.2 r₂.2 x₁ x' x₂' sr₁' sr₂'))) →
    trefines (link_mod R₁ (prepost_mod i₁ o₁ m₁ s₁ x₁) (prepost_mod i₂ o₂ m₂ s₂ x₂) sr₁)
      (prepost_mod i o (link_mod R₂ m₁ m₂ sr₂) s x) := by
  intro hneq hi hnL hnR hLR hLn hRL hRn
  apply tsim_implies_trefines
  intro n
  refine tsim_remember (fun _ => prepostLinkInv.{q,u,b,e₁,e₂,s,t,t₁,t₂,r₁,r₂} INV i₁ o₁ i₂ o₂ i o R₁ R₂ m₁ m₂)
    _ _ _ _ ⟨none,x₁,x₂,x,rfl,rfl,rfl,rfl,rfl,hi,.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
    (fun _ _ _ _ _ => id) ?_
  clear hi
  rintro j _ loop ⟨⟨⟨l₁,sr₁⟩,⟨⟨f₁,σ₁⟩,⟨⟨c₁,s₁⟩,x₁⟩⟩⟩,⟨⟨f₂,σ₂⟩,⟨⟨c₂,s₂⟩,x₂⟩⟩⟩
    ⟨⟨f,⟨⟨⟨l₂,sr₂⟩,σ₁'⟩,σ₂'⟩⟩,⟨⟨c,s⟩,x⟩⟩ ⟨sp,rx₁,rx₂,rx,hx₁,hx₂,hx,hσ₁,hσ₂,hinv,hcases⟩
  subst x₁ x₂ x σ₁ σ₂
  rcases hcases with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,(⟨e,rfl,rfl⟩|⟨rfl,rfl⟩),rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,(⟨e,rfl,rfl⟩|⟨rfl,rfl⟩),rfl,rfl,rfl,rfl,rfl,rfl⟩
  · tstep_i
    intro e p' sr₁' e' ok₁ hR
    tstep_s
    refine ⟨e',rfl,?_⟩
    tstep_s
    apply (pp_to_all_forall _ _).mpr
    intro ri xi hi x' hsat
    cases p' with
    | SPLeft =>
      revert ri xi hi x' hsat
      apply pp_to_all_forall_2
      apply pp_to_all_mono _ _ _ (hnL _ _ _ _ _ _ _ _ _ _ _ _ hinv hR)
      intro r y hcont x' hs
      obtain ⟨hok,hpp⟩ := hcont x' hs
      subst ok₁
      simp only [link_to_case,ite_true]
      tstep_i
      intro a ha
      cases ha
      tstep_i
      apply pp_to_ex_mono _ _ _ hpp
      rintro r' y' ⟨e₀,sr₂',x₂',ok₂,hs',he,hR',hi'⟩
      refine ⟨x₂',hs',?_⟩
      tstep_s
      refine ⟨e₀,SPLeft,sr₂',r.1,ok₂,hR',rfl,?_⟩
      cases ok₂ with
      | false =>
        simp only [link_to_case,Bool.false_eq_true,ite_false]
        tstep_s
      | true =>
        apply loop j _ _ (o_le.refl _)
        exact ⟨some SPLeft,x₂',rx₂,x',rfl,rfl,rfl,rfl,rfl,hi' rfl,
          .inr (.inl ⟨rfl,.inl ⟨r.1,rfl,by rw [he]⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩)⟩
    | SPRight =>
      revert ri xi hi x' hsat
      apply pp_to_all_forall_2
      apply pp_to_all_mono _ _ _ (hnR _ _ _ _ _ _ _ _ _ _ _ _ hinv hR)
      intro r y hcont x' hs
      obtain ⟨hok,hpp⟩ := hcont x' hs
      subst ok₁
      simp only [link_to_case,ite_true]
      tstep_i
      intro a ha
      cases ha
      tstep_i
      apply pp_to_ex_mono _ _ _ hpp
      rintro r' y' ⟨e₀,sr₂',x₂',ok₂,hs',he,hR',hi'⟩
      refine ⟨x₂',hs',?_⟩
      tstep_s
      refine ⟨e₀,SPRight,sr₂',r.1,ok₂,hR',rfl,?_⟩
      cases ok₂ with
      | false =>
        simp only [link_to_case,Bool.false_eq_true,ite_false]
        tstep_s
      | true =>
        apply loop j _ _ (o_le.refl _)
        exact ⟨some SPRight,rx₁,x₂',x',rfl,rfl,rfl,rfl,rfl,hi' rfl,
          .inr (.inr ⟨rfl,.inl ⟨r.1,rfl,by rw [he]⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩)⟩
  · refine tsim_mirror m₁.m_trans σ₁'
      (fun m => link_trans R₁ (prepost_trans i₁ o₁ m) (prepost_trans i₂ o₂ m₂.m_trans))
      (fun m => prepost_trans i o (link_trans R₂ m m₂.m_trans))
      (fun z => (((MLFRun (some SPLeft),sr₁),
    ((SMProgRecv (Incoming,e),z),((PPInside,s₁),uPred_shrink rx₁))),
    ((SMFilter,σ₂'),((PPOutside,s₂),uPred_shrink rx₂))))
      (fun z => ((SMProg,(((MLFRecv SPLeft e,sr₂),z),σ₂')),((PPInside,s),uPred_shrink rx))) _ _ ?_
    intro z l hl step
    tstep_both
    apply step
    rintro (_|a) Q hs hloop
    · tstep_trace
      exact ⟨none,tsim_mirror_s _ _ (fun _ => _) (fun _ => _) _ _ _ _ hs hloop⟩
    rintro h
    subst a
    tstep_trace
    refine ⟨¿e,rfl,steps_spec_step_end _ _ _ _ _ hs ?_⟩
    intro y hy
    refine TTraceEnd ⟨y,hy,loop l _ _ hl ?_⟩ .nil
    exact ⟨some SPLeft,rx₁,rx₂,rx,rfl,rfl,rfl,rfl,rfl,hinv,
      .inr (.inl ⟨rfl,.inr ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩)⟩
  · tstep_both
    apply steps_impl_step_end
    intro k Q hs
    cases k with
    | none =>
      tstep_trace
      refine ⟨none,steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro z hz
      refine TTraceEnd ⟨z,hz,loop j _ _ (o_le.refl _) ?_⟩ .nil
      exact ⟨some SPLeft,rx₁,rx₂,rx,rfl,rfl,rfl,rfl,rfl,hinv,
        .inr (.inl ⟨rfl,.inr ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩)⟩
    | some e =>
      obtain ⟨z,hz⟩ := vis_no_all (m := m₁.m_trans) _ _ _ hs
      refine TTraceEnd ⟨z,(hz _).mpr rfl,?_⟩ .nil
      tstep_i
      intro hout
      apply (pp_to_all_forall _ _).mpr
      intro ri xi hi x' hsat p' sr₁' e' ok₁ hR _
      cases p' with
      | some p' =>
        cases p' with
        | SPLeft => exact False.elim (hneq _ _ _ _ _ _ _ hR rfl)
        | SPRight =>
          revert ri xi hi x' hsat sr₁' e' hR
          apply pp_to_all_forall_2
          apply pp_to_all_mono _ _ _ (hLR _ _ _ _ _ _ _ _ _ ok₁ hinv)
          intro r y hc x' hsat sr₁' e' hR
          obtain ⟨hok,hpp⟩ := hc _ _ _ hsat hR
          subst ok₁
          simp only [link_to_case,ite_true]
          tstep_i
          intro a ha
          cases ha
          tstep_i
          apply pp_to_ex_mono _ _ _ hpp
          rintro r' y' ⟨sr₂',x₂',ok₂,hs',hR',hi'⟩
          refine ⟨x₂',hs',?_⟩
          obtain ⟨d,e⟩ := e
          change d = Outgoing at hout
          subst d
          tstep_s
          refine ⟨¡e,some SPRight,sr₂',r'.1,ok₂,hR',steps_spec_step_end _ _ _ _ _ hs ?_⟩
          intro w hw
          obtain rfl := (hz w).mp hw
          cases ok₂ with
          | false =>
            simp only [link_to_case,Bool.false_eq_true,ite_false]
            tstep_s
          | true =>
            apply loop j _ _ (o_le.refl _)
            exact ⟨some SPRight,x',x₂',rx,rfl,rfl,rfl,rfl,rfl,hi' rfl,
              .inr (.inr ⟨rfl,.inl ⟨r'.1,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩)⟩
      | none =>
        revert ri xi hi x' hsat sr₁' e' hR
        apply pp_to_all_forall_2
        apply pp_to_all_mono _ _ _ (hLn _ _ _ _ _ _ _ _ _ ok₁ hinv)
        intro r y hc x' hsat sr₁' e' hR
        obtain ⟨e'',sr₂',ok₂,hR',hok₁,hok₂,hpp⟩ := hc _ _ _ hsat hR
        obtain ⟨d,e⟩ := e
        change d = Outgoing at hout
        subst d ok₁ ok₂
        tstep_s
        refine ⟨¡e,none,sr₂',e'',true,hR',steps_spec_step_end _ _ _ _ _ hs ?_⟩
        intro w hw
        obtain rfl := (hz w).mp hw
        tstep_s
        apply pp_to_ex_mono _ _ _ hpp
        rintro r' y' ⟨x₂',hs',he,hi'⟩
        refine ⟨x₂',hs',rfl,congrArg (fun a => (Outgoing,a)) he,?_⟩
        apply loop j _ _ (o_le.refl _)
        exact ⟨none,x',rx₂,x₂',rfl,rfl,rfl,rfl,rfl,hi',
          .inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · tstep_both
    apply steps_impl_step_end
    intro k Q hs
    cases k with
    | some a =>
      intro ha
      subst a
      tstep_trace
      refine ⟨¿e,rfl,steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro z hz
      refine TTraceEnd ⟨z,hz,loop j _ _ (o_le.refl _) ?_⟩ .nil
      exact ⟨some SPRight,rx₁,rx₂,rx,rfl,rfl,rfl,rfl,rfl,hinv,
        .inr (.inr ⟨rfl,.inr ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩)⟩
    | none =>
      tstep_trace
      refine ⟨none,steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro z hz
      refine TTraceEnd ⟨z,hz,loop j _ _ (o_le.refl _) ?_⟩ .nil
      exact ⟨some SPRight,rx₁,rx₂,rx,rfl,rfl,rfl,rfl,rfl,hinv,
        .inr (.inr ⟨rfl,.inl ⟨e,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩)⟩
  · tstep_both
    apply steps_impl_step_end
    intro k Q hs
    cases k with
    | none =>
      tstep_trace
      refine ⟨none,steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro z hz
      refine TTraceEnd ⟨z,hz,loop j _ _ (o_le.refl _) ?_⟩ .nil
      exact ⟨some SPRight,rx₁,rx₂,rx,rfl,rfl,rfl,rfl,rfl,hinv,
        .inr (.inr ⟨rfl,.inr ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩)⟩
    | some e =>
      obtain ⟨z,hz⟩ := vis_no_all (m := m₂.m_trans) _ _ _ hs
      refine TTraceEnd ⟨z,(hz _).mpr rfl,?_⟩ .nil
      tstep_i
      intro hout
      apply (pp_to_all_forall _ _).mpr
      intro ri xi hi x' hsat p' sr₁' e' ok₁ hR _
      cases p' with
      | some p' =>
        cases p' with
        | SPRight => exact False.elim (hneq _ _ _ _ _ _ _ hR rfl)
        | SPLeft =>
          revert ri xi hi x' hsat sr₁' e' hR
          apply pp_to_all_forall_2
          apply pp_to_all_mono _ _ _ (hRL _ _ _ _ _ _ _ _ _ ok₁ hinv)
          intro r y hc x' hsat sr₁' e' hR
          obtain ⟨hok,hpp⟩ := hc _ _ _ hsat hR
          subst ok₁
          simp only [link_to_case,ite_true]
          tstep_i
          intro a ha
          cases ha
          tstep_i
          apply pp_to_ex_mono _ _ _ hpp
          rintro r' y' ⟨sr₂',x₂',ok₂,hs',hR',hi'⟩
          refine ⟨x₂',hs',?_⟩
          obtain ⟨d,e⟩ := e
          change d = Outgoing at hout
          subst d
          tstep_s
          refine ⟨¡e,some SPLeft,sr₂',r'.1,ok₂,hR',steps_spec_step_end _ _ _ _ _ hs ?_⟩
          intro w hw
          obtain rfl := (hz w).mp hw
          cases ok₂ with
          | false =>
            simp only [link_to_case,Bool.false_eq_true,ite_false]
            tstep_s
          | true =>
            apply loop j _ _ (o_le.refl _)
            exact ⟨some SPLeft,x₂',x',rx,rfl,rfl,rfl,rfl,rfl,hi' rfl,
              .inr (.inl ⟨rfl,.inl ⟨r'.1,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩)⟩
      | none =>
        revert ri xi hi x' hsat sr₁' e' hR
        apply pp_to_all_forall_2
        apply pp_to_all_mono _ _ _ (hRn _ _ _ _ _ _ _ _ _ ok₁ hinv)
        intro r y hc x' hsat sr₁' e' hR
        obtain ⟨e'',sr₂',ok₂,hR',hok₁,hok₂,hpp⟩ := hc _ _ _ hsat hR
        obtain ⟨d,e⟩ := e
        change d = Outgoing at hout
        subst d ok₁ ok₂
        tstep_s
        refine ⟨¡e,none,sr₂',e'',true,hR',steps_spec_step_end _ _ _ _ _ hs ?_⟩
        intro w hw
        obtain rfl := (hz w).mp hw
        tstep_s
        apply pp_to_ex_mono _ _ _ hpp
        rintro r' y' ⟨x₂',hs',he,hi'⟩
        refine ⟨x₂',hs',rfl,congrArg (fun a => (Outgoing,a)) he,?_⟩
        apply loop j _ _ (o_le.refl _)
        exact ⟨none,rx₁,x',x₂',rfl,rfl,rfl,rfl,rfl,hi',
          .inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

end prepostLink

/-! ## Combining two successive wrappers (626–721) -/

universe e u₁ u₂

@[rocq_alias dimsum.core.prepost.mod_prepost_combine]
theorem mod_prepost_combine
    {EV₁ : Type e₁} {EV₂ : Type e₂} {EV : Type e} {S₁ : Type t₁} {S₂ : Type t₂} {S : Type t}
    {M₁ : Type u₁} {M₂ : Type u₂} {M : Type u} [UCMRA M₁] [UCMRA M₂] [UCMRA M]
    [Shrink.{u₁,b} M₁] [Shrink.{u₂,b} M₂] [Shrink.{u,b} M]
    (m : Module.{max s t₁ t₂ t b e₁ e₂ e,e} (io_event EV))
    (INV : Player → S₁ → S₂ → S → UPred M₁ → UPred M₂ → UPred M → Prop)
    (i₁ : EV₁ → S₁ → Prepost.{q,_,u₁} (EV₂ × S₁) M₁)
    (o₁ : EV₂ → S₁ → Prepost.{q,_,u₁} (EV₁ × S₁) M₁)
    (i₂ : EV₂ → S₂ → Prepost.{q,_,u₂} (EV × S₂) M₂)
    (o₂ : EV → S₂ → Prepost.{q,_,u₂} (EV₂ × S₂) M₂)
    (i : EV₁ → S → Prepost.{q,_,u} (EV × S) M)
    (o : EV → S → Prepost.{q,_,u} (EV₁ × S) M)
    (s₁ : S₁) (s₂ : S₂) (s : S) (x₁ : UPred M₁) (x₂ : UPred M₂) (x : UPred M)
    [VisNoAng m.m_trans] :
    (∀ e, pp_to_all (i e s) (fun _ y => ∀ x',
         satisfiable iprop(x ∗ y ∗ x') →
         ∃ x₀, INV Env s₁ s₂ s x₁ x₂ x₀ ∧ satisfiable iprop(x₀ ∗ y ∗ x'))) →
    (∀ s₁ s₂ s x₁ x₂ x e,
        INV Env s₁ s₂ s x₁ x₂ x →
        pp_to_all (i e s) (fun r y => ∀ x',
         satisfiable iprop(x ∗ y ∗ x') →
          pp_to_ex (i₁ e s₁) (fun r₁ y₁ => ∃ x₁',
            satisfiable iprop(x₁ ∗ y₁ ∗ x₁') ∧
            pp_to_ex (i₂ r₁.1 s₂) (fun r₂ y₂ => ∃ x₂',
              satisfiable iprop(x₂ ∗ y₂ ∗ x₂') ∧
              r.1 = r₂.1 ∧
              INV Prog r₁.2 r₂.2 r.2 x₁' x₂' x')))) →
    (∀ s₁ s₂ s x₁ x₂ x e,
        INV Prog s₁ s₂ s x₁ x₂ x →
        pp_to_all (o₂ e s₂) (fun r₂ y₂ => ∀ x₂',
          satisfiable iprop(x₂' ∗ y₂ ∗ x₂) →
          pp_to_all (o₁ r₂.1 s₁) (fun r₁ y₁ => ∀ x₁',
          satisfiable iprop(x₁' ∗ y₁ ∗ x₁) →
            pp_to_ex (o e s) (fun r y => ∃ x',
              satisfiable iprop(x' ∗ y ∗ x) ∧
              r.1 = r₁.1 ∧
              INV Env r₁.2 r₂.2 r.2 x₁' x₂' x')))) →
    trefines (prepost_mod i₁ o₁ (prepost_mod i₂ o₂ m s₂ x₂) s₁ x₁)
      (prepost_mod i o m s x) := by
  intro hinit henv hprog
  apply tsim_implies_trefines
  intro n
  refine tsim_remember (mi := prepost_trans i₁ o₁ (prepost_trans i₂ o₂ m.m_trans))
    (ms := prepost_trans i o m.m_trans) (fun _ l r =>
    match l,r with
    | ((f₁,((f₂,σ₁),((c₂,a₂),y₂))),((c₁,a₁),y₁)), ((f,σ),((c,a),y)) =>
      ∃ p rx₁ rx₂ rx,
        y₁ = uPred_shrink rx₁ ∧ y₂ = uPred_shrink rx₂ ∧ y = uPred_shrink rx ∧
        σ = σ₁ ∧ (match p with
          | Env => ∀ e, pp_to_all (i e a) (fun _ z => ∀ x', satisfiable iprop(rx ∗ z ∗ x') →
              ∃ rx₀, INV p a₁ a₂ a rx₁ rx₂ rx₀ ∧ satisfiable iprop(rx₀ ∗ z ∗ x'))
          | Prog => INV p a₁ a₂ a rx₁ rx₂ rx) ∧
        ((p = Env ∧ f₁ = SMFilter ∧ f₂ = SMFilter ∧ f = SMFilter ∧
            c₁ = PPOutside ∧ c₂ = PPOutside ∧ c = PPOutside) ∨
          (p = Prog ∧ f₁ = SMProg ∧ c₁ = PPInside ∧ c₂ = PPInside ∧ c = PPInside ∧
            ((f = SMProg ∧ f₂ = SMProg) ∨ ∃ e, f = SMProgRecv e ∧ f₂ = SMProgRecv e))))
    _ _ _ _ ⟨Env,x₁,x₂,x,rfl,rfl,rfl,rfl,hinit,.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
    (fun _ _ _ _ _ => id) ?_
  clear hinit
  rintro j _ loop ⟨⟨f₁,⟨⟨f₂,σ₁⟩,⟨⟨c₂,a₂⟩,y₂⟩⟩⟩,⟨⟨c₁,a₁⟩,y₁⟩⟩
    ⟨⟨f,σ⟩,⟨⟨c,a⟩,y⟩⟩ ⟨p,rx₁,rx₂,rx,hy₁,hy₂,hy,rfl,hinv,hcases⟩
  subst y₁ y₂ y
  rcases hcases with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,(⟨rfl,rfl⟩|⟨e,rfl,rfl⟩)⟩
  · tstep_i
    intro e
    tstep_s
    refine ⟨e,rfl,?_⟩
    tstep_s
    apply (pp_to_all_forall _ _).mpr
    intro r y he x' hs
    obtain ⟨rx₀,hi,hs₀⟩ := pp_to_all_forall_2 _ _ (hinv e) r y he x' hs
    have hpp := pp_to_all_forall_2 _ _ (henv _ _ _ _ _ _ e hi) r y he x' hs₀
    tstep_i
    apply pp_to_ex_mono _ _ _ hpp
    rintro r₁ y₁ ⟨x₁',hs₁,hpp₂⟩
    refine ⟨x₁',hs₁,?_⟩
    tstep_i
    intro d hd
    cases hd
    tstep_i
    apply pp_to_ex_mono _ _ _ hpp₂
    rintro r₂ y₂ ⟨x₂',hs₂,he',hi'⟩
    refine ⟨x₂',hs₂,loop j _ _ (o_le.refl _) ?_⟩
    exact ⟨Prog,x₁',x₂',x',rfl,rfl,rfl,rfl,hi',
      .inr ⟨rfl,rfl,rfl,rfl,rfl,.inr ⟨_,rfl,by rw [he']⟩⟩⟩
  · tstep_both
    apply steps_impl_step_end
    intro k Q hs
    cases k with
    | none =>
      tstep_trace
      refine ⟨none,steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro w hw
      refine TTraceEnd ⟨w,hw,loop j _ _ (o_le.refl _) ?_⟩ .nil
      exact ⟨Prog,rx₁,rx₂,rx,rfl,rfl,rfl,rfl,hinv,.inr ⟨rfl,rfl,rfl,rfl,rfl,.inl ⟨rfl,rfl⟩⟩⟩
    | some e =>
      obtain ⟨z,hz⟩ := vis_no_all (m := m.m_trans) _ _ _ hs
      refine TTraceEnd ⟨z,(hz _).mpr rfl,?_⟩ .nil
      tstep_i
      intro hout
      apply pp_to_all_mono _ _ _ (hprog _ _ _ _ _ _ e.2 hinv)
      intro r₂ y₂ hc x₂' hs₂
      tstep_i
      intro _
      apply pp_to_all_mono _ _ _ (hc x₂' hs₂)
      intro r₁ y₁ hc₁ x₁' hs₁
      tstep_s
      refine ⟨some e,steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro w hw
      obtain rfl := (hz w).mp hw
      tstep_s
      apply pp_to_ex_mono _ _ _ (hc₁ x₁' hs₁)
      rintro r y ⟨x',hs',he,hi⟩
      refine ⟨x',hs',hout,congrArg (fun a => (Outgoing,a)) he,loop j _ _ (o_le.refl _) ?_⟩
      refine ⟨Env,x₁',x₂',x',rfl,rfl,rfl,rfl,?_,.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
      intro e
      apply (pp_to_all_forall _ _).mpr
      exact fun _ _ _ _ h => ⟨x',hi,h⟩
  · tstep_both
    apply steps_impl_step_end
    intro k Q hs
    cases k with
    | none =>
      tstep_trace
      refine ⟨none,steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro w hw
      refine TTraceEnd ⟨w,hw,loop j _ _ (o_le.refl _) ?_⟩ .nil
      exact ⟨Prog,rx₁,rx₂,rx,rfl,rfl,rfl,rfl,hinv,
        .inr ⟨rfl,rfl,rfl,rfl,rfl,.inr ⟨e,rfl,rfl⟩⟩⟩
    | some e' =>
      intro he
      subst e'
      tstep_trace
      refine ⟨some e,rfl,steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro w hw
      refine TTraceEnd ⟨w,hw,loop j _ _ (o_le.refl _) ?_⟩ .nil
      exact ⟨Prog,rx₁,rx₂,rx,rfl,rfl,rfl,rfl,hinv,.inr ⟨rfl,rfl,rfl,rfl,rfl,.inl ⟨rfl,rfl⟩⟩⟩

/-! ## Combination using three satisfiability embeddings (724–841) -/

@[rocq_alias dimsum.core.prepost.mod_prepost_combine_bi]
theorem mod_prepost_combine_bi
    {EV₁ : Type e₁} {EV₂ : Type e₂} {EV : Type e} {S₁ : Type t₁} {S₂ : Type t₂} {S : Type t}
    {M₁ : Type u} {M₂ : Type u} {M : Type u} [UCMRA M₁] [UCMRA M₂] [UCMRA M]
    [Shrink.{u,b} M₁] [Shrink.{u,b} M₂] [Shrink.{u,b} M]
    [ORA.Discrete M₁] [ORA.Discrete M₂] [ORA.Discrete M]
    [∀ x : M₁, CoreCancelable x] [∀ x : M₂, CoreCancelable x] [∀ x : M, CoreCancelable x]
    (m : Module.{max s t₁ t₂ t b e₁ e₂ e,e} (io_event EV))
    (i₁ : EV₁ → S₁ → Prepost.{q,_,u} (EV₂ × S₁) M₁)
    (o₁ : EV₂ → S₁ → Prepost.{q,_,u} (EV₁ × S₁) M₁)
    (i₂ : EV₂ → S₂ → Prepost.{q,_,u} (EV × S₂) M₂)
    (o₂ : EV → S₂ → Prepost.{q,_,u} (EV₂ × S₂) M₂)
    (i : EV₁ → S → Prepost.{q,_,u} (EV × S) M)
    (o : EV → S → Prepost.{q,_,u} (EV₁ × S) M)
    (s₁ : S₁) (s₂ : S₂) (s : S) (x₁ : UPred M₁) (x₂ : UPred M₂) (x : UPred M)
    [VisNoAng m.m_trans] :
    (∃ (GF : BundledGFunctors.{u,u,u}) (g₁ : SatG GF M₁) (g₂ : SatG GF M₂) (g : SatG GF M),
      ∀ (γ₁ : SatName M₁) (γ₂ : SatName M₂) (γ : SatName M),
      ∃ INV : Player → S₁ → S₂ → S → IProp GF,
        let W₁ := @sat GF M₁ _ g₁ _ γ₁
        let W₂ := @sat GF M₂ _ g₂ _ γ₂
        let W := @sat GF M _ g _ γ
        (∀ e, pp_to_all (i e s) (fun _ y =>
          ⊢@{IProp GF} ⌈x ∗ y @ᵂ W⌉ -∗
            ∃ x₁' : UPred M₁, ∃ x₂' : UPred M₂,
              ⌜satisfiable iprop(x₁' ∗ x₁)⌝ ∗ ⌜satisfiable iprop(x₂' ∗ x₂)⌝ ∗
              (⌈{W₁}⌉ -∗ ⌈{W₂}⌉ -∗ ⌈{W}⌉ -∗ ⌈x₁' @ᵂ W₁⌉ -∗ ⌈x₂' @ᵂ W₂⌉ ==∗
                INV Env s₁ s₂ s ∗ ⌈y @ᵂ W⌉ ∗ ⌈{W₁}⌉ ∗ ⌈{W₂}⌉ ∗ ⌈{W}⌉))) ∧
        (∀ s₁ s₂ s e, pp_to_all (i e s) (fun r y =>
          ⊢@{IProp GF} ⌈{W₁}⌉ -∗ ⌈{W₂}⌉ -∗ ⌈{W}⌉ -∗ ⌈y @ᵂ W⌉ -∗ INV Env s₁ s₂ s ==∗
            pp_to_ex_bi W₁ (i₁ e s₁) (fun r₁ =>
            pp_to_ex_bi W₂ (i₂ r₁.1 s₂) (fun r₂ =>
            iprop(⌜r.1 = r₂.1⌝ ∗ INV Prog r₁.2 r₂.2 r.2 ∗ ⌈{W₁}⌉ ∗ ⌈{W₂}⌉ ∗ ⌈{W}⌉))))) ∧
        (∀ s₁ s₂ s e, pp_to_all (o₂ e s₂) (fun r₂ y₂ =>
          pp_to_all (o₁ r₂.1 s₁) (fun r₁ y₁ =>
            ⊢@{IProp GF} ⌈{W₁}⌉ -∗ ⌈{W₂}⌉ -∗ ⌈{W}⌉ -∗ ⌈y₁ @ᵂ W₁⌉ -∗ ⌈y₂ @ᵂ W₂⌉ -∗
              INV Prog s₁ s₂ s ==∗ pp_to_ex_bi W (o e s) (fun r =>
              iprop(⌜r.1 = r₁.1⌝ ∗ INV Env r₁.2 r₂.2 r.2 ∗ ⌈{W₁}⌉ ∗ ⌈{W₂}⌉ ∗ ⌈{W}⌉)))))) →
    trefines (prepost_mod i₁ o₁ (prepost_mod i₂ o₂ m s₂ x₂) s₁ x₁) (prepost_mod i o m s x) := by
  rintro ⟨GF,g₁,g₂,g,h⟩
  have hclosed : satisfiable (M := IResUR GF) iprop(∃ γ₁ : SatName M₁, ∃ γ₂ : SatName M₂,
      ∃ γ : SatName M, sat_closed (GF := GF) γ₁ true x₁ ∗
        sat_closed (GF := GF) γ₂ true x₂ ∗ sat_closed (GF := GF) γ true x) := by
    refine satisfiable_bmono iprop(True) _ (satisfiable_emp_valid _ true_intro) ?_
    iintro -
    imod sat_alloc_closed (GF := GF) x₁ with ⟨%γ₁,h₁⟩
    imod sat_alloc_closed (GF := GF) x₂ with ⟨%γ₂,h₂⟩
    imod sat_alloc_closed (GF := GF) x with ⟨%γ,h⟩
    imodintro
    iexists γ₁,γ₂,γ
    iframe
  iSatStart hclosed
  iintro ⟨%γ₁,%γ₂,%γ,hγ₁,hγ₂,hγ⟩
  iSatStop hsat
  obtain ⟨INV,hinit,henv,hprog⟩ := h γ₁ γ₂ γ
  refine mod_prepost_combine.{q,u,b,e₁,e₂,s,t,t₁,t₂,e,u,u} m
    (fun pl a₁ a₂ a x₁ x₂ x => satisfiable (M := IResUR GF) iprop(INV pl a₁ a₂ a ∗
      (match pl with
       | Env => iprop(⌈x₁ @ᵂ sat (GF := GF) γ₁⌉ ∗ ⌈{sat (GF := GF) γ₁}⌉ ∗
          ⌈x₂ @ᵂ sat (GF := GF) γ₂⌉ ∗ ⌈{sat (GF := GF) γ₂}⌉ ∗ sat_closed (GF := GF) γ false x)
       | Prog => iprop(sat_closed (GF := GF) γ₁ false x₁ ∗ sat_closed (GF := GF) γ₂ false x₂ ∗
          ⌈x @ᵂ sat (GF := GF) γ⌉ ∗ ⌈{sat (GF := GF) γ}⌉))))
    i₁ o₁ i₂ o₂ i o s₁ s₂ s x₁ x₂ x ?_ ?_ ?_
  · intro e
    apply pp_to_all_mono _ _ _ (hinit e)
    intro r y hw x' hs
    iSatStartBupd hsat
    have he := satisfiable_mono _ _ hs sep_symm
    imod hγ $$ %(iprop(y ∗ x')) %he with ⟨ht,hx⟩
    simp only [Bool.cond_true]
    icases hx with ⟨⟨hy,hx'⟩,hx⟩
    ihave ⟨%x₁',%x₂',hs₁,hs₂,hw'⟩ := hw $$ [$hx $hy]
    icases hs₁ with %hs₁
    icases hs₂ with %hs₂
    imod hγ₁ $$ %x₁' %hs₁ with ⟨ht₁,hx₁⟩
    imod hγ₂ $$ %x₂' %hs₂ with ⟨ht₂,hx₂⟩
    simp only [Bool.cond_true]
    icases hx₁ with ⟨hx₁',hx₁⟩
    icases hx₂ with ⟨hx₂',hx₂⟩
    imod hw' $$ ht₁ ht₂ ht hx₁' hx₂' with ⟨hi,hy,ht₁,ht₂,ht⟩
    icombine hy hx' as hpair
    ihave ⟨%x₀,hs₀,hc⟩ := sat_close (GF := GF) γ iprop(y ∗ x') $$ hpair ht
    icases hs₀ with %hs₀
    imodintro
    iSatStop hs'
    refine ⟨x₀,?_,satisfiable_mono _ _ hs₀ sep_symm⟩
    iSatMono hs'
    iframe
  · clear hsat
    intro a₁ a₂ a u₁ u₂ u e hsat
    apply pp_to_all_mono _ _ _ (henv a₁ a₂ a e)
    intro r y hw x' hs
    iSatStartBupd hsat
    iintro ⟨hi,hu₁,ht₁,hu₂,ht₂,hγ⟩
    have he := satisfiable_mono _ _ hs sep_symm
    imod hγ $$ %(iprop(y ∗ x')) %he with ⟨ht,hx⟩
    simp only [Bool.cond_false]
    icases hx with ⟨hy,hx'⟩
    imod hw $$ ht₁ ht₂ ht hy hi with hp
    ihave ⟨%r₁,%y₁,he₁,hy₁,hp⟩ := pp_to_ex_bi_to_ex (sat (GF := GF) γ₁) _ _ $$ hp
    icases he₁ with %he₁
    ihave ⟨%r₂,%y₂,he₂,hy₂,he,hi,ht₁,ht₂,ht⟩ := pp_to_ex_bi_to_ex (sat (GF := GF) γ₂) _ _ $$ hp
    icases he₂ with %he₂
    icases he with %he'
    imodintro
    iSatStop hs'
    apply pp_to_ex_mono _ _ _ he₁
    rintro _ _ ⟨rfl,rfl⟩
    iSatStart hs'
    icombine hu₁ hy₁ as h₁
    ihave ⟨%x₁',hs₁,hc₁⟩ := sat_close (GF := GF) γ₁ iprop(u₁ ∗ y₁) $$ h₁ ht₁
    icases hs₁ with %hs₁
    iSatStop hs'
    refine ⟨x₁',satisfiable_mono _ _ hs₁ sep_assoc.mp,?_⟩
    apply pp_to_ex_mono _ _ _ he₂
    rintro _ _ ⟨rfl,rfl⟩
    iSatStart hs'
    icombine hu₂ hy₂ as h₂
    ihave ⟨%x₂',hs₂,hc₂⟩ := sat_close (GF := GF) γ₂ iprop(u₂ ∗ y₂) $$ h₂ ht₂
    icases hs₂ with %hs₂
    iSatStop hs'
    refine ⟨x₂',satisfiable_mono _ _ hs₂ sep_assoc.mp,he',?_⟩
    iSatMono hs'
    iframe
  · clear hsat
    intro a₁ a₂ a u₁ u₂ u e hsat
    apply pp_to_all_mono _ _ _ (hprog a₁ a₂ a e)
    intro r₂ y₂ h₂ x₂' hs₂
    apply pp_to_all_mono _ _ _ h₂
    intro r₁ y₁ hw x₁' hs₁
    iSatStartBupd hsat
    iintro ⟨hi,hγ₁,hγ₂,hu,ht⟩
    have he₁ := satisfiable_mono _ _ hs₁ sep_assoc.mpr
    imod hγ₁ $$ %(iprop(x₁' ∗ y₁)) %he₁ with ⟨ht₁,hx₁⟩
    simp only [Bool.cond_false]
    icases hx₁ with ⟨hx₁',hy₁⟩
    have he₂ := satisfiable_mono _ _ hs₂ sep_assoc.mpr
    imod hγ₂ $$ %(iprop(x₂' ∗ y₂)) %he₂ with ⟨ht₂,hx₂⟩
    simp only [Bool.cond_false]
    icases hx₂ with ⟨hx₂',hy₂⟩
    imod hw $$ ht₁ ht₂ ht hy₁ hy₂ hi with hp
    ihave ⟨%r,%y,he,hy,he',hi,ht₁,ht₂,ht⟩ := pp_to_ex_bi_to_ex (sat (GF := GF) γ) _ _ $$ hp
    icases he with %he
    icases he' with %he'
    imodintro
    iSatStop hs'
    apply pp_to_ex_mono _ _ _ he
    rintro _ _ ⟨rfl,rfl⟩
    iSatStart hs'
    icombine hu hy as hpair
    ihave ⟨%x',hs,hc⟩ := sat_close (GF := GF) γ iprop(u ∗ y) $$ hpair ht
    icases hs with %hs
    iSatStop hs'
    refine ⟨x',satisfiable_mono _ _ hs (sep_symm.trans (sep_mono .rfl sep_symm)),he',?_⟩
    iSatMono hs'
    iframe

/-! ## Implementing one wrapper by another (843–947) -/

@[rocq_alias dimsum.core.prepost.mod_prepost_impl]
theorem mod_prepost_impl
    {EV₁ : Type e₁} {EV₂ : Type e₂} {Si : Type t₁} {Ss : Type t₂}
    {Mi : Type u₁} {Ms : Type u₂} [UCMRA Mi] [UCMRA Ms] [Shrink.{u₁,b} Mi] [Shrink.{u₂,b} Ms]
    (m : Module.{max s t₁ t₂ b e₁ e₂,e₂} (io_event EV₂))
    (INV : Player → Si → Ss → UPred Mi → UPred Ms → Prop)
    (i_i : EV₁ → Si → Prepost.{q,_,u₁} (EV₂ × Si) Mi)
    (o_i : EV₂ → Si → Prepost.{q,_,u₁} (EV₁ × Si) Mi)
    (i_s : EV₁ → Ss → Prepost.{q,_,u₂} (EV₂ × Ss) Ms)
    (o_s : EV₂ → Ss → Prepost.{q,_,u₂} (EV₁ × Ss) Ms)
    (si : Si) (ss : Ss) (xi : UPred Mi) (xs : UPred Ms) [VisNoAng m.m_trans] :
    INV Env si ss xi xs →
    (∀ si ss xi xs e,
        INV Env si ss xi xs →
        pp_to_all (i_s e ss) (fun rs ys => ∀ xs',
         satisfiable iprop(xs ∗ ys ∗ xs') →
          pp_to_ex (i_i e si) (fun ri yi => ∃ xi',
            satisfiable iprop(xi ∗ yi ∗ xi') ∧
            rs.1 = ri.1 ∧
            INV Prog ri.2 rs.2 xi' xs'))) →
    (∀ si ss xi xs e,
        INV Prog si ss xi xs →
        pp_to_all (o_i e si) (fun ri yi => ∀ xi',
          satisfiable iprop(xi' ∗ yi ∗ xi) →
          pp_to_ex (o_s e ss) (fun rs ys => ∃ xs',
            satisfiable iprop(xs' ∗ ys ∗ xs) ∧
            rs.1 = ri.1 ∧
            INV Env ri.2 rs.2 xi' xs'))) →
    trefines (prepost_mod i_i o_i m si xi)
      (prepost_mod i_s o_s m ss xs) := by
  intro hinit henv hprog
  apply tsim_implies_trefines
  intro n
  refine tsim_remember (mi := prepost_trans i_i o_i m.m_trans)
    (ms := prepost_trans i_s o_s m.m_trans) (fun _ l r =>
    match l,r with
    | ((fi,σi),((ci,ai),yi)), ((fs,σs),((cs,as'),ys)) =>
      ∃ p rxi rxs, yi = uPred_shrink rxi ∧ ys = uPred_shrink rxs ∧ σi = σs ∧
        INV p ai as' rxi rxs ∧ fi = fs ∧ ci = cs ∧
        ((p = Env ∧ fi = SMFilter ∧ ci = PPOutside) ∨
         (p = Prog ∧ ci = PPInside ∧ (fi = SMProg ∨ ∃ e, fi = SMProgRecv e))))
    _ _ _ _ ⟨Env,xi,xs,rfl,rfl,rfl,hinit,rfl,rfl,.inl ⟨rfl,rfl,rfl⟩⟩ (fun _ _ _ _ _ => id) ?_
  clear hinit
  rintro j _ loop ⟨⟨fi,σi⟩,⟨⟨ci,ai⟩,yi⟩⟩ ⟨⟨fs,σs⟩,⟨⟨cs,as'⟩,ys⟩⟩
    ⟨p,rxi,rxs,hyi,hys,rfl,hinv,rfl,rfl,hcases⟩
  subst yi ys
  rcases hcases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,(rfl|⟨e,rfl⟩)⟩
  · tstep_i
    intro e
    tstep_s
    refine ⟨e,rfl,?_⟩
    tstep_s
    apply pp_to_all_mono _ _ _ (henv _ _ _ _ e hinv)
    intro r y hc xs' hs
    tstep_i
    apply pp_to_ex_mono _ _ _ (hc xs' hs)
    rintro r₁ y₁ ⟨xi',hi,he,hinv'⟩
    refine ⟨xi',hi,loop j _ _ (o_le.refl _) ?_⟩
    exact ⟨Prog,xi',xs',rfl,rfl,rfl,hinv',by rw [he],rfl,.inr ⟨rfl,rfl,.inr ⟨_,rfl⟩⟩⟩
  · tstep_both
    apply steps_impl_step_end
    intro k Q hs
    cases k with
    | none =>
      tstep_trace
      refine ⟨none,steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro w hw
      refine TTraceEnd ⟨w,hw,loop j _ _ (o_le.refl _) ?_⟩ .nil
      exact ⟨Prog,rxi,rxs,rfl,rfl,rfl,hinv,rfl,rfl,.inr ⟨rfl,rfl,.inl rfl⟩⟩
    | some e =>
      obtain ⟨z,hz⟩ := vis_no_all (m := m.m_trans) _ _ _ hs
      refine TTraceEnd ⟨z,(hz _).mpr rfl,?_⟩ .nil
      tstep_i
      intro hout
      apply pp_to_all_mono _ _ _ (hprog _ _ _ _ e.2 hinv)
      intro r₂ y₂ hc xi' hi
      tstep_s
      refine ⟨some e,steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro w hw
      obtain rfl := (hz w).mp hw
      tstep_s
      apply pp_to_ex_mono _ _ _ (hc xi' hi)
      rintro r y ⟨xs',hs',he,hinv'⟩
      refine ⟨xs',hs',hout,congrArg (fun a => (Outgoing,a)) he,loop j _ _ (o_le.refl _) ?_⟩
      exact ⟨Env,xi',xs',rfl,rfl,rfl,hinv',rfl,rfl,.inl ⟨rfl,rfl,rfl⟩⟩
  · tstep_both
    apply steps_impl_step_end
    intro k Q hs
    cases k with
    | none =>
      tstep_trace
      refine ⟨none,steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro w hw
      refine TTraceEnd ⟨w,hw,loop j _ _ (o_le.refl _) ?_⟩ .nil
      exact ⟨Prog,rxi,rxs,rfl,rfl,rfl,hinv,rfl,rfl,.inr ⟨rfl,rfl,.inr ⟨e,rfl⟩⟩⟩
    | some e' =>
      intro he
      subst e'
      tstep_trace
      refine ⟨some e,rfl,steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro w hw
      refine TTraceEnd ⟨w,hw,loop j _ _ (o_le.refl _) ?_⟩ .nil
      exact ⟨Prog,rxi,rxs,rfl,rfl,rfl,hinv,rfl,rfl,.inr ⟨rfl,rfl,.inl rfl⟩⟩

@[rocq_alias dimsum.core.prepost.mod_prepost_impl_prop]
theorem mod_prepost_impl_prop
    {EV₁ : Type e₁} {EV₂ : Type e₂} {S : Type t} {M : Type u} [UCMRA M] [Shrink.{u,b} M]
    (m : Module.{max s t b e₁ e₂,e₂} (io_event EV₂))
    (i : EV₁ → S → Prepost.{q,_,u} (EV₂ × S) M)
    (o : EV₂ → S → Prepost.{q,_,u} (EV₁ × S) M) (s : S) (xi₀ xs₀ : UPred M)
    [VisNoAng m.m_trans] :
    (∀ e, pp_to_all (i e s) (fun _ x' => ⊢@{UPred M} xs₀ -∗ x' ==∗ xi₀ ∗ x')) →
    trefines (prepost_mod i o m s xi₀) (prepost_mod i o m s xs₀) := by
  intro hsub
  refine mod_prepost_impl.{q,b,e₁,e₂,s,t,t,u,u} m (fun p si ss xi xs => si = ss ∧
    match p with
    | Env => (ss = s ∧ xs = xs₀ ∧ xi = xi₀) ∨ xs = xi
    | Prog => xi = xs) i o i o s s xi₀ xs₀ ⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩ ?_ ?_
  · rintro si ss xi xs e ⟨rfl,hx⟩
    apply (pp_to_all_forall _ _).mpr
    intro r y he xs' hs
    apply pp_to_ex_mono _ _ _ he
    rintro r' y' ⟨hr,hy⟩
    subst r' y'
    refine ⟨xs',?_,rfl,rfl,rfl⟩
    rcases hx with ⟨rfl,rfl,rfl⟩ | rfl
    · have hw := pp_to_all_forall_2 _ _ (hsub e) r y he
      change satisfiable iprop(xi ∗ y ∗ xs')
      iSatMonoBupd hs
      iintro ⟨hx,hy,hx'⟩
      imod hw $$ hx hy with ⟨hx,hy⟩
      imodintro
      iframe
    · exact hs
  · rintro si ss xi xs e ⟨rfl,rfl⟩
    apply (pp_to_all_forall _ _).mpr
    intro r y he xi' hs
    apply pp_to_ex_mono _ _ _ he
    rintro r' y' ⟨hr,hy⟩
    subst r' y'
    exact ⟨xi',hs,rfl,rfl,.inr rfl⟩

/-! ## The wrapper respects the I/O discipline (949–979) -/

section wrapperIO
variable {S : Type t} {EV₁ : Type e₁} {EV₂ : Type e₂} (M : Type u) [UCMRA M] [Shrink.{u,b} M]
    (m : ModTrans.{s,e₁} (io_event EV₁))
    (i : EV₂ → S → Prepost.{q,_,u} (EV₁ × S) M)
    (o : EV₁ → S → Prepost.{q,_,u} (EV₂ × S) M)

private abbrev prepostRecv (σ : (prepost_trans i o m).m_state) : Prop :=
  σ.1.1 = SMFilter ∧ σ.2.1.1 = PPOutside

private theorem prepost_io_step (σ : (prepost_trans i o m).m_state) (k : Option (io_event EV₂)) (P)
    (hs : (prepost_trans i o m).m_step σ k P) :
    (prepostRecv M m i o σ →
      ∃ a, k = ¿a ∧ ∀ y, P y → ¬prepostRecv M m i o y) ∧
    (¬prepostRecv M m i o σ →
      (k = none ∧ ∀ y, P y → ¬prepostRecv M m i o y) ∨
      (∃ a, k = ¡a ∧ ∀ y, P y → prepostRecv M m i o y)) := by
  rcases σ with ⟨⟨p,σ⟩,⟨⟨c,a⟩,x⟩⟩
  dsimp only [prepostRecv]
  cases hs with
  | @StateTransformStep z _ Q hs he =>
    change (product_trans
      (seq_product_trans m (prepost_filter_trans.{q,u,b,e₁,e₂,s,t} i o))
      (map_mod_trans (seq_map_filter.{max s t b e₁ e₂,e₁,e₂}
        (EV₁ := io_event EV₁) (EV₂ := io_event EV₂)))).m_state → Prop at Q
    cases hs with
    | FilterStep hs hr =>
      cases hs with
      | @ProductStepL k' z w W hs =>
        cases k' with
        | some _ => cases hr
        | none =>
          have hp := (Prod.mk.inj he).2
          have hc := (Prod.mk.inj (Prod.mk.inj he).1).2
          generalize hk : (none : Option (SeqProductEvent (io_event EV₁)
            (SMEvent (io_event EV₁) (io_event EV₂)))) = l at hs
          cases hs with
          | SPNoneS => cases hk
          | @SPLeftS e _ _ _ _ _ _ =>
            have hne : p ≠ SMFilter := by
              intro h
              subst p
              cases (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj he).1).1).1
            refine ⟨fun h => False.elim (hne h.1),fun _ => .inl ⟨hr,?_⟩⟩
            rintro y ⟨_,rfl,_,hy⟩ ⟨h,_⟩
            exact hne (((Prod.mk.inj (hp.symm.trans hy)).1).trans h)
          | @SPRightS e _ _ _ _ hf _ =>
            cases e with
            | some _ => cases hk
            | none =>
              dsimp only at hc
              subst_vars
              cases hf
              · refine ⟨(by rintro ⟨_,h⟩; cases h),fun _ => .inl ⟨rfl,?_⟩⟩
                rintro y ⟨_,rfl,⟨_,_,h⟩,_⟩ ⟨_,hy⟩
                obtain ⟨_,_,⟨_,_,he⟩,_⟩ := (pp_to_ex_exists _ _).mp h
                cases (congrArg (fun z => z.1.1) he).symm.trans hy
              · refine ⟨(by rintro ⟨_,h⟩; cases h),fun _ => .inl ⟨rfl,?_⟩⟩
                rintro y ⟨_,rfl,⟨_,_,h⟩,_⟩ ⟨_,hy⟩
                cases (congrArg (fun z => z.1.1) h).symm.trans hy
      | ProductStepR hs =>
        cases hs with
        | MapS _ => cases hr
        | MapUbS => cases (Prod.mk.inj (Prod.mk.inj he).2).2
      | @ProductStepBoth ev _ _ _ _ _ hs hf =>
        cases hf with
        | @MapS _ ev' out q' ok hf =>
          change some (ev',out) = some (ev,k) at hr
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr)
          have hp := (Prod.mk.inj (Prod.mk.inj he).2).1
          have hc := (Prod.mk.inj (Prod.mk.inj he).1).2
          generalize hk : some ev' = l at hs
          cases hs with
          | SPNoneS => cases hk; cases hf
          | @SPLeftS e _ _ _ _ _ _ =>
            cases e with
            | none => cases hk
            | some _ =>
              cases hk
              dsimp only at hp
              cases hf <;> subst p
              all_goals
                refine ⟨(by rintro ⟨h,_⟩; cases h),fun _ => .inl ⟨rfl,?_⟩⟩
                rintro y ⟨_,rfl,_,hy⟩ ⟨h,_⟩
                cases (Prod.mk.inj hy).1.symm.trans h
          | @SPRightS e _ _ _ _ hstep _ =>
            cases e with
            | none => cases hk
            | some _ =>
              cases hk
              dsimp only at hc hp
              subst_vars
              cases hstep <;> cases hf
              · refine ⟨fun _ => ⟨_,rfl,?_⟩,fun hn => False.elim (hn ⟨rfl,rfl⟩)⟩
                rintro y ⟨_,rfl,⟨_,_,h⟩,_⟩ ⟨_,hy⟩
                cases (congrArg (fun z => z.1.1) h).symm.trans hy
              · refine ⟨(by rintro ⟨_,h⟩; cases h),fun _ => .inl ⟨rfl,?_⟩⟩
                rintro y ⟨_,rfl,_,hy⟩ ⟨h,_⟩
                cases (Prod.mk.inj hy).1.symm.trans h
              · refine ⟨(by rintro ⟨_,h⟩; cases h),fun _ => .inl ⟨rfl,?_⟩⟩
                rintro y ⟨_,rfl,⟨_,_,h⟩,_⟩ ⟨_,hy⟩
                cases (congrArg (fun z => z.1.1) h).symm.trans hy
              · refine ⟨(by rintro ⟨_,h⟩; cases h),fun _ => .inr ⟨_,rfl,?_⟩⟩
                rintro y ⟨_,rfl,⟨_,_,h⟩,hy⟩
                exact ⟨(Prod.mk.inj hy).1,congrArg (fun z => z.1.1) h⟩

end wrapperIO

@[rocq_alias dimsum.core.prepost.prepost_mod_respectfulIO]
instance prepost_mod_respectfulIO {S : Type t} {EV₁ : Type e₁} {EV₂ : Type e₂}
    (M : Type u) [UCMRA M] [Shrink.{u,b} M] (m : Module.{s,e₁} (io_event EV₁))
    (i : EV₂ → S → Prepost.{q,_,u} (EV₁ × S) M)
    (o : EV₁ → S → Prepost.{q,_,u} (EV₂ × S) M) (s : S) (x : UPred M) :
    RespectfulIO.{max s t b e₁,e₂} (prepost_mod i o m s x) where
  respectfulIO := by
    apply tsim_implies_trefines
    intro n
    refine io_proof_recv.{max s t b e₁,e₂} (prepost_trans i o m.m_trans) _
      (prepostRecv M m.m_trans i o) n ⟨rfl,rfl⟩ ?_ ?_
    · exact fun z k P hz hs => (prepost_io_step M m.m_trans i o z k P hs).1 hz
    · exact fun z k P hz hs => (prepost_io_step M m.m_trans i o z k P hs).2 hz

-- As for link_mod, instance search sees the projections of a concrete module reduced.
instance (priority := 990) prepost_init_respectfulIO {S : Type t} {EV₁ : Type e₁} {EV₂ : Type e₂}
    (M : Type u) [UCMRA M] [Shrink.{u,b} M] (m : ModTrans.{s,e₁} (io_event EV₁))
    (i : EV₂ → S → Prepost.{q,_,u} (EV₁ × S) M)
    (o : EV₁ → S → Prepost.{q,_,u} (EV₂ × S) M) (s : S) (x : UPred M) (z : m.m_state) :
    RespectfulIO.{max s t b e₁,e₂}
      ⟨prepost_trans i o m,((SMFilter,z),((PPOutside,s),uPred_shrink x))⟩ :=
  prepost_mod_respectfulIO M ⟨m,z⟩ i o s x

end DimSum
