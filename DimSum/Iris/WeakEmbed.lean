/-
DimSum, dimsum/iris/weak_embed.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
Portions adapted from Iris-Lean, BI/Embedding.lean, ProofMode/InstancesEmbedding.lean
and ProofMode/Tactics/ModIntro.lean.
Copyright (c) The Iris-Lean Contributors. Authors: Haokun Li, Alvin Tang, Michael Sammler.
See third_party/iris-lean/LICENSE and third_party/iris-lean/NOTICE.
-/
module

public import Iris.BI
public import Iris.ProofMode
import DimSum.Base

/-! Weak embeddings between separation logics, with token-threaded basic updates. -/

@[expose] public section

namespace DimSum

open Iris Iris.Std Iris.BI Iris.BI.BIBase Iris.Algebra
local stepindex Nat

/-! ## The operation and mixin (8–78) -/

@[rocq_alias dimsum.core.iris.weak_embed.WeakEmbed]
structure WeakEmbed (A : Type _) (B : Type _) where
  weak_embed : A → B
  weak_embed_tok : B

attribute [rocq_alias dimsum.core.iris.weak_embed.Build_WeakEmbed] WeakEmbed.mk
attribute [rocq_alias dimsum.core.iris.weak_embed.weak_embed] WeakEmbed.weak_embed
attribute [rocq_alias dimsum.core.iris.weak_embed.weak_embed_tok] WeakEmbed.weak_embed_tok
export WeakEmbed (weak_embed weak_embed_tok)

scoped syntax "⌈" term " @ᵂ " term "⌉" : term
scoped syntax "⌈{" term "}⌉" : term

macro_rules
  | `(⌈$P @ᵂ $W⌉) => `(($W).weak_embed iprop($P))
  | `(⌈{$W}⌉) => `(($W).weak_embed_tok)

@[rocq_alias dimsum.core.iris.weak_embed.BiWeakEmbedMixin]
structure BiWeakEmbedMixin (A : Type _) (B : Type _) [BI A] [BI B]
    (W : WeakEmbed A B) : Prop where
  bi_weak_embed_mixin_ne : OFE.NonExpansive (weak_embed W)
  bi_weak_embed_mixin_mono : ∀ {P Q}, (P ⊢ Q) → (⌈P @ᵂ W⌉ ⊢ ⌈Q @ᵂ W⌉)
  bi_weak_embed_mixin_emp : ⌈emp @ᵂ W⌉ ⊣⊢ emp
  bi_weak_embed_mixin_True : True ⊢ ⌈True @ᵂ W⌉
  bi_weak_embed_mixin_and_2 : ∀ P Q, ⌈P @ᵂ W⌉ ∧ ⌈Q @ᵂ W⌉ ⊢ ⌈P ∧ Q @ᵂ W⌉
  bi_weak_embed_mixin_exist_1 : ∀ (Ψ : A → Prop) {R : B},
    (∀ P, Ψ P → ⌈P @ᵂ W⌉ ⊢ R) → ⌈sExists Ψ @ᵂ W⌉ ⊢ R
  bi_weak_embed_mixin_sep : ∀ P Q, ⌈P ∗ Q @ᵂ W⌉ ⊣⊢ ⌈P @ᵂ W⌉ ∗ ⌈Q @ᵂ W⌉
  bi_weak_embed_mixin_persistently_1 : ∀ P, ⌈<pers> P @ᵂ W⌉ ⊢ <pers> ⌈P @ᵂ W⌉

attribute [rocq_alias dimsum.core.iris.weak_embed.Build_BiWeakEmbedMixin] BiWeakEmbedMixin.mk
attribute [rocq_alias dimsum.core.iris.weak_embed.bi_weak_embed_mixin_ne] BiWeakEmbedMixin.bi_weak_embed_mixin_ne
attribute [rocq_alias dimsum.core.iris.weak_embed.bi_weak_embed_mixin_mono] BiWeakEmbedMixin.bi_weak_embed_mixin_mono
attribute [rocq_alias dimsum.core.iris.weak_embed.bi_weak_embed_mixin_emp] BiWeakEmbedMixin.bi_weak_embed_mixin_emp
attribute [rocq_alias dimsum.core.iris.weak_embed.bi_weak_embed_mixin_True] BiWeakEmbedMixin.bi_weak_embed_mixin_True
attribute [rocq_alias dimsum.core.iris.weak_embed.bi_weak_embed_mixin_and_2] BiWeakEmbedMixin.bi_weak_embed_mixin_and_2
attribute [rocq_alias dimsum.core.iris.weak_embed.bi_weak_embed_mixin_exist_1] BiWeakEmbedMixin.bi_weak_embed_mixin_exist_1
attribute [rocq_alias dimsum.core.iris.weak_embed.bi_weak_embed_mixin_sep] BiWeakEmbedMixin.bi_weak_embed_mixin_sep
attribute [rocq_alias dimsum.core.iris.weak_embed.bi_weak_embed_mixin_persistently_1] BiWeakEmbedMixin.bi_weak_embed_mixin_persistently_1

@[rocq_alias dimsum.core.iris.weak_embed.BiWeakEmbed]
structure BiWeakEmbed (A : Type _) (B : Type _) [BI A] [BI B] extends bi_weak_embed_embed : WeakEmbed A B where
  bi_weak_embed_mixin : BiWeakEmbedMixin A B bi_weak_embed_embed

attribute [rocq_alias dimsum.core.iris.weak_embed.Build_BiWeakEmbed] BiWeakEmbed.mk
attribute [rocq_alias dimsum.core.iris.weak_embed.bi_weak_embed_embed] BiWeakEmbed.bi_weak_embed_embed
attribute [rocq_alias dimsum.core.iris.weak_embed.bi_weak_embed_mixin] BiWeakEmbed.bi_weak_embed_mixin
export BiWeakEmbed (bi_weak_embed_embed bi_weak_embed_mixin)

variable {A : Type _} {B : Type _} [BI A] [BI B]

instance : CoeOut (BiWeakEmbed A B) (WeakEmbed A B) := ⟨bi_weak_embed_embed⟩

namespace WeakEmbed

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_bupd]
def weak_embed_bupd (W : WeakEmbed A B) [BIUpdate B] (P : B) : B :=
  iprop(⌈{W}⌉ ==∗ ⌈{W}⌉ ∗ P)

end WeakEmbed
export WeakEmbed (weak_embed_bupd)

scoped syntax "|==>⌈" term "⌉ " term:25 : term
scoped syntax:25 term:26 " ==∗⌈" term "⌉ " term:25 : term
macro_rules
  | `(|==>⌈$W⌉ $P) => `(($W).weak_embed_bupd iprop($P))
  | `(iprop($P ==∗⌈$W⌉ $Q)) => ``(iprop($P -∗ |==>⌈$W⌉ $Q))
  | `($P ==∗⌈$W⌉ $Q) => ``(⊢ $P ==∗⌈$W⌉ $Q)

@[rocq_alias dimsum.core.iris.weak_embed.BiWeakEmbedBUpd]
class BiWeakEmbedBUpd (W : BiWeakEmbed A B) [BIUpdate A] [BIUpdate B] : Prop where
  weak_embed_bupd_bupd : ∀ P, ⊢ ⌈|==> P @ᵂ W⌉ ==∗⌈W⌉ ⌈P @ᵂ W⌉

attribute [rocq_alias dimsum.core.iris.weak_embed.weak_embed_bupd_bupd] BiWeakEmbedBUpd.weak_embed_bupd_bupd
export BiWeakEmbedBUpd (weak_embed_bupd_bupd)

/-! ## Mixin projections and derived laws (81–157) -/

section laws
variable (W : BiWeakEmbed A B)

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_ne]
instance weak_embed_ne : OFE.NonExpansive W.weak_embed :=
  W.bi_weak_embed_mixin.bi_weak_embed_mixin_ne

@[rw_mono_rule, rocq_alias dimsum.core.iris.weak_embed.weak_embed_mono]
theorem weak_embed_mono {P Q : A} : (P ⊢ Q) → (⌈P @ᵂ W⌉ ⊢ ⌈Q @ᵂ W⌉) :=
  W.bi_weak_embed_mixin.bi_weak_embed_mixin_mono

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_emp]
theorem weak_embed_emp : ⌈emp @ᵂ W⌉ ⊣⊢ emp :=
  W.bi_weak_embed_mixin.bi_weak_embed_mixin_emp

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_True]
theorem weak_embed_True : True ⊢ ⌈True @ᵂ W⌉ :=
  W.bi_weak_embed_mixin.bi_weak_embed_mixin_True

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_and_2]
theorem weak_embed_and_2 (P Q : A) : ⌈P @ᵂ W⌉ ∧ ⌈Q @ᵂ W⌉ ⊢ ⌈P ∧ Q @ᵂ W⌉ :=
  W.bi_weak_embed_mixin.bi_weak_embed_mixin_and_2 P Q

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_exist_1]
theorem weak_embed_exist_1 (C : Sort _) (Φ : C → A) :
    ⌈∃ x, Φ x @ᵂ W⌉ ⊢ ∃ x, ⌈Φ x @ᵂ W⌉ :=
  W.bi_weak_embed_mixin.bi_weak_embed_mixin_exist_1 (fun P => ∃ x, Φ x = P)
    fun _ ⟨x,hx⟩ => hx ▸ exists_intro (Ψ := fun y => ⌈Φ y @ᵂ W⌉) x

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_sep]
theorem weak_embed_sep (P Q : A) : ⌈P ∗ Q @ᵂ W⌉ ⊣⊢ ⌈P @ᵂ W⌉ ∗ ⌈Q @ᵂ W⌉ :=
  W.bi_weak_embed_mixin.bi_weak_embed_mixin_sep P Q

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_persistently_1]
theorem weak_embed_persistently_1 (P : A) : ⌈<pers> P @ᵂ W⌉ ⊢ <pers> ⌈P @ᵂ W⌉ :=
  W.bi_weak_embed_mixin.bi_weak_embed_mixin_persistently_1 P

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_proper]
theorem weak_embed_proper {P Q : A} (h : P = Q) : ⌈P @ᵂ W⌉ = ⌈Q @ᵂ W⌉ :=
  (BiEntails.mk (weak_embed_mono W (BiEntails.of_eq h).mp)
    (weak_embed_mono W (BiEntails.of_eq h).mpr)).to_eq

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_flip_mono]
theorem weak_embed_flip_mono {P Q : A} : (Q ⊢ P) → (⌈Q @ᵂ W⌉ ⊢ ⌈P @ᵂ W⌉) :=
  weak_embed_mono W

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_emp_valid_2]
theorem weak_embed_emp_valid_2 (P : A) (h : ⊢ P) : ⊢ ⌈P @ᵂ W⌉ :=
  (weak_embed_emp W).mpr.trans (weak_embed_mono W h)

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_forall_1]
theorem weak_embed_forall_1 (C : Sort _) (Φ : C → A) :
    ⌈∀ x, Φ x @ᵂ W⌉ ⊢ ∀ x, ⌈Φ x @ᵂ W⌉ :=
  forall_intro fun x => weak_embed_mono W (forall_elim x)

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_exist]
theorem weak_embed_exist (C : Sort _) (Φ : C → A) :
    ⌈∃ x, Φ x @ᵂ W⌉ ⊣⊢ ∃ x, ⌈Φ x @ᵂ W⌉ :=
  ⟨weak_embed_exist_1 W C Φ, exists_elim fun x => weak_embed_mono W (exists_intro x)⟩

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_and_1]
theorem weak_embed_and_1 (P Q : A) : ⌈P ∧ Q @ᵂ W⌉ ⊢ ⌈P @ᵂ W⌉ ∧ ⌈Q @ᵂ W⌉ := by
  rw [and_forall_ite.to_eq, and_forall_ite.to_eq]
  refine (weak_embed_forall_1 W _ _).trans (forall_mono fun b => ?_)
  cases b <;> exact .rfl

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_and]
theorem weak_embed_and (P Q : A) : ⌈P ∧ Q @ᵂ W⌉ ⊣⊢ ⌈P @ᵂ W⌉ ∧ ⌈Q @ᵂ W⌉ :=
  ⟨weak_embed_and_1 W P Q, weak_embed_and_2 W P Q⟩

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_or]
theorem weak_embed_or (P Q : A) : ⌈P ∨ Q @ᵂ W⌉ ⊣⊢ ⌈P @ᵂ W⌉ ∨ ⌈Q @ᵂ W⌉ := by
  rw [or_exists_ite.to_eq, or_exists_ite.to_eq]
  refine (weak_embed_exist W _ _).trans (exists_congr fun b => ?_)
  cases b <;> exact .rfl

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_wand_1]
theorem weak_embed_wand_1 (P Q : A) : ⌈P -∗ Q @ᵂ W⌉ ⊢ ⌈P @ᵂ W⌉ -∗ ⌈Q @ᵂ W⌉ :=
  wand_intro_left ((weak_embed_sep W P iprop(P -∗ Q)).mpr.trans
    (weak_embed_mono W wand_elim_right))

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_pure]
theorem weak_embed_pure (φ : Prop) : ⌈⌜φ⌝ @ᵂ W⌉ ⊣⊢ ⌜φ⌝ := by
  rw [(pure_alt (PROP := A) φ).to_eq, (pure_alt (PROP := B) φ).to_eq]
  exact (weak_embed_exist W _ _).trans (exists_congr fun _ => ⟨true_intro,weak_embed_True W⟩)

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_affinely]
theorem weak_embed_affinely [BIAffine A] [BIAffine B] (P : A) :
    ⌈<affine> P @ᵂ W⌉ ⊣⊢ <affine> ⌈P @ᵂ W⌉ := by
  rw [(affine_affinely P).to_eq, (affine_affinely ⌈P @ᵂ W⌉).to_eq]
  exact .rfl

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_absorbingly]
theorem weak_embed_absorbingly (P : A) : ⌈<absorb> P @ᵂ W⌉ ⊣⊢ <absorb> ⌈P @ᵂ W⌉ :=
  (weak_embed_sep W _ _).trans (sep_congr (weak_embed_pure W True) .rfl)

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_intuitionistically_1]
theorem weak_embed_intuitionistically_1 [BIAffine A] [BIAffine B] (P : A) :
    ⌈□ P @ᵂ W⌉ ⊢ □ ⌈P @ᵂ W⌉ :=
  (weak_embed_affinely W _).mp.trans (affinely_mono (weak_embed_persistently_1 W P))

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_affinely_if]
theorem weak_embed_affinely_if [BIAffine A] [BIAffine B] (P : A) (b : Bool) :
    ⌈<affine>?b P @ᵂ W⌉ ⊣⊢ <affine>?b ⌈P @ᵂ W⌉ := by
  cases b
  · exact .rfl
  · exact weak_embed_affinely W P

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_absorbingly_if]
theorem weak_embed_absorbingly_if (P : A) (b : Bool) :
    ⌈<absorb>?b P @ᵂ W⌉ ⊣⊢ <absorb>?b ⌈P @ᵂ W⌉ := by
  cases b
  · exact .rfl
  · exact weak_embed_absorbingly W P

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_intuitionistically_if_1]
theorem weak_embed_intuitionistically_if_1 [BIAffine A] [BIAffine B] (P : A) (b : Bool) :
    ⌈□?b P @ᵂ W⌉ ⊢ □?b ⌈P @ᵂ W⌉ := by
  cases b
  · exact .rfl
  · exact weak_embed_intuitionistically_1 W P

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_persistent]
instance weak_embed_persistent (P : A) [Persistent P] : Persistent ⌈P @ᵂ W⌉ where
  persistent := (weak_embed_mono W Persistent.persistent).trans (weak_embed_persistently_1 W P)

end laws

/-- Recover the mixin's elimination rule from the ordinary existential law.
It suffices to instantiate that law at subtypes of the source logic. -/
theorem BiWeakEmbedMixin.exist_of_witness {X : Type u} [BI X] (W : WeakEmbed X B)
    (h : ∀ (C : Type u) (Φ : C → X), ⌈∃ x, Φ x @ᵂ W⌉ ⊢ ∃ x, ⌈Φ x @ᵂ W⌉)
    (Ψ : X → Prop) {R : B} (k : ∀ P, Ψ P → ⌈P @ᵂ W⌉ ⊢ R) :
    ⌈sExists Ψ @ᵂ W⌉ ⊢ R := by
  have eq : Ψ = (fun P => ∃ x : Subtype Ψ, x.val = P) := by
    funext P
    exact propext ⟨fun hp => ⟨⟨P,hp⟩,rfl⟩, fun ⟨x,hx⟩ => hx ▸ x.property⟩
  rw [eq]
  exact (h (Subtype Ψ) Subtype.val).trans (exists_elim fun x => k _ x.property)

/-! ## Homomorphisms and big operators (159–191) -/

section homomorphisms
open Iris.Algebra.BigOpL Iris.Algebra.BigOpM
variable (W : BiWeakEmbed A B)

theorem BiWeakEmbed.hom {op₁ : A → A → A} {op₂ : B → B → B}
    {e₁ : A} {e₂ : B} [MonoidOps op₁ e₁] [MonoidOps op₂ e₂]
    (h : ∀ x y, ⌈op₁ x y @ᵂ W⌉ ⊣⊢ op₂ ⌈x @ᵂ W⌉ ⌈y @ᵂ W⌉) (he : ⌈e₁ @ᵂ W⌉ ⊣⊢ e₂) :
    MonoidHomomorphism op₁ op₂ e₁ e₂ Eq W.weak_embed where
  rel_refl := rfl
  rel_trans := Eq.trans
  op_proper := fun ha hb => by rw [ha,hb]
  map_ne := weak_embed_ne W
  map_op := (h _ _).to_eq
  map_unit := he.to_eq

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_and_homomorphism]
instance weak_embed_and_homomorphism :
    MonoidHomomorphism BIBase.and BIBase.and iprop(True) iprop(True) Eq W.weak_embed :=
  W.hom (weak_embed_and W) (weak_embed_pure W True)

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_or_homomorphism]
instance weak_embed_or_homomorphism :
    MonoidHomomorphism BIBase.or BIBase.or iprop(False) iprop(False) Eq W.weak_embed :=
  W.hom (weak_embed_or W) (weak_embed_pure W False)

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_sep_homomorphism]
instance weak_embed_sep_homomorphism :
    MonoidHomomorphism BIBase.sep BIBase.sep emp emp Eq W.weak_embed :=
  W.hom (weak_embed_sep W) (weak_embed_emp W)

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_big_sepL]
theorem weak_embed_big_sepL {C : Type _} (Φ : Nat → C → A) (l : List C) :
    ⌈[∗list] k ↦ x ∈ l, Φ k x @ᵂ W⌉ ⊣⊢ [∗list] k ↦ x ∈ l, ⌈Φ k x @ᵂ W⌉ :=
  (bigOpL_hom (H := weak_embed_sep_homomorphism W) Φ l).to_bi

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_big_sepM]
theorem weak_embed_big_sepM {K V : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K]
    (Φ : K → V → A) (m : M V) :
    ⌈[∗map] k ↦ x ∈ m, Φ k x @ᵂ W⌉ ⊣⊢ [∗map] k ↦ x ∈ m, ⌈Φ k x @ᵂ W⌉ :=
  (bigOpM_hom (ι := weak_embed_sep_homomorphism W) Φ m).to_bi

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_big_sepS]
theorem weak_embed_big_sepS {C S : Type _} [LawfulFiniteSet S C] (Φ : C → A) (X : S) :
    ⌈[∗set] y ∈ X, Φ y @ᵂ W⌉ ⊣⊢ [∗set] y ∈ X, ⌈Φ y @ᵂ W⌉ :=
  (BigOpS.hom (weak_embed_sep_homomorphism W) Φ X).to_bi

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_big_sepMS]
theorem weak_embed_big_sepMS {C MS : Type _} [LawfulFiniteMultiSet MS C] (Φ : C → A) (X : MS) :
    ⌈[∗mset] y ∈ X, Φ y @ᵂ W⌉ ⊣⊢ [∗mset] y ∈ X, ⌈Φ y @ᵂ W⌉ :=
  (BigOpMS.hom (weak_embed_sep_homomorphism W) Φ X).to_bi

end homomorphisms

/-! ## Proof-mode instances (195–341) -/

open Iris.ProofMode

@[ipm_class, rocq_alias dimsum.core.iris.weak_embed.MakeWeakEmbed]
class MakeWeakEmbed (W : BiWeakEmbed A B) (P : A) (Q : outParam B) : Prop where
  make_weak_embed : ⌈P @ᵂ W⌉ ⊣⊢ Q

attribute [rocq_alias dimsum.core.iris.weak_embed.make_weak_embed] MakeWeakEmbed.make_weak_embed
export MakeWeakEmbed (make_weak_embed)

@[ipm_class, rocq_alias dimsum.core.iris.weak_embed.KnownMakeWeakEmbed]
class KnownMakeWeakEmbed (W : BiWeakEmbed A B) (P : A) (Q : outParam B) : Prop
    extends known_make_weak_embed : MakeWeakEmbed W P Q

attribute [ipm_backtrack, rocq_alias dimsum.core.iris.weak_embed.known_make_weak_embed] KnownMakeWeakEmbed.known_make_weak_embed
export KnownMakeWeakEmbed (known_make_weak_embed)

section make
variable (W : BiWeakEmbed A B)

@[rocq_alias dimsum.core.iris.weak_embed.make_weak_embed_pure]
instance make_weak_embed_pure (φ : Prop) : KnownMakeWeakEmbed W iprop(⌜φ⌝) iprop(⌜φ⌝) where
  make_weak_embed := weak_embed_pure W φ

@[rocq_alias dimsum.core.iris.weak_embed.make_weak_embed_emp]
instance make_weak_embed_emp : KnownMakeWeakEmbed W emp emp where
  make_weak_embed := weak_embed_emp W

@[rocq_alias dimsum.core.iris.weak_embed.make_weak_embed_default]
instance (priority := low) make_weak_embed_default (P : A) :
    MakeWeakEmbed W P ⌈P @ᵂ W⌉ where
  make_weak_embed := .rfl

end make

@[ipm_class, rocq_alias dimsum.core.iris.weak_embed.IntoWeakEmbed]
class IntoWeakEmbed (p : Bool) (W : BiWeakEmbed A B) (P : B) (Q : outParam A) : Prop where
  into_weak_embed : □?p P ⊢ ⌈□?p Q @ᵂ W⌉

attribute [rocq_alias dimsum.core.iris.weak_embed.into_weak_embed] IntoWeakEmbed.into_weak_embed
export IntoWeakEmbed (into_weak_embed)

section instances
variable (W : BiWeakEmbed A B)

-- Iris's .in mode supplies the destination BI to its custom instance search.
-- Lean's ordinary synthesizer sees only a semi-output here (InstancesEmbedding.lean).
set_option synthInstance.checkSynthOrder false in
@[rocq_alias dimsum.core.iris.weak_embed.as_emp_valid_weak_embed]
instance (priority := low) as_emp_valid_weak_embed (φ : Prop) (P : A)
    [h : AsEmpValid0 .into φ .in A inferInstance .out P] :
    AsEmpValid .into φ .in B inferInstance ⌈P @ᵂ W⌉ where
  as_emp_valid := ⟨fun hd hp => weak_embed_emp_valid_2 W P (h.as_emp_valid_0.as_emp_valid.1 hd hp),
    fun hd => nomatch hd⟩

@[rocq_alias dimsum.core.iris.weak_embed.into_pure_weak_embed]
instance into_pure_weak_embed (P : A) (φ : Prop) [h : IntoPure P φ] :
    IntoPure ⌈P @ᵂ W⌉ φ where
  into_pure := (weak_embed_mono W h.into_pure).trans (weak_embed_pure W φ).mp

@[rocq_alias dimsum.core.iris.weak_embed.from_pure_weak_embed]
instance from_pure_weak_embed a (P : A) ioφ (φ : Prop) [BIAffine A] [BIAffine B]
    [h : FromPure a P ioφ φ] : FromPure a ⌈P @ᵂ W⌉ ioφ φ where
  from_pure := (affinelyIf_mono (weak_embed_pure W φ).mpr).trans <|
    (weak_embed_affinely_if W _ a).mpr.trans (weak_embed_mono W h.from_pure)

@[rocq_alias dimsum.core.iris.weak_embed.into_wand_weak_embed]
instance into_wand_weak_embed p q (R : A) m (P Q : A)
    [h : IntoWand false false R m P Q] : IntoWand p q ⌈R @ᵂ W⌉ m ⌈P @ᵂ W⌉ ⌈Q @ᵂ W⌉ where
  into_wand := intuitionisticallyIf_elim.trans <|
    (weak_embed_mono W h.into_wand).trans <|
    (weak_embed_wand_1 W P Q).trans (wand_mono_left intuitionisticallyIf_elim)

@[rocq_alias dimsum.core.iris.weak_embed.from_and_weak_embed]
instance from_and_weak_embed (P Q₁ Q₂ : A) [h : FromAnd P Q₁ Q₂] :
    FromAnd ⌈P @ᵂ W⌉ ⌈Q₁ @ᵂ W⌉ ⌈Q₂ @ᵂ W⌉ where
  from_and := (weak_embed_and W _ _).mpr.trans (weak_embed_mono W h.from_and)

@[rocq_alias dimsum.core.iris.weak_embed.from_sep_weak_embed]
instance from_sep_weak_embed (P Q₁ Q₂ : A) [h : FromSep P Q₁ Q₂] :
    FromSep ⌈P @ᵂ W⌉ ⌈Q₁ @ᵂ W⌉ ⌈Q₂ @ᵂ W⌉ where
  from_sep := (weak_embed_sep W _ _).mpr.trans (weak_embed_mono W h.from_sep)

@[rocq_alias dimsum.core.iris.weak_embed.maybe_combine_sep_as_weak_embed]
instance maybe_combine_sep_as_weak_embed (Q₁ Q₂ P : A) [h : CombineSepAs Q₁ Q₂ P] :
    CombineSepAs ⌈Q₁ @ᵂ W⌉ ⌈Q₂ @ᵂ W⌉ ⌈P @ᵂ W⌉ where
  combine_sep_as := (weak_embed_sep W _ _).mpr.trans (weak_embed_mono W h.combine_sep_as)

@[rocq_alias dimsum.core.iris.weak_embed.combine_sep_gives_weak_embed]
instance combine_sep_gives_weak_embed (Q₁ Q₂ P : A) [h : CombineSepGives Q₁ Q₂ P] :
    CombineSepGives ⌈Q₁ @ᵂ W⌉ ⌈Q₂ @ᵂ W⌉ ⌈P @ᵂ W⌉ where
  combine_sep_gives := (weak_embed_sep W _ _).mpr.trans <|
    (weak_embed_mono W h.combine_sep_gives).trans (weak_embed_persistently_1 W P)

@[rocq_alias dimsum.core.iris.weak_embed.into_and_weak_embed]
instance into_and_weak_embed (P Q₁ Q₂ : A) [h : IntoAnd false P Q₁ Q₂] :
    IntoAnd false ⌈P @ᵂ W⌉ ⌈Q₁ @ᵂ W⌉ ⌈Q₂ @ᵂ W⌉ where
  into_and := (weak_embed_mono W h.into_and).trans (weak_embed_and W _ _).mp

@[rocq_alias dimsum.core.iris.weak_embed.into_sep_weak_embed]
instance into_sep_weak_embed (P Q₁ Q₂ : A) [h : IntoSep P Q₁ Q₂] :
    IntoSep ⌈P @ᵂ W⌉ ⌈Q₁ @ᵂ W⌉ ⌈Q₂ @ᵂ W⌉ where
  into_sep := (weak_embed_mono W h.into_sep).trans (weak_embed_sep W _ _).mp

@[rocq_alias dimsum.core.iris.weak_embed.from_or_weak_embed]
instance from_or_weak_embed (P Q₁ Q₂ : A) [h : FromOr P Q₁ Q₂] :
    FromOr ⌈P @ᵂ W⌉ ⌈Q₁ @ᵂ W⌉ ⌈Q₂ @ᵂ W⌉ where
  from_or := (weak_embed_or W _ _).mpr.trans (weak_embed_mono W h.from_or)

@[rocq_alias dimsum.core.iris.weak_embed.into_or_weak_embed]
instance into_or_weak_embed (P Q₁ Q₂ : A) [h : IntoOr P Q₁ Q₂] :
    IntoOr ⌈P @ᵂ W⌉ ⌈Q₁ @ᵂ W⌉ ⌈Q₂ @ᵂ W⌉ where
  into_or := (weak_embed_mono W h.into_or).trans (weak_embed_or W _ _).mp

@[rocq_alias dimsum.core.iris.weak_embed.from_exist_weak_embed]
instance from_exist_weak_embed {C : Sort _} (P : A) (Φ : C → A) [h : FromExists P Φ] :
    FromExists ⌈P @ᵂ W⌉ (fun x => ⌈Φ x @ᵂ W⌉) where
  from_exists := (weak_embed_exist W C Φ).mpr.trans (weak_embed_mono W h.from_exists)

@[rocq_alias dimsum.core.iris.weak_embed.into_exist_weak_embed]
instance into_exist_weak_embed {C : Sort _} (P : A) (Φ : C → A) [h : IntoExists P Φ] :
    IntoExists ⌈P @ᵂ W⌉ (fun x => ⌈Φ x @ᵂ W⌉) where
  into_exists := (weak_embed_mono W h.into_exists).trans (weak_embed_exist W C Φ).mp

@[rocq_alias dimsum.core.iris.weak_embed.into_weak_embed_weak_embed_false]
instance into_weak_embed_weak_embed_false (P : A) : IntoWeakEmbed false W ⌈P @ᵂ W⌉ P where
  into_weak_embed := .rfl

@[rocq_alias dimsum.core.iris.weak_embed.into_weak_embed_weak_embed_true]
instance into_weak_embed_weak_embed_true (P : A) [BIAffine A] [Persistent P] :
    IntoWeakEmbed true W ⌈P @ᵂ W⌉ P where
  into_weak_embed := intuitionistically_elim.trans (weak_embed_mono W (intuitionistically_intro .rfl))

@[ipm_backtrack, rocq_alias dimsum.core.iris.weak_embed.frame_weak_embed]
instance frame_weak_embed (P Q : A) (Q' : B) (R : A)
    [h : Frame false R P Q] [hm : MakeWeakEmbed W Q Q'] :
    Frame false ⌈R @ᵂ W⌉ ⌈P @ᵂ W⌉ Q' where
  frame := (sep_mono_right hm.make_weak_embed.mpr).trans <|
    (weak_embed_sep W R Q).mpr.trans (weak_embed_mono W h.frame)

@[ipm_backtrack, rocq_alias dimsum.core.iris.weak_embed.frame_weak_embed_true]
instance frame_weak_embed_true (P Q : A) (Q' : B) (R : A)
    [Persistent R] [Affine R] [h : Frame true R P Q] [hm : MakeWeakEmbed W Q Q'] :
    Frame true ⌈R @ᵂ W⌉ ⌈P @ᵂ W⌉ Q' where
  frame := (sep_mono (intuitionistically_elim.trans (weak_embed_mono W
    (intuitionistically_intro .rfl))) hm.make_weak_embed.mpr).trans <|
    (weak_embed_sep W _ _).mpr.trans (weak_embed_mono W h.frame)

@[ipm_backtrack, rocq_alias dimsum.core.iris.weak_embed.frame_pure_weak_embed]
instance frame_pure_weak_embed (P Q : A) (Q' : B) (φ : Prop)
    [Frame false iprop(⌜φ⌝) P Q] [MakeWeakEmbed W Q Q'] :
    Frame false iprop(⌜φ⌝) ⌈P @ᵂ W⌉ Q' where
  frame := (sep_mono_left (weak_embed_pure W φ).mpr).trans
    (frame_weak_embed W P Q Q' iprop(⌜φ⌝)).frame

end instances

@[rocq_alias dimsum.core.iris.weak_embed.modality_weak_embed_mixin]
theorem modality_weak_embed_mixin (W : BiWeakEmbed A B) :
    (∀ p P Q, IntoWeakEmbed p W P Q → □?p P ⊢ ⌈□?p Q @ᵂ W⌉) ∧
    (emp ⊢ ⌈emp @ᵂ W⌉) ∧
    (∀ {P Q}, (P ⊢ Q) → (⌈P @ᵂ W⌉ ⊢ ⌈Q @ᵂ W⌉)) ∧
    (∀ P Q, ⌈P @ᵂ W⌉ ∗ ⌈Q @ᵂ W⌉ ⊢ ⌈P ∗ Q @ᵂ W⌉) ∧
    (∀ P Q, ⌈P @ᵂ W⌉ ∧ ⌈Q @ᵂ W⌉ ⊢ ⌈P ∧ Q @ᵂ W⌉) :=
  ⟨fun _ _ _ h => h.into_weak_embed, (weak_embed_emp W).mpr,
   weak_embed_mono W, fun _ _ => (weak_embed_sep W _ _).mpr,
   fun _ _ => (weak_embed_and W _ _).mpr⟩

section modality
variable {X Y : Type u} [BI X] [BI Y] (W : BiWeakEmbed X Y)

@[rocq_alias dimsum.core.iris.weak_embed.modality_weak_embed]
def modality_weak_embed : Modality X Y where
  M := W.weak_embed
  action p := .transform (IntoWeakEmbed p W)
  spec := fun p => (modality_weak_embed_mixin W).1 p
  emp := (modality_weak_embed_mixin W).2.1
  mono := (modality_weak_embed_mixin W).2.2.1
  sep := (modality_weak_embed_mixin W).2.2.2.1 _ _

@[rocq_alias dimsum.core.iris.weak_embed.from_modal_weak_embed]
instance from_modal_weak_embed io (P : X) :
    FromModal io (modality_weak_embed W) True ⌈P @ᵂ W⌉ ⌈P @ᵂ W⌉ P where
  from_modal _ := .rfl

end modality

/- The two BI carriers can lie at different universe levels. The pin's
`ModalityAction` requires a common level. Apply just the transformation
action of `modality_weak_embed_mixin` to an IPM context across levels. -/
meta section
open Lean Meta Elab Tactic Qq

/-- Match at a fresh depth so unification can solve the pattern variables
without choosing any of the caller's existential witnesses. -/
def matchWeakEmbed {b : Q(Type v)} (bb : Q(BI $b)) (goal : Q($b)) :
    ProofModeM ((u : Level) × (a : Q(Type u)) × (ba : Q(BI $a)) ×
      Q(@BiWeakEmbed $a $b $ba $bb) × Q($a)) := withNewMCtxDepth do
  let u ← mkFreshLevelMVar
  let a ← mkFreshExprMVarQ q(Type u)
  let ba ← mkFreshExprMVarQ q(BI $a)
  let W ← mkFreshExprMVarQ q(@BiWeakEmbed $a $b $ba $bb)
  let P ← mkFreshExprMVarQ q($a)
  unless ← isDefEq goal q(($W).weak_embed $P) do throwIPMError "expected a weak embedding"
  let W ← instantiateMVars W
  if W.isMVar then throwIPMError "specify the weak embedding in the goal"
  return ⟨← instantiateLevelMVars u, ← instantiateMVars a, ← instantiateMVars ba,
    W, ← instantiateMVars P⟩

def weakEmbedAction {a : Q(Type u)} {b : Q(Type v)}
    {ba : Q(BI $a)} {bb : Q(BI $b)} {e}
    (W : Q(BiWeakEmbed $a $b)) (Δ : @Hyps v b bb e) :
    ProofModeM ((x : Q($a)) × Hyps ba x × Q($e ⊢ ($W).weak_embed $x)) :=
  match Δ with
  | .emp _ => return ⟨_, .mkEmp ba, q((modality_weak_embed_mixin $W).2.1)⟩
  | .hyp _ name ivar p P _ => do
    -- Protect witnesses in the hypothesis as well. Only obligations created
    -- by this search should be registered as new proof-mode goals.
    let result ← withNewMCtxDepth do
      let Q ← mkFreshExprMVarQ q($a)
      let .some (h, _) ← ProofMode.trySynthInstanceQ q(IntoWeakEmbed $p $W $P $Q)
        | throwIPMError "cannot transform {name} : {P} through {W}"
      abstractMVars h
    let (goals, _, h) ← openAbstractMVarsResult result
    for m in goals do addMVarGoal m.mvarId!
    let ty ← whnf (← inferType h)
    let_expr IntoWeakEmbed _ _ _ _ _ _ _ Q := ty
      | throwIPMError "unexpected embedding instance {ty}"
    have Q : Q($a) := Q
    have h : Q(IntoWeakEmbed $p $W $P $Q) := h
    return ⟨_, .mkHyp ba name ivar p Q, q((modality_weak_embed_mixin $W).1 $p $P $Q $h)⟩
  | .sep _ _ _ _ l r => do
    let ⟨x,l',hl⟩ ← weakEmbedAction W l
    let ⟨y,r',hr⟩ ← weakEmbedAction W r
    return ⟨_, .mkSep l' r',
      q((sep_mono $hl $hr).trans ((modality_weak_embed_mixin $W).2.2.2.1 $x $y))⟩

/-- Introduce a weak embedding across BI universes. The goal must determine the
embedding. Each hypothesis needs an `IntoWeakEmbed` instance and retains its
name and persistence. Use stock `imodintro` for a common BI universe. -/
scoped elab "imodintro " "@ᵂ" : tactic => do
  ProofModeM.runTactic `imodintro fun g {bi, hyps, goal, ..} => do
    let ⟨_,_,_,W,P⟩ ← matchWeakEmbed bi goal
    let ⟨_,Δ,h⟩ ← weakEmbedAction W hyps
    let hp ← addBIGoal Δ P
    g.assign q(Entails.trans $h ((modality_weak_embed_mixin $W).2.2.1 $hp))
end

/-! ## Basic updates (343–432) -/

section updates
variable (W : BiWeakEmbed A B) [BIUpdate B]

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_bupd_ne]
instance weak_embed_bupd_ne : OFE.NonExpansive W.weak_embed_bupd where
  ne := fun ⦃_ _ _⦄ h => BI.wand_ne.ne .rfl (BIUpdate.bupd_ne.ne (BI.sep_ne.ne .rfl h))

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_bupd_proper]
theorem weak_embed_bupd_proper {P Q : B} (h : P = Q) :
    (|==>⌈W⌉ P) = (|==>⌈W⌉ Q) :=
  congrArg W.weak_embed_bupd h

@[rw_mono_rule, rocq_alias dimsum.core.iris.weak_embed.weak_embed_bupd_mono']
theorem weak_embed_bupd_mono' {P Q : B} (h : P ⊢ Q) :
    (|==>⌈W⌉ P) ⊢ |==>⌈W⌉ Q :=
  wand_mono_right (BIUpdate.mono (sep_mono_right h))

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_bupd_mono_flip]
theorem weak_embed_bupd_mono_flip {P Q : B} (h : Q ⊢ P) :
    (|==>⌈W⌉ Q) ⊢ |==>⌈W⌉ P :=
  weak_embed_bupd_mono' W h

@[rocq_alias dimsum.core.iris.weak_embed.from_pure_weak_embed_bupd]
instance from_pure_weak_embed_bupd a (P : B) io (φ : Prop) [h : FromPure a P io φ] :
    FromPure a (|==>⌈W⌉ P) io φ where
  from_pure := h.from_pure.trans (wand_intro_left BIUpdate.intro)

@[rocq_alias dimsum.core.iris.weak_embed.from_modal_weak_embed_bupd]
instance from_modal_weak_embed_bupd io (P : B) :
    FromModal io modality_id True (|==>⌈W⌉ P) (|==>⌈W⌉ P) P where
  from_modal _ := wand_intro_left BIUpdate.intro

@[rocq_alias dimsum.core.iris.weak_embed.elim_modal_weak_embed_bupd]
instance elim_modal_weak_embed_bupd p io (P Q : B) :
    ElimModal True p io false (|==>⌈W⌉ P) P (|==>⌈W⌉ Q) (|==>⌈W⌉ Q) where
  elim_modal _ := by
    refine (sep_mono_left intuitionisticallyIf_elim).trans ?_
    unfold weak_embed_bupd
    iintro ⟨h₁,h₂⟩ htok
    imod h₁ $$ htok with ⟨htok,hp⟩
    iapply h₂ $$ hp htok

@[rocq_alias dimsum.core.iris.weak_embed.elim_modal_weak_embed_bupd_bupd]
instance elim_modal_weak_embed_bupd_bupd [BIUpdate A] [BiWeakEmbedBUpd W]
    p io (P : A) (Q : B) :
    ElimModal True p io false ⌈|==> P @ᵂ W⌉ ⌈P @ᵂ W⌉ (|==>⌈W⌉ Q) (|==>⌈W⌉ Q) where
  elim_modal _ := by
    refine (sep_mono_left intuitionisticallyIf_elim).trans ?_
    iintro ⟨h₁,h₂⟩
    imod weak_embed_bupd_bupd (W := W) P $$ h₁ with hp
    iapply h₂ $$ hp

@[ipm_backtrack, rocq_alias dimsum.core.iris.weak_embed.frame_weak_embed_bupd]
instance frame_weak_embed_bupd p (R P Q : B) [h : Frame p R P Q] :
    Frame p R (|==>⌈W⌉ P) (|==>⌈W⌉ Q) where
  frame := by
    refine Entails.trans ?_ (weak_embed_bupd_mono' W h.frame)
    unfold weak_embed_bupd
    iintro ⟨hr,hq⟩ htok
    imod hq $$ htok with ⟨htok,hq⟩
    imodintro
    iframe

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_bupd_elim]
theorem weak_embed_bupd_elim (P : B) :
    ⊢ ⌈{W}⌉ -∗ (|==>⌈W⌉ (⌈{W}⌉ -∗ |==> P)) ==∗ P := by
  unfold weak_embed_bupd
  iintro htok hw
  imod hw $$ htok with ⟨htok,hp⟩
  iapply hp $$ htok

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_bupd_intro]
theorem weak_embed_bupd_intro (P : B) :
    (⌈{W}⌉ -∗ |==> (⌈{W}⌉ ∗ P)) ⊢ |==>⌈W⌉ P := by
  unfold weak_embed_bupd
  exact .rfl

open Iris.Std.PartialMap

@[rocq_alias dimsum.core.iris.weak_embed.big_sepL_impl_weak_bupd_frame]
theorem big_sepL_impl_weak_bupd_frame {V : Type _}
    (Φ Φ' : Nat → V → B) (l : List V) (P : B) :
    ⊢ ([∗list] k ↦ v ∈ l, Φ k v) -∗
      □ (∀ (k : Nat) v, ⌜l[k]? = some v⌝ → P -∗ Φ k v ==∗⌈W⌉ P ∗ Φ' k v) -∗
      P ==∗⌈W⌉ ([∗list] k ↦ v ∈ l, Φ' k v) ∗ P := by
  iintro hm #himpl hp
  iapply weak_embed_bupd_intro W
  iintro htok
  imod big_sepL_impl_bupd_frame Φ Φ' l iprop(P ∗ ⌈{W}⌉) $$ hm [] [$hp $htok] with ⟨hm,hp,htok⟩
  · iintro !> %k %v %hv ⟨hp,htok⟩ hv'
    iapply weak_embed_bupd_elim W $$ htok
    imod himpl $$ %k %v %hv hp hv' with ⟨hp,hv'⟩
    iframe hp hv'
    imodintro
    iintro htok
    imodintro
    iexact htok
  imodintro
  iframe

@[rocq_alias dimsum.core.iris.weak_embed.big_sepM_impl_weak_bupd_frame]
theorem big_sepM_impl_weak_bupd_frame {K V : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K]
    (Φ Φ' : K → V → B) (m : M V) (P : B) :
    ⊢ ([∗map] k ↦ v ∈ m, Φ k v) -∗
      □ (∀ k v, ⌜m !! k = some v⌝ → P -∗ Φ k v ==∗⌈W⌉ P ∗ Φ' k v) -∗
      P ==∗⌈W⌉ ([∗map] k ↦ v ∈ m, Φ' k v) ∗ P := by
  iintro hm #himpl hp
  iapply weak_embed_bupd_intro W
  iintro htok
  imod big_sepM_impl_bupd_frame Φ Φ' m iprop(P ∗ ⌈{W}⌉) $$ hm [] [$hp $htok] with ⟨hm,hp,htok⟩
  · iintro !> %k %v %hv ⟨hp,htok⟩ hv'
    iapply weak_embed_bupd_elim W $$ htok
    imod himpl $$ %k %v %hv hp hv' with ⟨hp,hv'⟩
    iframe hp hv'
    imodintro
    iintro htok
    imodintro
    iexact htok
  imodintro
  iframe

end updates

/-! ## Identity and composite embeddings (434–490) -/

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_id_embed]
def weak_embed_id_embed : WeakEmbed A A where
  weak_embed := id
  weak_embed_tok := emp

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_id_mixin]
theorem weak_embed_id_mixin (X : Type _) [BI X] :
    BiWeakEmbedMixin X X weak_embed_id_embed where
  bi_weak_embed_mixin_ne := ⟨fun ⦃_ _ _⦄ h => h⟩
  bi_weak_embed_mixin_mono := id
  bi_weak_embed_mixin_emp := .rfl
  bi_weak_embed_mixin_True := .rfl
  bi_weak_embed_mixin_and_2 _ _ := .rfl
  bi_weak_embed_mixin_exist_1 _ _ h := sExists_elim h
  bi_weak_embed_mixin_sep _ _ := .rfl
  bi_weak_embed_mixin_persistently_1 _ := .rfl

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_id]
def weak_embed_id : BiWeakEmbed A A :=
  ⟨weak_embed_id_embed, weak_embed_id_mixin A⟩

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_id_bupd]
instance weak_embed_id_bupd [BIUpdate A] : BiWeakEmbedBUpd (weak_embed_id (A := A)) where
  weak_embed_bupd_bupd P := by
    unfold weak_embed_bupd
    change ⊢ (|==> P) -∗ emp ==∗ emp ∗ P
    iintro hp he
    imod hp
    imodintro
    iframe

section compose
variable {C : Type _} [BI C] (W₁ : BiWeakEmbed A B) (W₂ : BiWeakEmbed B C)

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_embed_embed]
def weak_embed_embed_embed : WeakEmbed A C where
  weak_embed P := ⌈⌈P @ᵂ W₁⌉ @ᵂ W₂⌉
  weak_embed_tok := iprop(⌈⌈{W₁}⌉ @ᵂ W₂⌉ ∗ ⌈{W₂}⌉)

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_embed_mixin]
theorem weak_embed_embed_mixin :
    BiWeakEmbedMixin A C (weak_embed_embed_embed W₁ W₂) where
  bi_weak_embed_mixin_ne := ⟨fun ⦃_ _ _⦄ h =>
    (weak_embed_ne W₂).ne ((weak_embed_ne W₁).ne h)⟩
  bi_weak_embed_mixin_mono h := weak_embed_mono W₂ (weak_embed_mono W₁ h)
  bi_weak_embed_mixin_emp := by
    change ⌈⌈emp @ᵂ W₁⌉ @ᵂ W₂⌉ ⊣⊢ emp
    rw [(weak_embed_emp W₁).to_eq]
    exact weak_embed_emp W₂
  bi_weak_embed_mixin_True :=
    (weak_embed_True W₂).trans (weak_embed_mono W₂ (weak_embed_True W₁))
  bi_weak_embed_mixin_and_2 P Q :=
    (weak_embed_and_2 W₂ _ _).trans (weak_embed_mono W₂ (weak_embed_and_2 W₁ P Q))
  bi_weak_embed_mixin_exist_1 := by
    apply BiWeakEmbedMixin.exist_of_witness
    intro X Φ
    exact (weak_embed_mono W₂ (weak_embed_exist W₁ X Φ).mp).trans
      (weak_embed_exist W₂ X (fun x => ⌈Φ x @ᵂ W₁⌉)).mp
  bi_weak_embed_mixin_sep P Q := by
    change ⌈⌈P ∗ Q @ᵂ W₁⌉ @ᵂ W₂⌉ ⊣⊢ _
    rw [(weak_embed_sep W₁ P Q).to_eq]
    exact weak_embed_sep W₂ _ _
  bi_weak_embed_mixin_persistently_1 P :=
    (weak_embed_mono W₂ (weak_embed_persistently_1 W₁ P)).trans (weak_embed_persistently_1 W₂ _)

@[rocq_alias dimsum.core.iris.weak_embed.weak_embed_embed]
def weak_embed_embed : BiWeakEmbed A C :=
  ⟨weak_embed_embed_embed W₁ W₂, weak_embed_embed_mixin W₁ W₂⟩

end compose

-- The source aborts the update instance for composition.
attribute [irreducible] WeakEmbed.weak_embed_bupd

end DimSum
