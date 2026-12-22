/-
DimSum, dimsum/spec.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
public import DimSum.Binders
public import DimSum.ITree.Upstream
public import DimSum.ITree.Adapter.Shallow
import DimSum.Axioms

/-! The small specification language and its semantics in interaction trees. -/

@[expose] public section

namespace DimSum

open Coinductive Coalgebra

attribute [rocq_alias dimsum.core.spec.void] void

universe e b r t u v
variable {EV : TypeEvent.{e}} {S : TypeBelowState.{b}} {R : Type r} {T : Type t} {U : Type u}
  {A : Type v}

@[rocq_alias dimsum.core.spec.specF]
inductive specF (EV : Type e) (S : Type b) (R : Type r) (A : Type v) where
  | SRetF (r : R)
  | STauF (t : A)
  | SVisF (e : EV) (t : A)
  | SAllF {X : Type} (k : X → A)
  | SExistF {X : Type} (k : X → A)
  | SGetF (k : S → A)
  | SPutF (s : S) (t : A)

attribute [rocq_alias dimsum.core.spec.SRetF] specF.SRetF
attribute [rocq_alias dimsum.core.spec.STauF] specF.STauF
attribute [rocq_alias dimsum.core.spec.SVisF] specF.SVisF
attribute [rocq_alias dimsum.core.spec.SAllF] specF.SAllF
attribute [rocq_alias dimsum.core.spec.SExistF] specF.SExistF
attribute [rocq_alias dimsum.core.spec.SGetF] specF.SGetF
attribute [rocq_alias dimsum.core.spec.SPutF] specF.SPutF
export specF (SRetF STauF SVisF SAllF SExistF SGetF SPutF)

namespace Spec

inductive Tag (EV : Type e) (S : Type b) (R : Type r) : Type (max (b+1) e r) where
  | ret (r : R)
  | tau
  | vis (e : EV)
  | all (X : Type)
  | ex (X : Type)
  | get
  | put (s : S)

def poly (EV : Type e) (S : Type b) (R : Type r) : PFunctor.{max (b+1) e r} :=
  ⟨Tag EV S R, fun
    | .ret _ => PEmpty
    | .tau | .vis _ | .put _ => PUnit
    | .all X | .ex X => ULift.{max (b+1) e r} X
    | .get => ULift.{max (b+1) e r} S⟩

def pack : specF EV S R A → Layer (poly EV S R) A
  | SRetF x => ⟨.ret x,nofun⟩
  | STauF t => ⟨.tau,fun _ => t⟩
  | SVisF e t => ⟨.vis e,fun _ => t⟩
  | SAllF k => ⟨.all _,fun x => k x.down⟩
  | SExistF k => ⟨.ex _,fun x => k x.down⟩
  | SGetF k => ⟨.get,fun x => k x.down⟩
  | SPutF s t => ⟨.put s,fun _ => t⟩

def unpack : Layer (poly EV S R) A → specF EV S R A
  | ⟨.ret r,_⟩ => SRetF r
  | ⟨.tau,k⟩ => STauF (k .unit)
  | ⟨.vis e,k⟩ => SVisF e (k .unit)
  | ⟨.all X,k⟩ => SAllF (X := X) (fun x => k (.up x))
  | ⟨.ex X,k⟩ => SExistF (X := X) (fun x => k (.up x))
  | ⟨.get,k⟩ => SGetF (fun x => k (.up x))
  | ⟨.put s,k⟩ => SPutF s (k .unit)

theorem unpack_pack (l : specF EV S R A) : unpack (pack l) = l := by
  cases l <;> rfl

theorem pack_unpack (l : Layer (poly EV S R) A) : pack (unpack l) = l := by
  rcases l with ⟨i,k⟩
  cases i with
  | ret => simp only [pack,unpack]; congr; funext x; nomatch x
  | _ => rfl

end Spec

@[rocq_alias dimsum.core.spec.spec]
abbrev spec (EV : Type e) (S : Type b) (R : Type r) := Tree (Spec.poly EV S R)

@[rocq_alias dimsum.core.spec.sgo]
def sgo (l : specF EV S R (spec EV S R)) : spec EV S R := node (Spec.pack l)
@[rocq_alias dimsum.core.spec.sobserve]
def sobserve (t : spec EV S R) : specF EV S R (spec EV S R) := Spec.unpack (out t)

variable (EV S R) in
@[rocq_alias dimsum.core.spec.spec_inhabited]
instance spec_inhabited : Inhabited (spec EV S R) := ⟨sgo (SAllF (X := void) nofun)⟩

@[rocq_alias dimsum.core.spec.spec']
abbrev spec' (EV : Type e) (S : Type b) (R : Type r) := specF EV S R (spec EV S R)

theorem sobserve_sgo (p : spec' EV S R) : sobserve (sgo p) = p := by
  rw [sobserve,sgo,out_node,Spec.unpack_pack]

theorem sgo_sobserve (t : spec EV S R) : sgo (sobserve t) = t := by
  rw [sgo,sobserve,Spec.pack_unpack,node_out]

@[rocq_alias dimsum.core.spec.SRet]
abbrev SRet (r : R) : spec EV S R := sgo (SRetF r)
@[rocq_alias dimsum.core.spec.STau]
abbrev STau (t : spec EV S R) : spec EV S R := sgo (STauF t)
@[rocq_alias dimsum.core.spec.SVis]
abbrev SVis (e : EV) (t : spec EV S R) : spec EV S R := sgo (SVisF e t)
@[rocq_alias dimsum.core.spec.SAll]
abbrev SAll {X : Type} (k : X → spec EV S R) : spec EV S R := sgo (SAllF k)
@[rocq_alias dimsum.core.spec.SExist]
abbrev SExist {X : Type} (k : X → spec EV S R) : spec EV S R := sgo (SExistF k)
@[rocq_alias dimsum.core.spec.SGet]
abbrev SGet (k : S → spec EV S R) : spec EV S R := sgo (SGetF k)
@[rocq_alias dimsum.core.spec.SPut]
abbrev SPut (s : S) (t : spec EV S R) : spec EV S R := sgo (SPutF s t)

def specF.map (f : A → T) : specF EV S R A → specF EV S R T
  | SRetF r => SRetF r
  | STauF t => STauF (f t)
  | SVisF e t => SVisF e (f t)
  | SAllF k => SAllF (fun x => f (k x))
  | SExistF k => SExistF (fun x => f (k x))
  | SGetF k => SGetF (fun x => f (k x))
  | SPutF s t => SPutF s (f t)

namespace Spec

theorem pack_map (f : A → T) (l : specF EV S R A) :
    (pack l).map f = pack (l.map f) := by
  cases l with
  | SRetF => simp only [pack,Layer.map,specF.map]; congr; funext x; nomatch x
  | _ => rfl

def coiter (f : A → specF EV S R A) (x : A) : spec EV S R :=
  Coalgebra.corec (fun a => pack (f a)) x

theorem coiter_eq (f : A → specF EV S R A) (x : A) :
    coiter f x = sgo ((f x).map (coiter f)) := by
  unfold coiter
  rw [Coalgebra.corec_eq _ x,pack_map]
  rfl

theorem specCases {motive : spec EV S R → Prop} (t : spec EV S R)
    (ret : ∀ r, motive (SRet r))
    (tau : ∀ x, motive (STau x))
    (vis : ∀ e x, motive (SVis e x))
    (all : ∀ {X : Type} (k : X → _), motive (SAll k))
    (ex : ∀ {X : Type} (k : X → _), motive (SExist k))
    (get : ∀ k, motive (SGet k))
    (put : ∀ s x, motive (SPut s x)) : motive t := by
  rw [← sgo_sobserve t]
  cases sobserve t with
  | SRetF => exact ret _
  | STauF => exact tau _
  | SVisF => exact vis _ _
  | SAllF => exact all _
  | SExistF => exact ex _
  | SGetF => exact get _
  | SPutF => exact put _ _

inductive Step (C : spec EV S R → spec EV S R → Prop) : spec EV S R → spec EV S R → Prop where
  | ret (r : R) : Step C (SRet r) (SRet r)
  | tau {x y} (h : C x y) : Step C (STau x) (STau y)
  | vis {e : EV} {x y} (h : C x y) : Step C (SVis e x) (SVis e y)
  | all {X : Type} {k l : X → spec EV S R} (h : ∀ a, C (k a) (l a)) : Step C (SAll k) (SAll l)
  | ex {X : Type} {k l : X → spec EV S R} (h : ∀ a, C (k a) (l a)) : Step C (SExist k) (SExist l)
  | get {k l : S → spec EV S R} (h : ∀ a, C (k a) (l a)) : Step C (SGet k) (SGet l)
  | put {s : S} {x y} (h : C x y) : Step C (SPut s x) (SPut s y)

theorem coind_eq (C : spec EV S R → spec EV S R → Prop)
    (h : ∀ x y, C x y → Step (fun x y => C x y ∨ x = y) x y ∨ x = y)
    {x y} (hr : C x y) : x = y := by
  refine Coalgebra.coinduction (fun a b => C a b ∨ a = b) ?_ (.inl hr)
  intro t u ht
  have hs : Step (fun a b => C a b ∨ a = b) t u := by
    rcases ht.elim (h _ _) Or.inr with hs|rfl
    · exact hs
    cases t using specCases with
    | ret => exact .ret _
    | tau => exact .tau (.inr rfl)
    | vis => exact .vis (.inr rfl)
    | all => exact .all fun _ => .inr rfl
    | ex => exact .ex fun _ => .inr rfl
    | get => exact .get fun _ => .inr rfl
    | put => exact .put (.inr rfl)
  cases hs with
  | ret r => exact ⟨.ret r,nofun,nofun,rfl,rfl,nofun⟩
  | @tau x y h => exact ⟨.tau,fun _ => x,fun _ => y,rfl,rfl,fun _ => h⟩
  | @vis e x y h => exact ⟨.vis e,fun _ => x,fun _ => y,rfl,rfl,fun _ => h⟩
  | @all X k l h => exact ⟨.all X,fun i => k i.down,fun i => l i.down,rfl,rfl,fun _ => h _⟩
  | @ex X k l h => exact ⟨.ex X,fun i => k i.down,fun i => l i.down,rfl,rfl,fun _ => h _⟩
  | @get k l h => exact ⟨.get,fun i => k i.down,fun i => l i.down,rfl,rfl,fun _ => h _⟩
  | @put s x y h => exact ⟨.put s,fun _ => x,fun _ => y,rfl,rfl,fun _ => h⟩

end Spec

namespace Spec

def substStep (f : R → spec EV S T) : spec EV S R ⊕ spec EV S T →
    specF EV S T (spec EV S R ⊕ spec EV S T)
  | .inl t => match sobserve t with
    | SRetF x => (sobserve (f x)).map .inr
    | STauF t => STauF (.inl t)
    | SVisF e t => SVisF e (.inl t)
    | SAllF k => SAllF (fun x => .inl (k x))
    | SExistF k => SExistF (fun x => .inl (k x))
    | SGetF k => SGetF (fun x => .inl (k x))
    | SPutF s t => SPutF s (.inl t)
  | .inr t => (sobserve t).map .inr

theorem substStep_right (f : R → spec EV S T) (t : spec EV S T) :
    coiter (substStep f) (.inr t) = t := by
  refine coind_eq (fun a b => a = coiter (substStep f) (.inr b)) ?_ rfl
  rintro _ t rfl
  rw [coiter_eq,← sgo_sobserve t]
  cases sobserve t with
  | SRetF => simp only [substStep,sobserve_sgo,specF.map]; exact .inl (.ret _)
  | STauF =>
    simp only [substStep,sobserve_sgo,specF.map]
    exact .inl (.tau (.inl rfl))
  | SVisF =>
    simp only [substStep,sobserve_sgo,specF.map]
    exact .inl (.vis (.inl rfl))
  | SAllF =>
    simp only [substStep,sobserve_sgo,specF.map]
    exact .inl (.all (fun _ => .inl rfl))
  | SExistF =>
    simp only [substStep,sobserve_sgo,specF.map]
    exact .inl (.ex (fun _ => .inl rfl))
  | SGetF =>
    simp only [substStep,sobserve_sgo,specF.map]
    exact .inl (.get (fun _ => .inl rfl))
  | SPutF =>
    simp only [substStep,sobserve_sgo,specF.map]
    exact .inl (.put (.inl rfl))

@[rocq_alias dimsum.core.spec.Spec.subst]
def subst (f : R → spec EV S T) (t : spec EV S R) : spec EV S T :=
  coiter (substStep f) (.inl t)

@[rocq_alias dimsum.core.spec.Spec.bind]
def bind (t : spec EV S R) (f : R → spec EV S T) : spec EV S T := subst f t

@[rocq_alias dimsum.core.spec.Spec.cat]
def cat (k : R → spec EV S T) (h : T → spec EV S U) (x : R) : spec EV S U := bind (k x) h

def bindBody (f : R → spec EV S T) : spec' EV S R → spec EV S T
  | SRetF x => f x
  | STauF t => STau (bind t f)
  | SVisF e t => SVis e (bind t f)
  | SAllF k => SAll (fun x => bind (k x) f)
  | SExistF k => SExist (fun x => bind (k x) f)
  | SGetF k => SGet (fun x => bind (k x) f)
  | SPutF s t => SPut s (bind t f)

theorem bind_eq (t : spec EV S R) (f : R → spec EV S T) :
    bind t f = bindBody f (sobserve t) := by
  rw [bind,subst,coiter_eq,substStep]
  cases sobserve t with
  | SRetF x =>
    rw [bindBody]
    conv => rhs; rw [← substStep_right f (f x),coiter_eq]
    rfl
  | _ => rfl

variable {I : Type u}

@[rocq_alias dimsum.core.spec.Spec.on_left]
abbrev on_left (f : I → spec EV S R) : I ⊕ R → spec EV S R
  | .inl i => f i
  | .inr r => SRet r

def iterStep (step : I → spec EV S (I ⊕ R)) (t : spec EV S (I ⊕ R)) :
    specF EV S R (spec EV S (I ⊕ R)) :=
  match sobserve t with
  | SRetF (.inl i) => STauF (step i)
  | SRetF (.inr r) => SRetF r
  | STauF t => STauF t
  | SVisF e t => SVisF e t
  | SAllF k => SAllF k
  | SExistF k => SExistF k
  | SGetF k => SGetF k
  | SPutF s t => SPutF s t

@[rocq_alias dimsum.core.spec.Spec.iter]
def iter (step : I → spec EV S (I ⊕ R)) (i : I) : spec EV S R :=
  coiter (iterStep step) (step i)

abbrev onLeft (f : I → spec EV S R) := on_left fun i => STau (f i)

theorem iterStep_bind (step : I → spec EV S (I ⊕ R)) (t : spec EV S (I ⊕ R)) :
    coiter (iterStep step) t = bind t (onLeft (iter step)) := by
  refine coind_eq (fun a b => ∃ t, a = coiter (iterStep step) t ∧
    b = bind t (onLeft (iter step))) ?_ ⟨t,rfl,rfl⟩
  rintro _ _ ⟨t,rfl,rfl⟩
  rw [coiter_eq,bind_eq,iterStep]
  cases sobserve t with
  | SRetF x => cases x <;> exact .inr rfl
  | STauF =>
    simp only [specF.map,bindBody]
    exact .inl (.tau (.inl ⟨_,rfl,rfl⟩))
  | SVisF =>
    simp only [specF.map,bindBody]
    exact .inl (.vis (.inl ⟨_,rfl,rfl⟩))
  | SAllF =>
    simp only [specF.map,bindBody]
    exact .inl (.all (fun _ => .inl ⟨_,rfl,rfl⟩))
  | SExistF =>
    simp only [specF.map,bindBody]
    exact .inl (.ex (fun _ => .inl ⟨_,rfl,rfl⟩))
  | SGetF =>
    simp only [specF.map,bindBody]
    exact .inl (.get (fun _ => .inl ⟨_,rfl,rfl⟩))
  | SPutF =>
    simp only [specF.map,bindBody]
    exact .inl (.put (.inl ⟨_,rfl,rfl⟩))

@[rocq_alias dimsum.core.spec.Spec.map]
def map (f : R → T) (t : spec EV S R) : spec EV S T := bind t (fun x => SRet (f x))

@[rocq_alias dimsum.core.spec.Spec.ignore]
def ignore (t : spec EV S R) : spec EV S Unit := map (fun _ => ()) t

@[rocq_alias dimsum.core.spec.Spec.spin]
def spin : spec EV S R := coiter (fun x => STauF x) ()

@[rocq_alias dimsum.core.spec.Spec.forever]
def forever (t : spec EV S R) : spec EV S T :=
  iter (fun _ : Unit => map (fun _ => .inl ()) t) ()

end Spec

namespace Spec

theorem bind_bind_eq (t : spec EV S R) (f : R → spec EV S T) (g : T → spec EV S U) :
    bind (bind t f) g = bind t (fun x => bind (f x) g) := by
  refine coind_eq (fun x y => ∃ t, x = bind (bind t f) g ∧
    y = bind t (fun x => bind (f x) g)) ?_ ⟨t,rfl,rfl⟩
  rintro _ _ ⟨t,rfl,rfl⟩
  rw [bind_eq t f,bind_eq t]
  cases sobserve t with
  | SRetF => exact .inr rfl
  | STauF =>
    rw [bindBody,bind_eq,sobserve_sgo,bindBody,bindBody]
    exact .inl (.tau (.inl ⟨_,rfl,rfl⟩))
  | SVisF =>
    rw [bindBody,bind_eq,sobserve_sgo,bindBody,bindBody]
    exact .inl (.vis (.inl ⟨_,rfl,rfl⟩))
  | SAllF =>
    rw [bindBody,bind_eq,sobserve_sgo,bindBody,bindBody]
    exact .inl (.all (fun _ => .inl ⟨_,rfl,rfl⟩))
  | SExistF =>
    rw [bindBody,bind_eq,sobserve_sgo,bindBody,bindBody]
    exact .inl (.ex (fun _ => .inl ⟨_,rfl,rfl⟩))
  | SGetF =>
    rw [bindBody,bind_eq,sobserve_sgo,bindBody,bindBody]
    exact .inl (.get (fun _ => .inl ⟨_,rfl,rfl⟩))
  | SPutF =>
    rw [bindBody,bind_eq,sobserve_sgo,bindBody,bindBody]
    exact .inl (.put (.inl ⟨_,rfl,rfl⟩))

theorem bind_ret_eq (x : R) (f : R → spec EV S T) : bind (SRet x) f = f x := by
  rw [bind_eq,sobserve_sgo]
  rfl

theorem iter_eq {I : Type t} (step : I → spec EV S (I ⊕ R)) (i : I) :
    iter step i = bind (step i) (onLeft (iter step)) := iterStep_bind _ _

theorem forever_eq (t : spec EV S R) :
    forever (T := T) t = bind t (fun _ => STau (forever t)) := by
  conv => lhs; rw [forever,iter_eq,map,bind_bind_eq]
  simp only [bind_ret_eq]
  rfl

theorem spin_eq : spin (EV := EV) (S := S) (R := R) = STau spin := by
  conv => lhs; rw [spin,coiter_eq]
  rfl

instance : Monad (spec EV S) where
  pure := SRet
  bind := bind
  map := map

end Spec

@[rocq_alias dimsum.core.spec.TRet]
def TRet (x : R) : spec EV S R := SRet x

@[rocq_alias dimsum.core.spec.TVis]
def TVis (e : EV) : spec EV S Unit := SVis e (SRet ())

@[rocq_alias dimsum.core.spec.TAll]
def TAll (X : Type) : spec EV S X := SAll SRet

@[rocq_alias dimsum.core.spec.TExist]
def TExist (X : Type) : spec EV S X := SExist SRet

@[rocq_alias dimsum.core.spec.TGet]
def TGet : spec EV S S := SGet SRet

@[rocq_alias dimsum.core.spec.TPut]
def TPut (s : S) : spec EV S Unit := SPut s (SRet ())

@[rocq_alias dimsum.core.spec.TUb]
def TUb : spec EV S R := SAll (X := void) nofun

@[rocq_alias dimsum.core.spec.TNb]
def TNb : spec EV S R := SExist (X := void) nofun

@[rocq_alias dimsum.core.spec.TAssume]
def TAssume (P : Prop) : spec EV S Unit := SAll (X := PLift P) (fun _ => SRet ())

@[rocq_alias dimsum.core.spec.TAssert]
def TAssert (P : Prop) : spec EV S Unit := SExist (X := PLift P) (fun _ => SRet ())

@[rocq_alias dimsum.core.spec.TAssumeOpt]
def TAssumeOpt : Option A → spec EV S A
  | some x => SRet x
  | none => TUb

@[rocq_alias dimsum.core.spec.TAssertOpt]
def TAssertOpt : Option A → spec EV S A
  | some x => SRet x
  | none => TNb

@[rocq_alias dimsum.core.spec.TReceive]
def TReceive {X : Type} (e : X → EV) : spec EV S X :=
  Spec.bind (TExist X) (fun x => Spec.bind (TVis (e x)) (fun _ => TRet x))

namespace SpecNotations
-- At the pin, ≫= takes its continuation first in each language.
scoped notation:55 k:56 " ≫= " t:55 => Spec.bind t k
scoped notation:15 t:16 " ;; " u:0 => Spec.bind t (fun _ => u)

open Lean

scoped macro "∀ₛ " xs:choiceBinder+ ", " t:term : term => do
  expandChoices (← `(Spec.bind (TAll _))) xs t
scoped macro "∃ₛ " xs:choiceBinder+ ", " t:term : term => do
  expandChoices (← `(Spec.bind (TExist _))) xs t

scoped macro "∀ₛ " xs:binderIdent+ " : " X:term ", " t:term : term => do
  return ⟨← expandExplicitBindersAux (← `(Spec.bind (TAll _))) (xs.map (·.raw)) (some X) t⟩
scoped macro "∃ₛ " xs:binderIdent+ " : " X:term ", " t:term : term => do
  return ⟨← expandExplicitBindersAux (← `(Spec.bind (TExist _))) (xs.map (·.raw)) (some X) t⟩
end SpecNotations

open SpecNotations

@[rocq_alias dimsum.core.spec.test1]
def test1 : spec Nat Nat Nat := do
  let (a,b) ← TRet (1,2)
  let x ← TRet 3
  let _ ← TRet (3+x)
  TVis x
  ∀ₛ (x : Bool) y, ∃ₛ z, do
    if x then
      let x ← TRet 3
      TAssert (x = 2)
      TUb
    else if x then
      let x ← TRet 3
      TAssume (x = 2)
      TNb
    else
      let x ← TAssumeOpt (some 1)
      let _ ← TAssertOpt (some x)
      let s ← TGet
      TPut (s + z + 1)
      let _ ← (SRet 3 ;; SRet 3)
      SRet (a - y + b)

@[rocq_alias dimsum.core.spec.sobserving]
structure sobserving (rel : spec' EV S R → spec' EV S T → Prop)
    (t₁ : spec EV S R) (t₂ : spec EV S T) : Prop where
  sobserving_intros ::
  sobserving_observe : rel (sobserve t₁) (sobserve t₂)

attribute [rocq_alias dimsum.core.spec.sobserving_intros] sobserving.sobserving_intros
attribute [rocq_alias dimsum.core.spec.sobserving_observe] sobserving.sobserving_observe
export sobserving (sobserving_intros sobserving_observe)

section observing_relations

variable (rel : spec' EV S R → spec' EV S R → Prop)

@[rocq_alias dimsum.core.spec.sobserving_observe_]
theorem sobserving_observe_ {x y} (h : sobserving rel x y) : rel (sobserve x) (sobserve y) :=
  h.sobserving_observe

@[rocq_alias dimsum.core.spec.sobserving_sgo]
theorem sobserving_sgo {p q} (h : rel p q) : sobserving rel (sgo p) (sgo q) := by
  constructor
  rwa [sobserve_sgo,sobserve_sgo]

@[rocq_alias dimsum.core.spec.monotonic_sobserving]
theorem monotonic_sobserving (rel' : spec' EV S R → spec' EV S R → Prop)
    (hm : ∀ p q, rel p q → rel' p q) {x y} (h : sobserving rel x y) : sobserving rel' x y :=
  ⟨hm _ _ (sobserving_observe_ rel h)⟩

@[rocq_alias dimsum.core.spec.Equivalence_sobserving]
theorem Equivalence_sobserving (h : Equivalence rel) : Equivalence (sobserving rel) :=
  ⟨fun _ => ⟨h.refl _⟩,fun a => ⟨h.symm a.1⟩,fun a b => ⟨h.trans a.1 b.1⟩⟩

end observing_relations

open ITree (itree observing eqit eqit_refl eqit_inv eqitView)
open scoped ITree

@[rocq_alias dimsum.core.spec.specE]
inductive specE.{i,j,k} (EV : Type i) (S : Type j) : Type (max (j+1) k) → Type (max i (j+2) (k+1)) where
  | EVis (e : EV) : specE EV S PUnit
  | EAll (X : Type k) : specE EV S (ULift.{j+1} X)
  | EExist (X : Type k) : specE EV S (ULift.{j+1} X)
  | EGet : specE EV S (ULift.{max (j+1) k} S)
  | EPut (s : S) : specE EV S PUnit

attribute [rocq_alias dimsum.core.spec.EVis] specE.EVis
attribute [rocq_alias dimsum.core.spec.EAll] specE.EAll
attribute [rocq_alias dimsum.core.spec.EExist] specE.EExist
attribute [rocq_alias dimsum.core.spec.EGet] specE.EGet
attribute [rocq_alias dimsum.core.spec.EPut] specE.EPut
export specE (EVis EAll EExist EGet EPut)

def specTreeStep : spec' EV S R → ITree.ITreeF (specE.{e,b,0} EV S) R (spec EV S R)
  | SRetF x => .RetF x
  | STauF t => .TauF t
  | SVisF e t => .VisF (EVis e) (fun _ => t)
  | SAllF k => .VisF (EAll _) (fun x => k x.down)
  | SExistF k => .VisF (EExist _) (fun x => k x.down)
  | SGetF k => .VisF EGet (fun x => k x.down)
  | SPutF s t => .VisF (EPut s) (fun _ => t)

@[rocq_alias dimsum.core.spec.spec_to_itree]
def spec_to_itree : spec EV S R → itree (specE.{e,b,0} EV S) R :=
  ITree.coiter fun t => specTreeStep (sobserve t)

def specTreeBody : spec' EV S R → itree (specE.{e,b,0} EV S) R
  | SRetF x => ITree.Ret x
  | STauF t => ITree.Tau (spec_to_itree t)
  | SVisF e t => ITree.Vis (EVis e) (fun _ => spec_to_itree t)
  | SAllF k => ITree.Vis (EAll _) (fun x => spec_to_itree (k x.down))
  | SExistF k => ITree.Vis (EExist _) (fun x => spec_to_itree (k x.down))
  | SGetF k => ITree.Vis EGet (fun x => spec_to_itree (k x.down))
  | SPutF s t => ITree.Vis (EPut s) (fun _ => spec_to_itree t)

@[rocq_alias dimsum.core.spec.spec_to_itree_]
abbrev spec_to_itree_ (t : spec EV S R) := specTreeBody (sobserve t)

theorem spec_to_itree_eq (t : spec EV S R) : spec_to_itree t = specTreeBody (sobserve t) := by
  rw [spec_to_itree,ITree.coiter_eq]
  cases sobserve t <;> rfl

theorem spec_to_itree_sgo (p : spec' EV S R) : spec_to_itree (sgo p) = specTreeBody p := by
  rw [spec_to_itree_eq,sobserve_sgo]

@[rocq_alias dimsum.core.spec.unfold_spec_to_itree_]
theorem unfold_spec_to_itree_ (t : spec EV S R) :
    observing Eq (spec_to_itree t) (spec_to_itree_ t) :=
  ⟨congrArg ITree.observe (spec_to_itree_eq t)⟩

@[rocq_alias dimsum.core.spec.unfold_spec_to_itree_eq]
theorem unfold_spec_to_itree_eq (t : spec EV S R) :
    spec_to_itree t ≅ spec_to_itree_ t :=
  ITree.observing_sub_eqit (unfold_spec_to_itree_ t)

@[rocq_alias dimsum.core.spec.unfold_spec_to_itree]
theorem unfold_spec_to_itree (t : spec EV S R) :
    spec_to_itree t ≈ᵢ spec_to_itree_ t :=
  ITree.observing_sub_eqit (unfold_spec_to_itree_ t)

@[rocq_alias dimsum.core.spec.sobserving_spec_to_itree]
theorem sobserving_spec_to_itree {x y : spec EV S R} (h : sobserving Eq x y) :
    observing Eq (spec_to_itree x) (spec_to_itree y) := by
  constructor
  rw [spec_to_itree_eq x,spec_to_itree_eq y,h.sobserving_observe]

@[rocq_alias dimsum.core.spec.spec_equiv]
instance spec_equiv : HasEquiv (spec EV S R) :=
  ⟨fun x y => spec_to_itree x ≈ᵢ spec_to_itree y⟩

@[rocq_alias dimsum.core.spec.spec_equiv_rewrite]
theorem spec_equiv_rewrite {x y : spec EV S R} {P : spec EV S R → Prop}
    (h : x ≈ y) (hp : ∀ a b, a ≈ b → (P a ↔ P b)) : P x ↔ P y := hp x y h

@[rocq_alias dimsum.core.spec.spec_equiv_equiv]
theorem spec_equiv_equiv : Equivalence (α := spec EV S R) (· ≈ ·) :=
  ⟨fun _ => eqit_refl _,fun h => ITree.eqit.symm h,fun h g => ITree.eqit.trans h g⟩

variable (EV S R) in
@[rocq_alias dimsum.core.spec.sobserving_sub_equiv]
theorem sobserving_sub_equiv {x y : spec EV S R} (h : sobserving Eq x y) : x ≈ y :=
  ITree.observing_sub_eqit (sobserving_spec_to_itree h)

@[rocq_alias dimsum.core.spec.spec_equiv_proper]
theorem spec_equiv_proper {x y : spec EV S R} (h : x ≈ y) :
    spec_to_itree x ≈ᵢ spec_to_itree y := h

@[rocq_alias dimsum.core.spec.spec_eta]
theorem spec_eta (t : spec EV S R) : t ≈ sgo (sobserve t) :=
  sobserving_sub_equiv EV S _ ⟨(sobserve_sgo _).symm⟩

@[rocq_alias dimsum.core.spec.spec_eta_obs]
theorem spec_eta_obs (t : spec EV S R) : sobserving Eq t (sgo (sobserve t)) :=
  ⟨(sobserve_sgo _).symm⟩

@[rocq_alias dimsum.core.spec.spec_eta']
theorem spec_eta' (p : spec' EV S R) : p = sobserve (sgo p) := (sobserve_sgo _).symm

instance : Std.Refl (α := spec EV S R) (· ≈ ·) := ⟨spec_equiv_equiv.refl⟩
instance : Std.Symm (α := spec EV S R) (· ≈ ·) := ⟨fun _ _ => spec_equiv_equiv.symm⟩
instance : Trans (α := spec EV S R) (β := spec EV S R) (γ := spec EV S R)
    (· ≈ ·) (· ≈ ·) (· ≈ ·) := ⟨spec_equiv_equiv.trans⟩

def specView (x y : spec EV S R) : spec' EV S R → spec' EV S R → Prop
  | SRetF r, SRetF s => r = s
  | STauF t, STauF u => t ≈ u
  | SVisF e t, SVisF f u => e = f ∧ t ≈ u
  | SAllF k, SAllF l => ∃ p, ITree.pweqeq (· ≈ ·) p k l
  | SExistF k, SExistF l => ∃ p, ITree.pweqeq (· ≈ ·) p k l
  | SGetF k, SGetF l => ∀ i, k i ≈ l i
  | SPutF s t, SPutF s' u => s = s' ∧ t ≈ u
  | STauF t, _ => t ≈ y
  | _, STauF t => x ≈ t
  | _, _ => False

@[rocq_alias dimsum.core.spec.spec_equiv_]
abbrev spec_equiv_ (x y : spec EV S R) := specView x y (sobserve x) (sobserve y)

def specEventTag : Sigma (specE.{e,b,0} EV S) → Spec.Tag EV S Unit
  | ⟨_, EVis e⟩ => .vis e
  | ⟨_, EAll X⟩ => .all X
  | ⟨_, EExist X⟩ => .ex X
  | ⟨_, EGet⟩ => .get
  | ⟨_, EPut s⟩ => .put s

theorem specView_of_eqitView (x y : spec EV S R) (p q : spec' EV S R)
    (hx : x ≈ sgo p) (hy : y ≈ sgo q)
    (h : eqitView Eq true true (specTreeBody p) (specTreeBody q)
      (ITree.observe (specTreeBody p)) (ITree.observe (specTreeBody q))) :
    specView x y p q := by
  have ex := spec_equiv_proper hx
  have ey := spec_equiv_proper hy
  rw [spec_to_itree_sgo] at ex ey
  cases p <;> cases q <;>
    simp only [specTreeBody,ITree.observe_ret,ITree.observe_tau,ITree.observe_vis,
      eqitView,specView] at h ⊢
  all_goals try exact h
  all_goals try exact ITree.eqit.trans h (ITree.eqit.symm ey)
  all_goals try exact ITree.eqit.trans ex h
  all_goals rcases h with ⟨p,he,hk⟩
  all_goals
    have ht := congrArg specEventTag (ITree.eqeq_sigma he)
    simp only [specEventTag] at ht
    cases ht
  · exact ⟨rfl,hk .unit⟩
  · exact ⟨rfl,fun i => hk (.up i)⟩
  · exact ⟨rfl,fun i => hk (.up i)⟩
  · exact fun i => hk (.up i)
  · exact ⟨rfl,hk .unit⟩

@[rocq_alias dimsum.core.spec.spec_equiv_inv]
theorem spec_equiv_inv (t₁ t₂ : spec EV S R) (h : t₁ ≈ t₂) : spec_equiv_ t₁ t₂ := by
  have hu := ITree.eqit.trans (ITree.eqit.symm (unfold_spec_to_itree t₁))
    (ITree.eqit.trans (spec_equiv_proper h) (unfold_spec_to_itree t₂))
  exact specView_of_eqitView t₁ t₂ _ _ (spec_eta t₁) (spec_eta t₂) (eqit_inv hu)

@[rocq_alias dimsum.core.spec.spec'_equiv]
instance spec'_equiv : HasEquiv (spec' EV S R) := ⟨fun p q => sgo p ≈ sgo q⟩

@[rocq_alias dimsum.core.spec.sgo_proper]
theorem sgo_proper {p q : spec' EV S R} (h : p ≈ q) : sgo p ≈ sgo q := h

private theorem spec_constructor_equiv (p q : spec' EV S R) (h : specTreeBody p ≈ᵢ specTreeBody q) :
    p ≈ q := by
  have hu : spec_to_itree_ (sgo p) ≈ᵢ spec_to_itree_ (sgo q) := by
    simpa only [spec_to_itree_,sobserve_sgo] using h
  exact ITree.eqit.trans (unfold_spec_to_itree (sgo p))
    (ITree.eqit.trans hu (ITree.eqit.symm (unfold_spec_to_itree (sgo q))))

@[rocq_alias dimsum.core.spec.STauF_proper]
theorem STauF_proper {x y : spec EV S R} (h : x ≈ y) : (STauF x : spec' EV S R) ≈ STauF y := by
  apply spec_constructor_equiv
  rw [specTreeBody,specTreeBody]
  exact ITree.eqit_tau (spec_equiv_proper h)

@[rocq_alias dimsum.core.spec.SVisF_proper]
theorem SVisF_proper {e f : EV} (he : e = f) {x y : spec EV S R} (h : x ≈ y) :
    (SVisF e x : spec' EV S R) ≈ SVisF f y := by
  subst f
  apply spec_constructor_equiv
  rw [specTreeBody,specTreeBody]
  exact ITree.eqit_vis fun _ => spec_equiv_proper h

@[rocq_alias dimsum.core.spec.SAllF_proper]
theorem SAllF_proper {X : Type} {k l : X → spec EV S R} (h : ∀ i, k i ≈ l i) :
    (SAllF k : spec' EV S R) ≈ SAllF l := by
  apply spec_constructor_equiv
  rw [specTreeBody,specTreeBody]
  exact ITree.eqit_vis fun i => spec_equiv_proper (h i.down)

@[rocq_alias dimsum.core.spec.SExistF_proper]
theorem SExistF_proper {X : Type} {k l : X → spec EV S R} (h : ∀ i, k i ≈ l i) :
    (SExistF k : spec' EV S R) ≈ SExistF l := by
  apply spec_constructor_equiv
  rw [specTreeBody,specTreeBody]
  exact ITree.eqit_vis fun i => spec_equiv_proper (h i.down)

@[rocq_alias dimsum.core.spec.SGetF_proper]
theorem SGetF_proper {k l : S → spec EV S R} (h : ∀ i, k i ≈ l i) :
    (SGetF k : spec' EV S R) ≈ SGetF l := by
  apply spec_constructor_equiv
  rw [specTreeBody,specTreeBody]
  exact ITree.eqit_vis fun i => spec_equiv_proper (h i.down)

@[rocq_alias dimsum.core.spec.SPutF_proper]
theorem SPutF_proper {s s' : S} (hs : s = s') {x y : spec EV S R} (h : x ≈ y) :
    (SPutF s x : spec' EV S R) ≈ SPutF s' y := by
  subst s'
  apply spec_constructor_equiv
  rw [specTreeBody,specTreeBody]
  exact ITree.eqit_vis fun _ => spec_equiv_proper h

@[rocq_alias dimsum.core.spec.subst_]
abbrev subst_ (k : R → spec EV S T) (x : spec EV S R) := Spec.bindBody k (sobserve x)

@[rocq_alias dimsum.core.spec.unfold_subst]
theorem unfold_subst (k : R → spec EV S T) (x : spec EV S R) : Spec.subst k x ≈ subst_ k x :=
  sobserving_sub_equiv EV S _ ⟨congrArg sobserve (Spec.bind_eq x k)⟩

@[rocq_alias dimsum.core.spec.bind_]
abbrev bind_ (x : spec EV S R) (k : R → spec EV S T) := Spec.bindBody k (sobserve x)

@[rocq_alias dimsum.core.spec.unfold_bind_]
theorem unfold_bind_ (k : R → spec EV S T) (x : spec EV S R) :
    sobserving Eq (Spec.bind x k) (bind_ x k) := ⟨congrArg sobserve (Spec.bind_eq x k)⟩

@[rocq_alias dimsum.core.spec.unfold_bind]
theorem unfold_bind (k : R → spec EV S T) (x : spec EV S R) :
    Spec.bind x k ≈ bind_ x k := sobserving_sub_equiv EV S _ (unfold_bind_ k x)

@[rocq_alias dimsum.core.spec.unfold_forever_]
theorem unfold_forever_ (t : spec EV S R) :
    sobserving Eq (Spec.forever (T := T) t) (Spec.bind t (fun _ => STau (Spec.forever t))) :=
  ⟨congrArg sobserve (Spec.forever_eq t)⟩

@[rocq_alias dimsum.core.spec.unfold_iter_]
theorem unfold_iter_ {I : Type t} {R : Type r} (step : I → spec EV S (I ⊕ R)) (i : I) :
    sobserving Eq (Spec.iter step i) (Spec.bind (step i) (fun z => match z with
      | .inl j => STau (Spec.iter step j)
      | .inr r => TRet r)) := by
  rw [Spec.iter_eq]
  constructor
  apply congrArg sobserve
  apply congrArg (Spec.bind (step i))
  funext lr
  cases lr <;> rfl

@[rocq_alias dimsum.core.spec.stau_equiv]
theorem stau_equiv (t : spec EV S R) : STau t ≈ t := by
  change spec_to_itree (STau t) ≈ᵢ spec_to_itree t
  refine ITree.eqit.trans (unfold_spec_to_itree _) ?_
  rw [spec_to_itree_,sobserve_sgo,specTreeBody]
  exact ITree.tau_eutt _

@[rocq_alias dimsum.core.spec.spec_to_itree_bind]
theorem spec_to_itree_bind (s : spec EV S R) (f : R → spec EV S T) :
    spec_to_itree (Spec.bind s f) ≈ᵢ ITree.bind (spec_to_itree s) (fun x => spec_to_itree (f x)) := by
  refine ITree.eqit_coind (fun a b => ∃ s, a = spec_to_itree (Spec.bind s f) ∧
    b = ITree.bind (spec_to_itree s) (fun x => spec_to_itree (f x))) ?_ ⟨s,rfl,rfl⟩
  rintro _ _ ⟨t,rfl,rfl⟩
  have he := congrArg sgo (unfold_bind_ f t).sobserving_observe
  rw [sgo_sobserve,sgo_sobserve] at he
  rw [he,ITree.eq_itree_eq (unfold_spec_to_itree_eq t)]
  unfold bind_ spec_to_itree_
  cases sobserve t with
  | SRetF =>
    rw [Spec.bindBody,specTreeBody,ITree.bind_ret_l]
    exact ITree.eqit_body_mono (ITree.eqit.unfold.mp (eqit_refl _)) (fun _ _ => Or.inr)
  | STauF =>
    rw [Spec.bindBody,spec_to_itree_sgo,specTreeBody,specTreeBody,
      ITree.bind_tau,ITree.observe_tau,ITree.observe_tau]
    exact .EqTau (.inl ⟨_,rfl,rfl⟩)
  | _ =>
    rw [Spec.bindBody,spec_to_itree_sgo,specTreeBody,specTreeBody,
      ITree.bind_vis,ITree.observe_vis,ITree.observe_vis]
    exact .EqVis fun _ => .inl ⟨_,rfl,rfl⟩

@[rocq_alias dimsum.core.spec.bind_Proper]
theorem bind_Proper {x y : spec EV S R} (h : x ≈ y) {f g : R → spec EV S T}
    (hk : ∀ i, f i ≈ g i) : Spec.bind x f ≈ Spec.bind y g :=
  ITree.eqit.trans (spec_to_itree_bind x f) (ITree.eqit.trans
    (ITree.eqit_bind (spec_equiv_proper h) (fun i => spec_equiv_proper (hk i)))
    (ITree.eqit.symm (spec_to_itree_bind y g)))

@[rocq_alias dimsum.core.spec.bind_bind]
theorem bind_bind (s : spec EV S R) (k : R → spec EV S U) (h : U → spec EV S T) :
    Spec.bind (Spec.bind s k) h ≈ Spec.bind s (fun r => Spec.bind (k r) h) := by
  refine ITree.eqit.trans (spec_to_itree_bind _ _) ?_
  refine ITree.eqit.trans (ITree.eqit_bind (spec_to_itree_bind s k) (fun _ => eqit_refl _)) ?_
  rw [ITree.bind_bind]
  exact ITree.eqit.trans
    (ITree.eqit_bind (eqit_refl _) (fun i => ITree.eqit.symm (spec_to_itree_bind (k i) h)))
    (ITree.eqit.symm (spec_to_itree_bind _ _))

@[rocq_alias dimsum.core.spec.unfold_forever]
theorem unfold_forever (t : spec EV S R) :
    (Spec.forever (T := T) t) ≈ Spec.bind t (fun _ => Spec.forever t) :=
  spec_equiv_equiv.trans (sobserving_sub_equiv EV S _ (unfold_forever_ t))
    (bind_Proper (spec_equiv_equiv.refl t) (fun _ => stau_equiv _))

@[rocq_alias dimsum.core.spec.unfold_iter]
theorem unfold_iter {I : Type t} {R : Type r} (step : I → spec EV S (I ⊕ R)) (i : I) :
    Spec.iter step i ≈ Spec.bind (step i) (fun z => match z with
      | .inl j => Spec.iter step j
      | .inr r => TRet r) := by
  refine spec_equiv_equiv.trans (sobserving_sub_equiv EV S _ (unfold_iter_ step i)) ?_
  refine bind_Proper (spec_equiv_equiv.refl _) ?_
  rintro (j|r)
  · exact stau_equiv _
  · exact spec_equiv_equiv.refl _

@[rocq_alias dimsum.core.spec.bind_ret_l]
theorem bind_ret_l (r : R) (k : R → spec EV S T) : Spec.bind (TRet r) k ≈ k r := by
  refine spec_equiv_equiv.trans (unfold_bind _ _) ?_
  rw [bind_,TRet,sobserve_sgo,Spec.bindBody]
  exact spec_equiv_equiv.refl _

end DimSum
