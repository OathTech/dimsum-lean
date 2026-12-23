/-
DimSum, dimsum_examples/rec_heap_bij2.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
public import DimSum.Prepost
public import DimSum.Stdpp.Submap
import DimSum.Link
import DimSum.Axioms
import DimSum.Iris.Adapter.BigOp
public import DimSum.Stdpp.AssocList
public import DimSum.Examples.Rec
public import DimSum.Examples.HeapUR

/-! Rec refinements up to a bijection of allocated blocks. -/

@[expose] public section

noncomputable section
namespace DimSum.Examples

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS
local stepindex Nat
attribute [local instance] default_rec_label_params
universe s

/-! ## Product camera and the two ownership projections (18–57) -/

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bijUR]
abbrev heap_bijUR :=
  HeapView Prov (Agree Loc) (GMap Prov) ×
    heapUR × heapUR

-- Prepost takes a UCMRA. Typeclass search exposes this product as a UORA.
instance heap_bijUR_camera : UCMRA heap_bijUR := UCMRA.ofIsInc

@[instance, rocq_alias dimsum.examples.rec_heap_bij2.heap_bijUR_shrink]
opaque heap_bijUR_shrink : Shrink.{0,0} heap_bijUR :=
  @prod_shrink _ _ (Shrink.refl _) inferInstance

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bijUR_discrete]
instance heap_bijUR_discrete : ORA.Discrete heap_bijUR :=
  inferInstanceAs (ORA.Discrete (HeapView Prov (Agree Loc) (GMap Prov) ×
    heapUR × heapUR))

local bi (UPred heap_bijUR)

@[rocq_alias dimsum.examples.rec_heap_bij2.own_heap_s]
def own_heap_s : BiOwn (UPred heap_bijUR) heapUR where
  bi_own r := UPred.ownM (unit,r,unit)
  bi_own_valid r := (UPred.ownM_valid _).trans
    (internalCmraValid_discrete.mp.trans (pure_mono fun h => h.2.1))
  bi_own_op x y := by
    rw [Prod.mk_op_fst,Prod.mk_op_snd]
    exact UPred.ownM_op _ _
  bi_own_bupd _ _ h := UPred.bupd_ownM_update
    (Update.prod _ .id (Update.prod _ h .id))
  bi_own_core _ := inferInstance
  bi_own_proper := by intro x y e; cases e; rfl

@[rocq_alias dimsum.examples.rec_heap_bij2.own_heap_i]
def own_heap_i : BiOwn (UPred heap_bijUR) heapUR where
  bi_own r := UPred.ownM (unit,unit,r)
  bi_own_valid r := (UPred.ownM_valid _).trans
    (internalCmraValid_discrete.mp.trans (pure_mono fun h => h.2.2))
  bi_own_op x y := by
    rw [Prod.mk_op_snd,Prod.mk_op_snd]
    exact UPred.ownM_op _ _
  bi_own_bupd _ _ h := UPred.bupd_ownM_update
    (Update.prod _ .id (Update.prod _ .id h))
  bi_own_core _ := inferInstance
  bi_own_proper := by intro x y e; cases e; rfl

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bijUR_shared_inj]
def heap_bijUR_shared_inj (r : HeapView Prov (Agree Loc) (GMap Prov)) : heap_bijUR :=
  (r,unit)

/-! ## Shared locations (62–172) -/

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_shared_auth_raw]
def heap_bij_shared_auth_raw (ps : GMap Prov Loc) : UPred heap_bijUR :=
  UPred.ownM (heap_bijUR_shared_inj (HeapView.Auth (.own 1) (PartialMap.map toAgree ps)))

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_shared]
def heap_bij_shared (p : Prov) (a : Loc) : UPred heap_bijUR :=
  UPred.ownM (heap_bijUR_shared_inj (HeapView.Frag p .discard (toAgree a)))

instance (p : Prov) (a : Loc) : Persistent (heap_bij_shared p a) := by
  unfold heap_bij_shared heap_bijUR_shared_inj
  infer_instance

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_shared_auth]
def heap_bij_shared_auth (ps : GMap Prov Loc) : UPred heap_bijUR :=
  iprop(heap_bij_shared_auth_raw ps ∗ [∗map] p ↦ a ∈ ps, heap_bij_shared p a)

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_s]
abbrev heap_bij_inv_s := heapUR_inv own_heap_s
@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_i]
abbrev heap_bij_inv_i := heapUR_inv own_heap_i

scoped notation:65 a:66 " ↦hs " v:66 => heapUR_ptsto own_heap_s a (DFrac.own 1) v
scoped notation:65 a:66 " ↦hs{" dq "} " v:66 => heapUR_ptsto own_heap_s a dq v
scoped notation:65 a:66 " ⤚hs " v:66 => heapUR_dom own_heap_s a (DFrac.own 1) v
scoped notation:65 a:66 " ⤚hs{" dq "} " v:66 => heapUR_dom own_heap_s a dq v
scoped notation:65 a:66 " ↦∗hs " v:66 => heapUR_block own_heap_s a (DFrac.own 1) v
scoped notation:65 a:66 " ↦∗hs{" dq "} " v:66 => heapUR_block own_heap_s a dq v
scoped notation:65 a:66 " ↦hi " v:66 => heapUR_ptsto own_heap_i a (DFrac.own 1) v
scoped notation:65 a:66 " ↦hi{" dq "} " v:66 => heapUR_ptsto own_heap_i a dq v
scoped notation:65 a:66 " ⤚hi " v:66 => heapUR_dom own_heap_i a (DFrac.own 1) v
scoped notation:65 a:66 " ⤚hi{" dq "} " v:66 => heapUR_dom own_heap_i a dq v
scoped notation:65 a:66 " ↦∗hi " v:66 => heapUR_block own_heap_i a (DFrac.own 1) v
scoped notation:65 a:66 " ↦∗hi{" dq "} " v:66 => heapUR_block own_heap_i a dq v

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_shared_alloc_raw]
theorem heap_bij_shared_alloc_raw (p : Prov) (a : Loc) (inj : GMap Prov Loc) (hp : inj !! p = none) :
    heap_bij_shared_auth_raw inj ⊢ |==> (heap_bij_shared_auth_raw (<[p := a]>inj) ∗ heap_bij_shared p a) := by
  unfold heap_bij_shared_auth_raw heap_bij_shared heap_bijUR_shared_inj
  rw [map_insert]
  refine Entails.trans ?_ (bupd_mono (UPred.ownM_op _ _).mp)
  refine UPred.bupd_ownM_update (Update.prod _ ?_ ?_)
  · exact HeapView.update_one_alloc (by rw [get?_map,hp]; rfl) DFrac.valid_discard Agree.toAgree_valid
  · change (unit : heapUR × heapUR) ~~> unit • unit
    rw [unit_left_id]

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_shared_alloc]
theorem heap_bij_shared_alloc (p : Prov) (a : Loc) (inj : GMap Prov Loc) (hp : inj !! p = none) :
    heap_bij_shared_auth inj ⊢ |==> (heap_bij_shared_auth (<[p := a]>inj) ∗ heap_bij_shared p a) := by
  unfold heap_bij_shared_auth
  iintro ⟨ha,hs⟩
  imod heap_bij_shared_alloc_raw p a inj hp $$ ha with ⟨ha,#hp⟩
  imodintro
  iframe ha
  rw [(bigSepM_insert hp).to_eq]
  iframe hs
  isplit
  · iexact hp
  iexact hp

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_shared_lookup_raw]
theorem heap_bij_shared_lookup_raw (p : Prov) (a : Loc) (inj : GMap Prov Loc) :
    ⊢ heap_bij_shared_auth_raw inj -∗ heap_bij_shared p a -∗ ⌜inj !! p = some a⌝ := by
  unfold heap_bij_shared_auth_raw heap_bij_shared
  refine wand_intro (wand_intro ((sep_mono emp_sep.mp .rfl).trans
    ((UPred.ownM_op _ _).mpr.trans ((UPred.ownM_valid _).trans
      (internalCmraValid_discrete.mp.trans (pure_mono ?_))))))
  intro hv
  obtain ⟨w,_,_,hw,_,hi⟩ := HeapView.auth_op_frag_valid_total_discrete_iff hv.1
  rw [get?_map,Option.map_eq_some_iff] at hw
  obtain ⟨v,hv,rfl⟩ := hw
  exact (Agree.toAgree_included.mp hi).symm ▸ hv

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_shared_lookup]
theorem heap_bij_shared_lookup (p : Prov) (a : Loc) (inj : GMap Prov Loc) :
    ⊢ heap_bij_shared_auth inj -∗ heap_bij_shared p a -∗ ⌜inj !! p = some a⌝ := by
  unfold heap_bij_shared_auth
  iintro ⟨ha,-⟩ hp
  iapply heap_bij_shared_lookup_raw p a inj $$ ha hp

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_shared_lookup_big]
theorem heap_bij_shared_lookup_big (inj' inj : GMap Prov Loc) :
    ⊢ heap_bij_shared_auth inj -∗ ([∗map] p ↦ a ∈ inj', heap_bij_shared p a) -∗
      ⌜PartialMap.submap inj' inj⌝ := by
  iintro ha hs
  iinduction inj' using LawfulFiniteMap.induction_on generalizing ha hs with
  | hemp =>
    ipureintro
    exact map_empty_subseteq inj
  | hins p a m hp ih =>
    icases (bigSepM_insert hp).mp $$ hs with ⟨hp,hs⟩
    ihave %hsub := ih $$ ha hs
    ihave %he := heap_bij_shared_lookup p a inj $$ ha hp
    ipureintro
    exact insert_subseteq_l m inj p a he hsub

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_shared_alloc_big_raw]
theorem heap_bij_shared_alloc_big_raw (inj inj' : GMap Prov Loc) (hs : PartialMap.submap inj inj') :
    heap_bij_shared_auth inj ⊢ |==> heap_bij_shared_auth inj' := by
  have hd : inj ##ₘ PartialMap.difference inj' inj := map_disjoint_difference_r' inj inj'
  have he : PartialMap.difference inj' inj ∪ₘ inj = inj' :=
    (map_union_comm _ _ hd).symm.trans (union_difference_cancel hs)
  rw [← he]
  clear he hs
  generalize PartialMap.difference inj' inj = m at hd ⊢
  iintro ha
  iinduction m using LawfulFiniteMap.induction_on generalizing %hd ha with
  | hemp =>
    rw [map_empty_union]
    imodintro
    iexact ha
  | hins p a m hp ih =>
    obtain ⟨hp',hd'⟩ := (disjoint_insert_left_iff hp).mp (disjoint_comm hd)
    imod ih $$ %(disjoint_comm hd') ha with ha
    rw [← insert_union_l]
    imod heap_bij_shared_alloc p a _ ((lookup_union_None _ _ _).mpr ⟨hp,hp'⟩) $$ ha with ⟨ha,-⟩
    imodintro
    iexact ha

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_shared_alloc_big]
theorem heap_bij_shared_alloc_big (inj inj' : GMap Prov Loc) (hs : PartialMap.submap inj inj') :
    heap_bij_shared_auth inj ⊢ |==>
      (heap_bij_shared_auth inj' ∗ [∗map] p ↦ a ∈ inj', heap_bij_shared p a) := by
  iintro ha
  imod heap_bij_shared_alloc_big_raw inj inj' hs $$ ha with ha
  unfold heap_bij_shared_auth
  icases ha with ⟨ha,#hs⟩
  imodintro
  iframe ha
  isplit
  · iexact hs
  iexact hs

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_shared_auth_shared]
theorem heap_bij_shared_auth_shared (inj : GMap Prov Loc) :
    heap_bij_shared_auth inj ⊢ [∗map] p ↦ a ∈ inj, heap_bij_shared p a := by
  unfold heap_bij_shared_auth
  iintro ⟨-,hs⟩
  iexact hs

attribute [irreducible] heap_bij_shared_auth

@[rocq_alias dimsum.examples.rec_heap_bij2.loc_in_bij]
def loc_in_bij (li ls : Loc) : UPred heap_bijUR :=
  iprop(∃ li₀, ⌜li = li₀ +ₗ ls.2⌝ ∗ heap_bij_shared ls.1 li₀)

@[rocq_alias dimsum.examples.rec_heap_bij2.loc_in_bij_Persistent]
instance loc_in_bij_Persistent (li ls : Loc) : Persistent (loc_in_bij li ls) := by
  unfold loc_in_bij
  infer_instance

@[rocq_alias dimsum.examples.rec_heap_bij2.val_in_bij]
def val_in_bij (vi vs : RecVal) : UPred heap_bijUR :=
  match vi,vs with
  | ValNum n,ValNum m => iprop(⌜n = m⌝)
  | ValBool a,ValBool b => iprop(⌜a = b⌝)
  | ValFn f,ValFn g => iprop(⌜f = g⌝)
  | ValLoc l _,ValLoc l' _ => loc_in_bij l l'
  | _,_ => iprop(False)

@[rocq_alias dimsum.examples.rec_heap_bij2.val_in_bij_Persistent]
instance val_in_bij_Persistent (vi vs : RecVal) : Persistent (val_in_bij vi vs) := by
  cases vi <;> cases vs <;> simp only [val_in_bij] <;> infer_instance

private theorem bijScalar (vi vs : RecVal) (h : ∀ l t, vs ≠ ValLoc l t) :
    val_in_bij vi vs ⊢ ⌜vi = vs⌝ := by
  cases vs
  case ValLoc l t => exact (h l t rfl).elim
  all_goals
    cases vi <;> simp only [val_in_bij] <;> iintro %he <;> ipureintro <;> simp_all

@[rocq_alias dimsum.examples.rec_heap_bij2.big_sepL2_ValNum_inv_r]
theorem big_sepL2_ValNum_inv_r (vl : List RecVal) (zl : List Int) :
    ⊢ ([∗list] _i ↦ v;z ∈ vl;zl.map ValNum, val_in_bij v z) -∗ ⌜vl = zl.map ValNum⌝ := by
  iintro hs
  iinduction vl generalizing %zl hs with
  | nil =>
    ihave %he := bigSepL2_nil_inv_left $$ hs
    ipureintro
    exact he.symm
  | cons v vl ih =>
    icases bigSepL2_cons_inv_left.mp $$ hs with ⟨%a,%as',%he,hv,hs⟩
    cases zl with
    | nil => cases he
    | cons z zl =>
      cases he
      ihave %hv := bijScalar _ _ (by intro a b e; cases e) $$ hv
      ihave %ht := ih $$ %zl hs
      ipureintro
      rw [hv,ht]
      rfl

@[rocq_alias dimsum.examples.rec_heap_bij2.eval_binop_bij]
theorem eval_binop_bij (o : RecBinOp) (v₁ v₂ v₁' v₂' v : RecVal)
    (he : eval_binop o v₁ v₂ = some v) :
    ⊢ val_in_bij v₁' v₁ -∗ val_in_bij v₂' v₂ -∗
      ∃ v', ⌜eval_binop o v₁' v₂' = some v'⌝ ∗ val_in_bij v' v := by
  cases o <;> cases v₁ <;> cases v₂ <;> cases he
  all_goals
    iintro h₁ h₂
    ihave %h₂ := bijScalar _ _ (by intro a b e; cases e) $$ h₂
    subst v₂'
  all_goals
    try
      ihave %h₁ := bijScalar _ _ (by intro a b e; cases e) $$ h₁
      subst v₁'
      iexists _
      isplit
      · ipureintro
        rfl
      simp only [val_in_bij]
      ipureintro
      trivial
  cases v₁' <;> simp only [val_in_bij] <;> try (icases h₁ with %h; contradiction)
  unfold loc_in_bij
  icases h₁ with ⟨%l,%he,hs⟩
  subst_vars
  iexists _
  isplit
  · ipureintro
    rfl
  iexists l
  isplit
  · ipureintro
    exact offset_loc_assoc _ _ _
  simp only [offset_loc]
  iexact hs

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_in_bij_inv]
def heap_in_bij_inv (inj : GMap Prov Loc) (rem : List Prov) : UPred heap_bijUR :=
  iprop([∗map] p ↦ a ∈ inj, ⌜p ∈ rem⌝ ∨
    ∃ (bi bs : GMap Int RecVal), ⌜a.2 = 0⌝ ∗ a.1 ↦∗hi bi ∗ p ↦∗hs bs ∗
        [∗map] _o ↦ vi;vs ∈ bi;bs, val_in_bij vi vs)

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_in_bij]
def heap_in_bij (rem : List Prov) : UPred heap_bijUR :=
  iprop(∃ inj, heap_bij_shared_auth inj ∗ heap_in_bij_inv inj rem)

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_in_bij_inv_borrow]
theorem heap_in_bij_inv_borrow (p : Prov) (a : Loc) (rem : List Prov) (inj : GMap Prov Loc)
    (hp : p ∉ rem) (ha : inj !! p = some a) :
    ⊢ heap_in_bij_inv inj rem -∗
      ∃ (bi bs : GMap Int RecVal), ⌜a.2 = 0⌝ ∗ heap_in_bij_inv inj (p::rem) ∗
        a.1 ↦∗hi bi ∗ p ↦∗hs bs ∗
        [∗map] _o ↦ vi;vs ∈ bi;bs, val_in_bij vi vs := by
  unfold heap_in_bij_inv
  iintro hi
  ihave ⟨(h|⟨%bi,%bs,hz,hb⟩),hk⟩ := bigSepM_lookup_acc_impl ha $$ hi
  · icases h with %h
    exact (hp h).elim
  iexists bi,bs
  iframe hz
  isplitr [hb]
  · iapply hk
    · imodintro
      iintro %q %z %_ %_ (hm|h)
      · icases hm with %hm
        ileft
        ipureintro
        exact List.mem_cons_of_mem _ hm
      iright
      iexact h
    ileft
    ipureintro
    exact List.mem_cons_self
  iexact hb

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_in_bij_inv_split]
theorem heap_in_bij_inv_split (inj' inj : GMap Prov Loc) (hs : PartialMap.submap inj' inj) :
    heap_in_bij_inv inj [] ⊣⊢
      heap_in_bij_inv inj' [] ∗ heap_in_bij_inv (PartialMap.difference inj inj') [] := by
  unfold heap_in_bij_inv
  conv => lhs; rw [← union_difference_cancel hs]
  exact bigSepM_union (map_disjoint_difference_r' inj' inj)

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_in_bij_inv_combine]
theorem heap_in_bij_inv_combine (inj' inj : GMap Prov Loc) :
    ⊢ heap_in_bij_inv inj [] -∗ heap_in_bij_inv inj' [] -∗ heap_in_bij_inv (inj ∪ₘ inj') [] := by
  unfold heap_in_bij_inv
  exact big_sepM_union_2 _ inj inj' (fun _ _ => inferInstance)

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_in_bij_inv_return]
theorem heap_in_bij_inv_return (i : Nat) (p : Prov) (bi : GMap Int RecVal) (bs : GMap Int RecVal)
    (a : Loc) (rem : List Prov) (inj : GMap Prov Loc) (hp : rem[i]? = some p)
    (ha : inj !! p = some a) (hz : a.2 = 0) :
    ⊢ heap_in_bij_inv inj rem -∗ a.1 ↦∗hi bi -∗ p ↦∗hs bs -∗
      ([∗map] _o ↦ vi;vs ∈ bi;bs, val_in_bij vi vs) -∗ heap_in_bij_inv inj (rem.eraseIdx i) := by
  unfold heap_in_bij_inv
  iintro hi hs hm hva
  ihave ⟨-,hk⟩ := bigSepM_lookup_acc_impl ha $$ hi
  iapply hk $$ [] [hs hm hva]
  · imodintro
    iintro %q %z %_ %hne (hq|h)
    · icases hq with %hq
      ileft
      ipureintro
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hq
      exact List.mem_eraseIdx_iff_getElem?.mpr
        ⟨j,fun he => hne (Option.some.inj (hj.symm.trans (he.symm ▸ hp))),hj⟩
    iright
    iexact h
  iright
  iexists bi,bs
  iframe
  ipureintro
  exact hz

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_in_bij_inv_return0]
theorem heap_in_bij_inv_return0 (p : Prov) (bi : GMap Int RecVal) (bs : GMap Int RecVal)
    (a : Loc) (rem : List Prov) (inj : GMap Prov Loc) (ha : inj !! p = some a) (hz : a.2 = 0) :
    ⊢ heap_in_bij_inv inj (p::rem) -∗ a.1 ↦∗hi bi -∗ p ↦∗hs bs -∗
      ([∗map] _o ↦ vi;vs ∈ bi;bs, val_in_bij vi vs) -∗ heap_in_bij_inv inj rem :=
  heap_in_bij_inv_return 0 p bi bs a (p::rem) inj rfl ha hz

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_in_bij_init]
theorem heap_in_bij_init : ⊢ heap_bij_shared_auth ∅ -∗ heap_in_bij [] := by
  unfold heap_in_bij heap_in_bij_inv
  iintro h
  iexists ∅
  iframe
  iapply bigSepM_empty
  itrivial

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_in_bij_borrow]
theorem heap_in_bij_borrow (p : Prov) (a : Loc) (rem : List Prov) (hp : p ∉ rem) :
    ⊢ heap_in_bij rem -∗ heap_bij_shared p a -∗
      ∃ (bi bs : GMap Int RecVal), ⌜a.2 = 0⌝ ∗ heap_in_bij (p::rem) ∗
        a.1 ↦∗hi bi ∗ p ↦∗hs bs ∗
        [∗map] _o ↦ vi;vs ∈ bi;bs, val_in_bij vi vs := by
  unfold heap_in_bij
  iintro ⟨%inj,ha,hi⟩ hs
  ihave %he := heap_bij_shared_lookup p a inj $$ ha hs
  ihave ⟨%bi,%bs,hz,hi,hb⟩ := heap_in_bij_inv_borrow p a rem inj hp he $$ hi
  iexists bi,bs
  iframe hz
  isplitr [hb]
  · iexists inj
    iframe
  iexact hb

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_in_bij_return]
theorem heap_in_bij_return (i : Nat) (p : Prov) (bi : GMap Int RecVal) (bs : GMap Int RecVal)
    (a : Loc) (rem : List Prov) (hp : rem[i]? = some p) (hz : a.2 = 0) :
    ⊢ heap_in_bij rem -∗ heap_bij_shared p a -∗ a.1 ↦∗hi bi -∗ p ↦∗hs bs -∗
      ([∗map] _o ↦ vi;vs ∈ bi;bs, val_in_bij vi vs) -∗ heap_in_bij (rem.eraseIdx i) := by
  unfold heap_in_bij
  iintro ⟨%inj,ha,hi⟩ hs hb hm hv
  ihave %he := heap_bij_shared_lookup p a inj $$ ha hs
  iexists inj
  iframe ha
  iapply heap_in_bij_inv_return i p bi bs a rem inj hp he hz $$ hi hb hm hv

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_in_bij_return0]
theorem heap_in_bij_return0 (p : Prov) (bi : GMap Int RecVal) (bs : GMap Int RecVal)
    (a : Loc) (rem : List Prov) (hz : a.2 = 0) :
    ⊢ heap_in_bij (p::rem) -∗ heap_bij_shared p a -∗ a.1 ↦∗hi bi -∗ p ↦∗hs bs -∗
      ([∗map] _o ↦ vi;vs ∈ bi;bs, val_in_bij vi vs) -∗ heap_in_bij rem :=
  heap_in_bij_return 0 p bi bs a (p::rem) rfl hz

section Blocks

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_in_bij_range]
theorem heap_in_bij_range (hi hs : HeapState) (li ls : Loc) (z : Int) (rem : List Prov)
    (hz : ls.2 = 0) (hr : heap_range hs ls z) (hp : ls.1 ∉ rem) :
    ⊢ heap_bij_inv_i hi -∗ heap_bij_inv_s hs -∗ heap_in_bij rem -∗ loc_in_bij li ls -∗
      ⌜heap_range hi li z⌝ := by
  unfold loc_in_bij
  iintro hi hs hb ⟨%a,%he,ha⟩
  subst li
  ihave ⟨%bi,%bs,%ha₀,-,hbi,hbs,hvs⟩ := heap_in_bij_borrow ls.1 a rem hp $$ hb ha
  ihave %hi' := heapUR_lookup_block own_heap_i _ _ _ _ $$ hi hbi
  ihave %hs' := heapUR_lookup_block own_heap_s _ _ _ _ $$ hs hbs
  subst bi bs
  ihave %hd := bigSepM2_dom (fun _ => val_in_bij) _ _ $$ hvs
  ipureintro
  rw [hz,offset_loc_0,heap_range_dom_h_block _ _ _ ha₀,← heap_range_dom_h_block1 hs ls z hz hr]
  apply LawfulSet.ext
  intro i
  rw [mem_dom_set,mem_dom_set]
  exact Iff.of_eq (congrFun hd i)

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_in_bij_lookup]
theorem heap_in_bij_lookup (hi hs : HeapState) (li ls : Loc) (v : RecVal) (rem : List Prov)
    (hl : hs.h_heap !! ls = some v) (hp : ls.1 ∉ rem) :
    ⊢ heap_bij_inv_i hi -∗ heap_bij_inv_s hs -∗ heap_in_bij rem -∗ loc_in_bij li ls -∗
      ∃ v', ⌜hi.h_heap !! li = some v'⌝ ∗ val_in_bij v' v := by
  unfold loc_in_bij
  iintro hi hs hb ⟨%a,%he,ha⟩
  subst li
  ihave ⟨%bi,%bs,%ha₀,-,hbi,hbs,hvs⟩ := heap_in_bij_borrow ls.1 a rem hp $$ hb ha
  ihave %hs' := heapUR_lookup_block1 own_heap_s _ _ bs ls v hl $$ hs hbs
  ihave ⟨%v',%he,hv⟩ := bigSepM2_lookup_right (fun _ => val_in_bij) bi bs ls.2 v hs' $$ hvs
  ihave %hi' := heapUR_lookup_block own_heap_i _ _ _ _ $$ hi hbi
  subst bi
  iexists v'
  iframe
  ipureintro
  simpa [offset_loc,ha₀,h_block_lookup] using he

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_in_bij_update]
theorem heap_in_bij_update (hi hs : HeapState) (li ls : Loc) (vi vs : RecVal) (rem : List Prov)
    (hp : ls.1 ∉ rem) (hl : heap_alive hs ls) :
    ⊢ heap_bij_inv_i hi -∗ heap_bij_inv_s hs -∗ heap_in_bij rem -∗ loc_in_bij li ls -∗
      val_in_bij vi vs ==∗ heap_bij_inv_i (heap_update hi li vi) ∗
        heap_bij_inv_s (heap_update hs ls vs) ∗ heap_in_bij rem := by
  obtain ⟨old,hold⟩ := Option.isSome_iff_exists.mp hl
  unfold loc_in_bij
  iintro hi hs hb ⟨%a,%he,#ha⟩ hv
  subst li
  ihave ⟨%bi,%bs,%ha₀,hb,hbi,hbs,#hvs⟩ := heap_in_bij_borrow ls.1 a rem hp $$ hb ha
  ihave %hs' := heapUR_lookup_block own_heap_s _ _ _ _ $$ hs hbs
  ihave %hi' := heapUR_lookup_block own_heap_i _ _ _ _ $$ hi hbi
  subst bi bs
  imod heapUR_update_in_block own_heap_s vs hs ls _ hl $$ hs hbs with ⟨hs,hbs⟩
  rw [h_block_lookup2] at hold
  ihave ⟨%o,%he,-⟩ := bigSepM2_lookup_right (fun _ => val_in_bij) _ _ ls.2 old hold $$ hvs
  have hl' : heap_alive hi (a +ₗ ls.2) := by
    rw [heap_alive,h_block_lookup2,offset_loc,ha₀,Int.zero_add]
    exact Option.isSome_of_eq_some he
  simp only [offset_loc,ha₀,Int.zero_add] at hl' ⊢
  imod heapUR_update_in_block own_heap_i vi hi (a.1,ls.2) _ hl' $$ hi hbi with ⟨hi,hbi⟩
  imodintro
  iframe hi hs
  iapply heap_in_bij_return0 ls.1 _ _ a rem ha₀ $$ hb ha hbi hbs [hv]
  iapply bigSepM2_insert_elim (Φ := fun _ => val_in_bij) (i := ls.2) $$ hv hvs

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_in_bij_share]
theorem heap_in_bij_share (li ls : Loc) (rem : List Prov) (bi bs : GMap Int RecVal)
    (hp : ls.1 ∉ rem) (hi : li.2 = 0) (hs : ls.2 = 0) :
    ⊢ heap_in_bij rem -∗ li.1 ↦∗hi bi -∗ ls.1 ↦∗hs bs -∗
      ([∗map] _o ↦ vi;vs ∈ bi;bs, val_in_bij vi vs) ==∗ heap_in_bij rem ∗ loc_in_bij li ls := by
  unfold heap_in_bij loc_in_bij
  iintro ⟨%bij,ha,hb⟩ hi hs hv
  cases he : bij !! ls.1 with
  | some a =>
    ihave ⟨%bi',%bs',-,-,-,hs',-⟩ := heap_in_bij_inv_borrow ls.1 a rem bij hp he $$ hb
    ihave %h := heapUR_block_excl own_heap_s ls.1 bs bs' $$ hs hs'
    exact h.elim
  | none =>
    imod heap_bij_shared_alloc ls.1 li bij he $$ ha with ⟨ha,hl⟩
    imodintro
    isplitr [hl]
    · iexists <[ls.1 := li]>bij
      iframe ha
      unfold heap_in_bij_inv
      iapply (bigSepM_insert he).mpr
      iframe hb
      iright
      iexists bi,bs
      iframe
      ipureintro
      exact hi
    iexists li
    iframe
    ipureintro
    rw [hs,offset_loc_0]

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_in_bij_free]
theorem heap_in_bij_free (hi hs : HeapState) (li ls : Loc) (rem : List Prov)
    (hp : ls.1 ∉ rem) (hz : ls.2 = 0) :
    ⊢ heap_bij_inv_i hi -∗ heap_bij_inv_s hs -∗ loc_in_bij li ls -∗ heap_in_bij rem ==∗
      heap_in_bij rem ∗ heap_bij_inv_i (heap_free hi li) ∗ heap_bij_inv_s (heap_free hs ls) := by
  unfold loc_in_bij
  iintro hi hs ⟨%a,%he,#ha⟩ hb
  rw [hz,offset_loc_0] at he
  subst li
  ihave ⟨%bi,%bs,%ha₀,hb,hbi,hbs,-⟩ := heap_in_bij_borrow ls.1 a rem hp $$ hb ha
  ihave %hi' := heapUR_lookup_block own_heap_i _ _ _ _ $$ hi hbi
  ihave %hs' := heapUR_lookup_block own_heap_s _ _ _ _ $$ hs hbs
  subst bi bs
  imod heapUR_free own_heap_i a hi _ $$ hi hbi with ⟨hi,hbi⟩
  imod heapUR_free own_heap_s ls hs _ $$ hs hbs with ⟨hs,hbs⟩
  imodintro
  iframe hi hs
  iapply heap_in_bij_return0 ls.1 ∅ ∅ a rem ha₀ $$ hb ha hbi hbs []
  iapply (bigSepM2_empty _).mpr
  itrivial

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv]
def heap_bij_inv (hi hs : HeapState) (rem : List Prov) : UPred heap_bijUR :=
  iprop(heap_bij_inv_i hi ∗ heap_bij_inv_s hs ∗ heap_in_bij rem)

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_range]
theorem heap_bij_inv_range (hi hs : HeapState) (li ls : Loc) (z : Int) (rem : List Prov)
    (hz : ls.2 = 0) (hr : heap_range hs ls z) (hp : ls.1 ∉ rem) :
    ⊢ heap_bij_inv hi hs rem -∗ loc_in_bij li ls -∗ ⌜heap_range hi li z⌝ := by
  unfold heap_bij_inv
  iintro ⟨hi,hs,hb⟩ hl
  iapply heap_in_bij_range hi hs li ls z rem hz hr hp $$ hi hs hb hl

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_lookup]
theorem heap_bij_inv_lookup (hi hs : HeapState) (li ls : Loc) (v : RecVal) (rem : List Prov)
    (hl : hs.h_heap !! ls = some v) (hp : ls.1 ∉ rem) :
    ⊢ heap_bij_inv hi hs rem -∗ loc_in_bij li ls -∗
      ∃ v', ⌜hi.h_heap !! li = some v'⌝ ∗ val_in_bij v' v := by
  unfold heap_bij_inv
  iintro ⟨hi,hs,hb⟩ hl
  iapply heap_in_bij_lookup hi hs li ls v rem hl hp $$ hi hs hb hl

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_alive]
theorem heap_bij_inv_alive (hi hs : HeapState) (li ls : Loc) (rem : List Prov)
    (hl : heap_alive hs ls) (hp : ls.1 ∉ rem) :
    ⊢ heap_bij_inv hi hs rem -∗ loc_in_bij li ls -∗ ⌜heap_alive hi li⌝ := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hl
  iintro hb hl
  ihave ⟨%v',%he,-⟩ := heap_bij_inv_lookup hi hs li ls v rem hv hp $$ hb hl
  ipureintro
  exact Option.isSome_of_eq_some he

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_lookup_dom_i]
theorem heap_bij_inv_lookup_dom_i (p : Prov) (hi hs : HeapState) (d : GSet Int)
    (rem : List Prov) (dq : DFrac) :
    ⊢ heap_bij_inv hi hs rem -∗ p ⤚hi{dq} d -∗ ⌜FiniteMap.dom_set (h_block hi p) = d⌝ := by
  unfold heap_bij_inv
  iintro ⟨hi,-,-⟩ hd
  iapply heapUR_lookup_dom own_heap_i hi p dq d $$ hi hd

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_lookup_dom_s]
theorem heap_bij_inv_lookup_dom_s (p : Prov) (hi hs : HeapState) (d : GSet Int)
    (rem : List Prov) (dq : DFrac) :
    ⊢ heap_bij_inv hi hs rem -∗ p ⤚hs{dq} d -∗ ⌜FiniteMap.dom_set (h_block hs p) = d⌝ := by
  unfold heap_bij_inv
  iintro ⟨-,hs,-⟩ hd
  iapply heapUR_lookup_dom own_heap_s hs p dq d $$ hs hd

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_lookup_block_i]
theorem heap_bij_inv_lookup_block_i (p : Prov) (hi hs : HeapState) (b : GMap Int RecVal)
    (rem : List Prov) (dq : DFrac) :
    ⊢ heap_bij_inv hi hs rem -∗ p ↦∗hi{dq} b -∗ ⌜h_block hi p = b⌝ := by
  unfold heap_bij_inv
  iintro ⟨hi,-,-⟩ hb
  iapply heapUR_lookup_block own_heap_i hi p dq b $$ hi hb

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_lookup_block_s]
theorem heap_bij_inv_lookup_block_s (p : Prov) (hi hs : HeapState) (b : GMap Int RecVal)
    (rem : List Prov) (dq : DFrac) :
    ⊢ heap_bij_inv hi hs rem -∗ p ↦∗hs{dq} b -∗ ⌜h_block hs p = b⌝ := by
  unfold heap_bij_inv
  iintro ⟨-,hs,-⟩ hb
  iapply heapUR_lookup_block own_heap_s hs p dq b $$ hs hb

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_update]
theorem heap_bij_inv_update (hi hs : HeapState) (li ls : Loc) (vi vs : RecVal) (rem : List Prov)
    (hp : ls.1 ∉ rem) (hl : heap_alive hs ls) :
    ⊢ heap_bij_inv hi hs rem -∗ loc_in_bij li ls -∗ val_in_bij vi vs ==∗
      heap_bij_inv (heap_update hi li vi) (heap_update hs ls vs) rem := by
  unfold heap_bij_inv
  iintro ⟨hi,hs,hb⟩ hl hv
  imod heap_in_bij_update hi hs li ls vi vs rem hp hl $$ hi hs hb hl hv with ⟨hi,hs,hb⟩
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_update_in_block_i]
theorem heap_bij_inv_update_in_block_i (hi hs : HeapState) (l : Loc) (v : RecVal)
    (rem : List Prov) (b : GMap Int RecVal) (hl : heap_alive hi l) :
    ⊢ heap_bij_inv hi hs rem -∗ l.1 ↦∗hi b ==∗
      heap_bij_inv (heap_update hi l v) hs rem ∗ l.1 ↦∗hi (<[l.2 := v]>b) := by
  unfold heap_bij_inv
  iintro ⟨hi,hs,hb⟩ hl
  imod heapUR_update_in_block own_heap_i v hi l b hl $$ hi hl with ⟨hi,hl⟩
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_update_in_block_s]
theorem heap_bij_inv_update_in_block_s (hi hs : HeapState) (l : Loc) (v : RecVal)
    (rem : List Prov) (b : GMap Int RecVal) (hl : heap_alive hs l) :
    ⊢ heap_bij_inv hi hs rem -∗ l.1 ↦∗hs b ==∗
      heap_bij_inv hi (heap_update hs l v) rem ∗ l.1 ↦∗hs (<[l.2 := v]>b) := by
  unfold heap_bij_inv
  iintro ⟨hi,hs,hb⟩ hl
  imod heapUR_update_in_block own_heap_s v hs l b hl $$ hs hl with ⟨hs,hl⟩
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_alloc_i]
theorem heap_bij_inv_alloc_i (hi hs : HeapState) (l : Loc) (n : Int) (rem : List Prov)
    (hf : heap_is_fresh hi l) :
    ⊢ heap_bij_inv hi hs rem ==∗
      heap_bij_inv (heap_alloc hi l n) hs rem ∗ l.1 ↦∗hi zero_block n := by
  unfold heap_bij_inv
  iintro ⟨hi,hs,hb⟩
  imod heapUR_alloc own_heap_i hi l n hf $$ hi with ⟨hi,hl⟩
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_alloc_s]
theorem heap_bij_inv_alloc_s (hi hs : HeapState) (l : Loc) (n : Int) (rem : List Prov)
    (hf : heap_is_fresh hs l) :
    ⊢ heap_bij_inv hi hs rem ==∗
      heap_bij_inv hi (heap_alloc hs l n) rem ∗ l.1 ↦∗hs zero_block n := by
  unfold heap_bij_inv
  iintro ⟨hi,hs,hb⟩
  imod heapUR_alloc own_heap_s hs l n hf $$ hs with ⟨hs,hl⟩
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_alloc]
theorem heap_bij_inv_alloc (hi hs : HeapState) (li ls : Loc) (n : Int) (rem : List Prov)
    (fi : heap_is_fresh hi li) (fs : heap_is_fresh hs ls) (hp : ls.1 ∉ rem) :
    ⊢ heap_bij_inv hi hs rem ==∗
      heap_bij_inv (heap_alloc hi li n) (heap_alloc hs ls n) rem ∗ loc_in_bij li ls := by
  iintro h
  imod heap_bij_inv_alloc_i hi hs li n rem fi $$ h with ⟨h,hli⟩
  imod heap_bij_inv_alloc_s _ hs ls n rem fs $$ h with ⟨h,hls⟩
  unfold heap_bij_inv
  icases h with ⟨hi,hs,hb⟩
  imod heap_in_bij_share li ls rem _ _ hp fi.2.1 fs.2.1 $$ hb hli hls [] with ⟨hb,hl⟩
  · iapply bigSepM_bigSepM2_diag _ _
    iapply bigSepM_intro (P := iprop(emp))
    intro k v he
    obtain ⟨rfl,_⟩ := (zero_block_lookup_Some _ _ _).mp he
    exact pure_intro (show (0 : Int) = 0 from rfl)
    itrivial
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_alloc_list]
theorem heap_bij_inv_alloc_list (hi hs hi' hs' : HeapState) (xs : List Int) (lsi lss : List Loc)
    (ai : heap_alloc_list xs lsi hi hi') (as' : heap_alloc_list xs lss hs hs') :
    ⊢ heap_bij_inv hi hs [] ==∗ heap_bij_inv hi' hs' [] ∗
      ([∗list] _i ↦ li;ls ∈ lsi;lss, loc_in_bij li ls) := by
  iintro hb
  iinduction xs generalizing %lsi %lss %hi %hi' %hs %hs' %ai %as' hb with
  | nil =>
    obtain ⟨rfl,rfl⟩ := ai
    obtain ⟨rfl,rfl⟩ := as'
    imodintro
    iframe
    iapply bigSepL2_nil.mpr
    itrivial
  | cons x xs ih =>
    obtain ⟨li,lsi,rfl,fi,ai⟩ := ai
    obtain ⟨ls,lss,rfl,fs,as'⟩ := as'
    rw [bigSepL2_cons.to_eq]
    imod heap_bij_inv_alloc hi hs li ls x [] fi fs (by simp) $$ hb with ⟨hb,$⟩
    iapply ih $$ %lsi %lss %(heap_alloc hi li x) %hi' %(heap_alloc hs ls x) %hs' %ai %as' hb

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_free_i]
theorem heap_bij_inv_free_i (l : Loc) (hi hs : HeapState) (b : GMap Int RecVal) (rem : List Prov) :
    ⊢ heap_bij_inv hi hs rem -∗ l.1 ↦∗hi b ==∗
      heap_bij_inv (heap_free hi l) hs rem ∗ l.1 ↦∗hi ∅ := by
  unfold heap_bij_inv
  iintro ⟨hi,hs,hb⟩ hl
  imod heapUR_free own_heap_i l hi b $$ hi hl with ⟨hi,hl⟩
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_free_s]
theorem heap_bij_inv_free_s (l : Loc) (hi hs : HeapState) (b : GMap Int RecVal) (rem : List Prov) :
    ⊢ heap_bij_inv hi hs rem -∗ l.1 ↦∗hs b ==∗
      heap_bij_inv hi (heap_free hs l) rem ∗ l.1 ↦∗hs ∅ := by
  unfold heap_bij_inv
  iintro ⟨hi,hs,hb⟩ hl
  imod heapUR_free own_heap_s l hs b $$ hs hl with ⟨hs,hl⟩
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_free]
theorem heap_bij_inv_free (hi hs : HeapState) (li ls : Loc) (rem : List Prov) (n : Int)
    (hp : ls.1 ∉ rem) (_hi : li.2 = 0) (hz : ls.2 = 0) (_hr : heap_range hs ls n) :
    ⊢ heap_bij_inv hi hs rem -∗ loc_in_bij li ls ==∗
      heap_bij_inv (heap_free hi li) (heap_free hs ls) rem := by
  unfold heap_bij_inv
  iintro ⟨hi,hs,hb⟩ hl
  imod heap_in_bij_free hi hs li ls rem hp hz $$ hi hs hl hb with ⟨hb,hi,hs⟩
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_free_list]
theorem heap_bij_inv_free_list (hi hs hs' : HeapState) (lis lss : List (Loc × Int))
    (lis' lss' : List Loc) (xsi xss : List Int) (hi₀ hi₀' hs₀ hs₀' : HeapState)
    (hf : heap_free_list lss hs hs') (he : lis.map Prod.snd = lss.map Prod.snd)
    (hei : lis' = lis.map Prod.fst) (hes : lss' = lss.map Prod.fst)
    (ai : heap_alloc_list xsi lis' hi₀ hi₀') (as' : heap_alloc_list xss lss' hs₀ hs₀') :
    ⊢ heap_bij_inv hi hs [] -∗ ([∗list] _i ↦ li;ls ∈ lis';lss', loc_in_bij li ls) ==∗
      ∃ hi', ⌜heap_free_list lis hi hi'⌝ ∗ heap_bij_inv hi' hs' [] := by
  subst lis' lss'
  iintro hb hls
  iinduction lss generalizing %hi %hs %hs' %lis %xsi %xss %hi₀ %hs₀ %hf %he %ai %as' hb hls with
  | nil =>
    have he' : lis = [] := List.map_eq_nil_iff.mp he
    subst lis
    change hs' = hs at hf
    subst hs'
    iclear hls
    imodintro
    iexists hi
    iframe
    ipureintro
    rfl
  | cons a lss ih =>
    rcases a with ⟨ls,z⟩
    obtain _|⟨⟨li,z'⟩,lis⟩ := lis
    · cases he
    simp only [List.map_cons,List.cons.injEq] at he
    obtain ⟨rfl,he⟩ := he
    obtain _|⟨xi,xsi⟩ := xsi
    · cases ai.1
    obtain _|⟨xs,xss⟩ := xss
    · cases as'.1
    obtain ⟨li',lis',hl,fi,ai⟩ := ai
    obtain ⟨ls',lss',hr,fs,as'⟩ := as'
    cases hl
    cases hr
    obtain ⟨_,hr,hf⟩ := hf
    simp only [List.map_cons,bigSepL2_cons.to_eq]
    icases hls with ⟨hl,hls⟩
    ihave %hri : ⌜heap_range hi li z'⌝ $$ [hb hl]
    · unfold heap_bij_inv
      icases hb with ⟨hi,hs,hb⟩
      iapply heap_in_bij_range hi hs li ls z' [] fs.2.1 hr (by simp) $$ hi hs hb hl
    imod heap_bij_inv_free hi hs li ls [] z' (by simp) fi.2.1 fs.2.1 hr $$ hb hl with hb
    imod ih $$ %(heap_free hi li) %(heap_free hs ls) %hs' %lis %xsi %xss
      %(heap_alloc hi₀ li xi) %(heap_alloc hs₀ ls xs) %hf %he %ai %as' hb hls with ⟨%hi',%hf',hb⟩
    imodintro
    iexists hi'
    iframe
    ipureintro
    exact ⟨fi.2.2,hri,hf'⟩

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_share]
theorem heap_bij_inv_share (hi hs : HeapState) (p : Prov) (h : GMap Int RecVal) :
    ⊢ heap_bij_inv hi hs [] -∗ p ↦∗hi h -∗ p ↦∗hs h -∗
      ([∗map] _o ↦ v ∈ h, val_in_bij v v) ==∗
      heap_bij_inv hi hs [] ∗ loc_in_bij (p,0) (p,0) := by
  unfold heap_bij_inv
  iintro ⟨hi,hs,hb⟩ hbi hbs #hv
  imod heap_in_bij_share (p,0) (p,0) [] h h (by simp) rfl rfl $$ hb hbi hbs [] with ⟨hb,hl⟩
  · iapply bigSepM_bigSepM2_diag _ _ $$ hv
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_share_big]
theorem heap_bij_inv_share_big (hi hs : HeapState) (m : GMap Prov (GMap Int RecVal)) :
    ⊢ heap_bij_inv hi hs [] -∗ ([∗map] p ↦ h ∈ m, p ↦∗hi h) -∗
      ([∗map] p ↦ h ∈ m, p ↦∗hs h) -∗
      ([∗map] _p ↦ h ∈ m, [∗map] _o ↦ v ∈ h, val_in_bij v v) ==∗
      heap_bij_inv hi hs [] ∗ ([∗map] p ↦ _h ∈ m, loc_in_bij (p,0) (p,0)) := by
  iintro hb hi hs hv
  iinduction m using LawfulFiniteMap.induction_on generalizing hb hi hs hv with
  | hemp =>
    iclear hi hs hv
    imodintro
    iframe
    iapply bigSepM_empty.mpr
    itrivial
  | hins p b m hp ih =>
    simp only [(bigSepM_insert hp).to_eq]
    icases hi with ⟨hi,hi'⟩
    icases hs with ⟨hs,hs'⟩
    icases hv with ⟨hv,hv'⟩
    imod heap_bij_inv_share hi hs p b $$ hb hi hs hv with ⟨hb,$⟩
    iapply ih $$ hb hi' hs' hv'

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_init]
def rec_heap_bij_init (h₀ : GMap Prov (GMap Int RecVal)) : UPred heap_bijUR :=
  iprop(([∗map] p ↦ v ∈ h₀, p ↦∗hi v) ∗ ([∗map] p ↦ v ∈ h₀, p ↦∗hs v))

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_init_union]
theorem rec_heap_bij_init_union (h₁ h₂ : GMap Prov (GMap Int RecVal)) (hd : h₁ ##ₘ h₂) :
    rec_heap_bij_init (h₁ ∪ₘ h₂) ⊣⊢ rec_heap_bij_init h₁ ∗ rec_heap_bij_init h₂ := by
  unfold rec_heap_bij_init
  erw [(bigSepM_union hd).to_eq,(bigSepM_union hd).to_eq]
  constructor
  · iintro ⟨⟨hi,hj⟩,hs,ht⟩
    iframe
  iintro ⟨⟨hi,hs⟩,hj,ht⟩
  iframe

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_share_init]
theorem heap_bij_inv_share_init (hi hs : HeapState) (f : Ident) (statics : List (Ident × Int)) :
    ⊢ heap_bij_inv hi hs [] -∗ rec_heap_bij_init (fd_init_heap f statics) ==∗
      ([∗list] l ∈ static_locs f statics, loc_in_bij l l) ∗ heap_bij_inv hi hs [] := by
  unfold rec_heap_bij_init
  iintro hb ⟨hi,hs⟩
  imod heap_bij_inv_share_big hi hs _ $$ hb hi hs [] with ⟨hb,hl⟩
  · iapply bigSepM_intro (P := iprop(emp))
    intro p b hp
    obtain ⟨_,_,_,_,rfl⟩ := (fd_init_heap_lookup_Some _ _ _ _).mp hp
    apply bigSepM_intro
    intro i v hv
    obtain ⟨rfl,_⟩ := (zero_block_lookup_Some _ _ _).mp hv
    exact pure_intro (show (0 : Int) = 0 from rfl)
    itrivial
  imodintro
  iframe hb
  have hd : NoDupKeys (List.zipWith (fun p sv => (p,zero_block sv.2)) (static_provs f statics) statics) := by
    unfold NoDupKeys
    rw [List.map_zipWith]
    have hk := List.map_fst_zip (l₁ := static_provs f statics) (l₂ := statics)
      (Nat.le_of_eq (static_provs_length _ f statics))
    rw [List.zip,List.map_zipWith] at hk
    rw [hk]
    exact NoDup_static_provs _ _
  unfold fd_init_heap static_locs
  rw [(bigSepM_ofList hd).to_eq,(bigSepL_zip_with _).to_eq,bigSepL_map]
  iapply bigSepL_impl $$ hl
  imodintro
  iintro %i %p %hp h
  have hlt := ((static_provs_lookup_Some _ _ _ _ _).mp hp).2
  rw [List.getElem?_eq_getElem hlt]
  iexact h

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_share_inits]
theorem heap_bij_inv_share_inits (hi hs : HeapState) (fns : GMap Ident (List (Ident × Int))) :
    ⊢ heap_bij_inv hi hs [] -∗ rec_heap_bij_init (fds_init_heap fns) ==∗
      ([∗map] f ↦ fn ∈ fns, [∗list] l ∈ static_locs f fn, loc_in_bij l l) ∗
        heap_bij_inv hi hs [] := by
  iintro hb hm
  iinduction fns using LawfulFiniteMap.induction_on generalizing %hi %hs hb hm with
  | hemp =>
    iclear hm
    imodintro
    iframe
    iapply bigSepM_empty.mpr
    itrivial
  | hins f fn m hf ih =>
    rw [fds_init_heap_insert f fn m hf,(rec_heap_bij_init_union _ _
      (fds_init_heap_map_disjoint _ _ _ hf)).to_eq,(bigSepM_insert hf).to_eq]
    icases hm with ⟨hf,hm⟩
    imod ih $$ %hi %hs hb hm with ⟨hm,hb⟩
    imod heap_bij_inv_share_init hi hs f fn $$ hb hf with ⟨hf,hb⟩
    imodintro
    iframe

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_init]
theorem heap_bij_init :
    satisfiable iprop(heap_bij_shared_auth ∅ ∗ heap_bij_inv_i ∅ ∗ heap_bij_inv_s ∅) := by
  let sh := HeapView.Auth (.own 1) (PartialMap.map toAgree (∅ : GMap Prov Loc))
  refine satisfiable_init (sh,heapUR_init,heapUR_init) _ ?_ ?_
  · exact ⟨HeapView.auth_one_valid,heapUR_init_valid,heapUR_init_valid⟩
  rw [Prod.mk_split sh,(UPred.ownM_op _ _).to_eq,
    Prod.mk_split heapUR_init,Prod.mk_op_snd,(UPred.ownM_op _ _).to_eq]
  change (heap_bij_shared_auth_raw ∅ ∗ bi_own own_heap_s heapUR_init ∗ bi_own own_heap_i heapUR_init) ⊢ _
  iintro ⟨ha,hs,hi⟩
  imodintro
  ihave hs := heapUR_init_own own_heap_s $$ hs
  ihave hi := heapUR_init_own own_heap_i $$ hi
  unfold heap_bij_shared_auth
  rw [bigSepM_empty.to_eq]
  iframe

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bij_inv_init]
theorem heap_bij_inv_init (bs : GMap Prov (GMap Int RecVal)) :
    satisfiable iprop(heap_bij_inv (heap_from_blocks bs) (heap_from_blocks bs) [] ∗ rec_heap_bij_init bs) := by
  refine satisfiable_bmono _ _ heap_bij_init ?_
  iintro ⟨ha,hi,hs⟩
  imod heapUR_alloc_blocks own_heap_i bs ∅ LawfulSet.disjoint_empty_right $$ hi with ⟨hi,hbi⟩
  imod heapUR_alloc_blocks own_heap_s bs ∅ LawfulSet.disjoint_empty_right $$ hs with ⟨hs,hbs⟩
  rw [Std.LawfulRightIdentity.right_id (op := heap_merge)]
  unfold heap_bij_inv rec_heap_bij_init
  imodintro
  iframe
  iapply heap_in_bij_init $$ ha

end Blocks

section Wrapper

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_pre]
def rec_heap_bij_pre (e : RecEvent) (_s : Unit) : Prepost.{0,0,0} (RecEvent × Unit) heap_bijUR :=
  let vsi := vals_of_event e
  let hi := heap_of_event e
  pp_quant fun vss : List RecVal =>
  pp_quant fun hs : HeapState =>
  pp_star iprop(heap_bij_inv hi hs [] ∗ [∗list] _i ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs)
    (pp_end (event_set_vals_heap e vss hs,()))

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_post]
def rec_heap_bij_post (e : RecEvent) (_s : Unit) : Prepost.{0,0,0} (RecEvent × Unit) heap_bijUR :=
  let vss := vals_of_event e
  let hs := heap_of_event e
  pp_quant fun vsi : List RecVal =>
  pp_quant fun hi : HeapState =>
  pp_star iprop(heap_bij_inv hi hs [] ∗ [∗list] _i ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs)
    (pp_end (event_set_vals_heap e vsi hi,()))

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_trans]
abbrev rec_heap_bij_trans (m : ModTrans.{s,0} rec_event) : ModTrans.{s,0} rec_event :=
  prepost_trans.{0,0,0,0,0,s,0} rec_heap_bij_pre rec_heap_bij_post m

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij]
abbrev rec_heap_bij (h₀ : GMap Prov (GMap Int RecVal)) (m : Module.{s,0} rec_event) :
    Module.{s,0} rec_event :=
  ⟨rec_heap_bij_trans m.m_trans,
    ((SMFilter,m.m_init),((PPOutside,()),uPred_shrink (rec_heap_bij_init h₀)))⟩

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_trefines]
theorem rec_heap_bij_trefines (m m' : Module.{s,0} rec_event) (h₀ : GMap Prov (GMap Int RecVal))
    [VisNoAng m.m_trans] (ht : trefines m m') :
    trefines (rec_heap_bij h₀ m) (rec_heap_bij h₀ m') :=
  prepost_mod_trefines.{0,0,0,0,0,s,0} rec_heap_bij_pre rec_heap_bij_post m m' () (rec_heap_bij_init h₀) ht

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_N]
def rec_heap_bij_N (n : Nat) (h₀ : GMap Prov (GMap Int RecVal)) (m : Module.{s,0} rec_event) :
    Module.{s,0} rec_event :=
  Nat.rec m (fun _ => rec_heap_bij h₀) n

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_N_vis_no_all]
instance rec_heap_bij_N_vis_no_all (n : Nat) (m : Module.{s,0} rec_event) (h₀ : GMap Prov (GMap Int RecVal))
    [VisNoAng m.m_trans] : VisNoAng (rec_heap_bij_N n h₀ m).m_trans := by
  induction n with
  | zero => exact (inferInstance : VisNoAng m.m_trans)
  | succ n ih =>
    change VisNoAng (rec_heap_bij_trans (rec_heap_bij_N n h₀ m).m_trans)
    infer_instance

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_call]
def rec_heap_bij_call (n : Ordinal.{s}) (fns₁ fns₂ : GMap Ident FnDef) (INV : UPred heap_bijUR) : Prop :=
  ∀ n' f es₁' es₂' K₁' K₂' es₁ es₂ vs₁' vs₂' h₁' h₂' b r rf',
    RecExprFill es₁' K₁' (Call (Val (ValFn f)) es₁) →
    RecExprFill es₂' K₂' (Call (Val (ValFn f)) es₂) →
    n' ⊆ n →
    List.Forall₂ (fun e v => e = Val v) es₁ vs₁' →
    List.Forall₂ (fun e v => e = Val v) es₂ vs₂' →
    satisfiable iprop(heap_bij_inv h₁' h₂' [] ∗
      ([∗list] _i ↦ v₁;v₂ ∈ vs₁';vs₂', val_in_bij v₁ v₂) ∗ INV ∗ r ∗ rf') →
    (∀ v₁'' v₂'' h₁'' h₂'' rf'',
      satisfiable iprop(heap_bij_inv h₁'' h₂'' [] ∗ val_in_bij v₁'' v₂'' ∗ INV ∗ r ∗ rf'') →
      Rec (expr_fill K₁' (Val v₁'')) h₁'' () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n', true}
        ((SMProg,Rec (expr_fill K₂' (Val v₂'')) h₂'' () fns₂),((PPInside,()),uPred_shrink rf''))) →
    Rec es₁' h₁' () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n', b}
      ((SMProg,Rec es₂' h₂' () fns₂),((PPInside,()),uPred_shrink rf'))

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_return]
def rec_heap_bij_return (n : Ordinal.{s}) (fns₁ fns₂ : GMap Ident FnDef) (Ki Ks : List ExprEctx)
    (r INV : UPred heap_bijUR) : Prop :=
  ∀ n' v₁ v₂ h₁' h₂' rf' b, n' ⊆ n →
    satisfiable iprop(heap_bij_inv h₁' h₂' [] ∗ val_in_bij v₁ v₂ ∗ INV ∗ r ∗ rf') →
    Rec (expr_fill Ki (Val v₁)) h₁' () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n', b}
      ((SMProg,Rec (expr_fill Ks (Val v₂)) h₂' () fns₂),((PPInside,()),uPred_shrink rf'))

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_call_mono]
theorem rec_heap_bij_call_mono (n n' : Ordinal.{s}) (fns₁ fns₂ : GMap Ident FnDef) (INV : UPred heap_bijUR)
    (hc : rec_heap_bij_call n fns₁ fns₂ INV) (hn : n' ⊆ n) : rec_heap_bij_call n' fns₁ fns₂ INV := by
  intro k f e₁ e₂ K₁ K₂ es₁ es₂ vs₁ vs₂ h₁ h₂ b r rf hi hs hk
  exact hc k f e₁ e₂ K₁ K₂ es₁ es₂ vs₁ vs₂ h₁ h₂ b r rf hi hs (o_le.trans hk hn)

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_return_mono]
theorem rec_heap_bij_return_mono (n n' : Ordinal.{s}) (fns₁ fns₂ : GMap Ident FnDef)
    (K₁ K₂ : List ExprEctx) (r INV : UPred heap_bijUR)
    (hr : rec_heap_bij_return n fns₁ fns₂ K₁ K₂ r INV) (hn : n' ⊆ n) :
    rec_heap_bij_return n' fns₁ fns₂ K₁ K₂ r INV := by
  intro k v₁ v₂ h₁ h₂ rf b hk
  exact hr k v₁ v₂ h₁ h₂ rf b (o_le.trans hk hn)

end Wrapper

section Simulation

private def bijResource (INV : UPred heap_bijUR) (b : Bool) (x y : Unit × UPred heap_bijUR) : Prop :=
  (if b then x.2 ⊣⊢ y.2 else True) ∧ (y.2 ⊢ INV ∗ (INV -∗ y.2))

private instance bijResourceTrans (INV : UPred heap_bijUR) (b : Bool) :
    Trans (bijResource INV b) (bijResource INV b) (bijResource INV b) where
  trans h₁ h₂ := by
    refine ⟨?_,h₂.2⟩
    cases b
    · trivial
    exact BiEntails.trans h₁.1 h₂.1

private abbrev BijWrapped :=
  (SeqMapCase.{s,0} rec_event × RecState.{s}) ×
    (@PPCase.{0,0,s} RecEvent RecEvent × Unit) × uPred_small heap_bijUR

private def bijBody (INV : UPred heap_bijUR) (fns₁ fns₂ : GMap Ident FnDef)
    (n : Ordinal.{s}) (x : RecState.{s}) (y : BijWrapped.{s}) : Prop :=
  ∃ K₁ K₂ f vs₁ vs₂ fn₁ fn₂ r rf,
    y.2.2 = uPred_shrink rf ∧ x.st_fns = fns₁ ∧ y.1.2.st_fns = fns₂ ∧
    fns₁ !! f = some fn₁ ∧ fns₂ !! f = some fn₂ ∧
    x.st_expr = expr_fill K₁ (AllocA fn₁.fd_vars (subst_static f fn₁.fd_static_vars
      (static_labels f (fn₁.fd_static_vars.map Prod.snd) ()) (subst_l fn₁.fd_args vs₁ fn₁.fd_body))) ∧
    y.1.2.st_expr = expr_fill K₂ (AllocA fn₂.fd_vars (subst_static f fn₂.fd_static_vars
      (static_labels f (fn₂.fd_static_vars.map Prod.snd) ()) (subst_l fn₂.fd_args vs₂ fn₂.fd_body))) ∧
    vs₁.length = fn₁.fd_args.length ∧ y.1.1 = SMProg ∧ y.2.1.1 = PPInside ∧
    satisfiable iprop(heap_bij_inv x.st_heap y.1.2.st_heap [] ∗
      ([∗list] _i ↦ v₁;v₂ ∈ vs₁;vs₂, val_in_bij v₁ v₂) ∗ INV ∗ r ∗ rf) ∧
    rec_heap_bij_return n fns₁ fns₂ K₁ K₂ r INV

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_proof]
theorem rec_heap_bij_proof (INV : UPred heap_bijUR) (fns₁ fns₂ : GMap Ident FnDef)
    (h₀ : GMap Prov (GMap Int RecVal))
    (hd : (FiniteMap.dom_set fns₁ : GSet Ident) = FiniteMap.dom_set fns₂)
    (hlen : ∀ f fn₁, fns₁ !! f = some fn₁ → ∃ fn₂, fns₂ !! f = some fn₂ ∧
      fn₁.fd_args.length = fn₂.fd_args.length ∧ fn₁.fd_static_vars = fn₂.fd_static_vars)
    (hinit : ∀ hi hs, ⊢ rec_heap_bij_init h₀ -∗ heap_bij_inv hi hs [] ==∗ INV ∗ heap_bij_inv hi hs [])
    (hfn : ∀ (n : Ordinal.{s}) K₁ K₂ f fn₁ fn₂ (vs₁ vs₂ : List RecVal) h₁ h₂ r rf,
      fns₁ !! f = some fn₁ → fns₂ !! f = some fn₂ →
      vs₁.length = fn₁.fd_args.length → vs₂.length = fn₂.fd_args.length →
      satisfiable iprop(heap_bij_inv h₁ h₂ [] ∗
        ([∗list] _i ↦ v₁;v₂ ∈ vs₁;vs₂, val_in_bij v₁ v₂) ∗ INV ∗ r ∗ rf) →
      rec_heap_bij_call n fns₁ fns₂ INV →
      rec_heap_bij_return n fns₁ fns₂ K₁ K₂ r INV →
      Rec (expr_fill K₁ (AllocA fn₁.fd_vars (subst_static f fn₁.fd_static_vars
        (static_labels f (fn₁.fd_static_vars.map Prod.snd) ()) (subst_l fn₁.fd_args vs₁ fn₁.fd_body))))
        h₁ () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n, false}
        ((SMProg,Rec (expr_fill K₂ (AllocA fn₂.fd_vars (subst_static f fn₂.fd_static_vars
          (static_labels f (fn₂.fd_static_vars.map Prod.snd) ()) (subst_l fn₂.fd_args vs₂ fn₂.fd_body))))
          h₂ () fns₂),((PPInside,()),uPred_shrink rf))) :
    trefines (rec_mod.{s} fns₁) (rec_heap_bij h₀ (rec_mod fns₂)) := by
  refine trefines.trans ?_ (mod_prepost_impl_prop.{0,0,0,0,0,s,0} (rec_mod fns₂)
    rec_heap_bij_pre rec_heap_bij_post () INV (rec_heap_bij_init h₀) ?_)
  case refine_2 =>
    intro e vss hs
    simp only [pp_to_all]
    iintro h₀ ⟨⟨hb,hvs⟩,he⟩
    imod hinit _ _ $$ h₀ hb with ⟨hv,hb⟩
    imodintro
    iframe
  clear hinit
  apply rec_prepost_proof.{s} (bijResource INV)
  · refine ⟨trivial,?_⟩
    iintro hv
    isplitl [hv]
    · iexact hv
    iintro hv
    iexact hv
  · exact fun _ _ h => ⟨BiEntails.rfl,h.2⟩
  · exact fun _ _ _ _ h => ⟨trivial,h.2⟩
  rintro n Ki Ks f fn₁ vs₁ h₁ ⟨⟩ ⟨⟩ r₁ ⟨_,hstat⟩ hf₁ vs₂ h₂ rf hsat
  simp only [vals_of_event,heap_of_event] at hsat
  iSatStart hsat
  iintro ⟨hr,⟨⟨hb,hv⟩,-⟩,hrf⟩
  ihave %hvs := bigSepL2_length $$ hv
  iSatStop hsat
  obtain ⟨fn₂,hf₂,hl,_⟩ := hlen _ _ hf₁
  refine ⟨vs₂,h₂,(),(),fn₂,rfl,hf₂,by trivial,?_⟩
  intro hl₂
  have hl₁ := hvs.trans (hl₂.trans hl.symm)
  refine ⟨hl₁,?_⟩
  rintro ⟨⟩ _ call ret
  refine tsim_remember' (bijBody INV fns₁ fns₂) _ _ _ _ ?_ ?_
  · intro n' hn
    refine ⟨Ki,Ks,f,vs₁,vs₂,fn₁,fn₂,iprop(INV -∗ r₁),rf,rfl,rfl,rfl,hf₁,hf₂,rfl,rfl,
      hl₁,rfl,rfl,?_,?_⟩
    · iSatMono hsat
      dsimp only at hstat
      ihave ⟨hi,hk⟩ := hstat $$ hr
      iframe
    clear hsat
    intro m vi vs hi hs rf' b hm hs'
    refine tsim_mono _ _ _ _ _ _ (ret n' vi vs hi hs () () b () rf' hn ?_) hm
    refine ⟨[vi],hi,r₁,rfl,⟨BiEntails.rfl,hstat⟩,?_⟩
    iSatMono hs'
    iintro ⟨hb,hv,hi,hr,hrf⟩
    simp only [heap_of_event,vals_of_event,bigSepL2_cons.to_eq,bigSepL2_nil.to_eq]
    iframe
    iapply hr $$ hi
  clear hsat
  rintro n' hn loop ⟨ei,hi,⟨⟩,fi⟩ ⟨⟨c,⟨es,hs,⟨⟩,fs⟩⟩,⟨⟨pp,⟨⟩⟩,x⟩⟩ hb
  dsimp only [bijBody] at hb
  obtain ⟨Li,Ls,g,wi,ws,gi,gs,r,rf',rfl,hei,hes,hgi,hgs,rfl,rfl,hwi,rfl,rfl,hsat,hk⟩ := hb
  subst fi fs
  obtain ⟨gs',hg,hlg,_⟩ := hlen g gi hgi
  cases Option.some.inj (hgs.symm.trans hg)
  iSatStart hsat
  iintro ⟨hb,hv,hi,hr,hrf⟩
  ihave %hw := bigSepL2_length $$ hv
  iSatStop hsat
  refine hfn n' Li Ls g gi gs wi ws hi hs r rf' hgi hgs hwi (hw.symm.trans (hwi.trans hlg))
    ?_ ?_ hk
  · iSatMono hsat
    iframe
  clear hsat
  rintro m g' _ _ Ki' Ks' es₁ es₂ wi' ws' hi' hs' b r' rf'' ⟨rfl⟩ ⟨rfl⟩ hm hai has hsat hk'
  have ev (es : List RecExpr) (vs : List RecVal) (h : List.Forall₂ (fun e v => e = Val v) es vs) :
      es = vs.map Val := by
    induction h with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons,h,ih]
  rw [ev _ _ hai,ev _ _ has]
  cases hg : fns₁ !! g' with
  | some gi' =>
    tstep_both
    constructor
    case right => intro he; rw [he] at hg; contradiction
    rintro gi'' ⟨⟩ hgi' _
    cases Option.some.inj (hg.symm.trans hgi')
    obtain ⟨gs',hgs',hlen',_⟩ := hlen _ _ hg
    tstep_trace
    refine .inl ⟨gs',(),hgs',by trivial,?_⟩
    intro hslen
    refine TTraceEnd ?_ .nil
    iSatStart hsat
    iintro ⟨hb,hv,hi,hr,hrf⟩
    ihave %hw' := bigSepL2_length $$ hv
    iSatStop hsat
    have hilen := hw'.trans (hslen.trans hlen'.symm)
    refine ⟨hilen,?_⟩
    apply loop _ _ _ hm
    intro k hkm
    refine ⟨Ki',Ks',g',wi',ws',gi',gs',r',rf'',rfl,rfl,rfl,hg,hgs',rfl,rfl,hilen,rfl,rfl,?_,?_⟩
    · iSatMono hsat
      iframe
    intro k' u v i s rf b hk₁ ht
    exact tsim_mono_to_true _ _ _ _ _ _ (hk' u v i s rf ht) (o_le.trans (o_le.S_S hk₁) hkm)
  | none =>
    have hg₂ : fns₂ !! g' = none := by
      have hu : g' ∉ (FiniteMap.dom_set fns₁ : GSet Ident) := by simp [mem_dom_set,hg]
      rw [hd] at hu
      simpa [mem_dom_set] using hu
    rw [← ev _ _ hai,← ev _ _ has]
    apply call m g' Ki' Ks' es₁ es₂ wi' ws' hi' hs' () () b () rf'' (o_le.trans hm hn) hg hg₂ hai has
    refine ⟨wi',hi',iprop(INV ∗ r'),rfl,⟨trivial,?_⟩,?_,?_⟩
    · dsimp only
      iintro ⟨hi,hr⟩
      isplitl [hi]
      · iexact hi
      iintro hi
      iframe
    · iSatMono hsat
      iintro ⟨hb,hv,hi,hr,hrf⟩
      simp only [vals_of_event,heap_of_event]
      iframe
    clear hsat
    rintro u i ⟨⟩ ⟨⟩ r₅ ⟨he,_⟩ vs s rf hs
    refine ⟨vs[0]?.getD default,s,(),rfl,?_⟩
    apply tsim_mono_b _ _ _ _ true
    apply hk'
    change (INV ∗ r') ⊣⊢ r₅ at he
    iSatMono hs
    rw [← he.to_eq]
    simp only [vals_of_event,heap_of_event]
    iintro ⟨⟨hi,hr⟩,⟨⟨hb,hv⟩,-⟩,hrf⟩
    icases bigSepL2_cons_inv_left.mp $$ hv with ⟨%v,%_,%hvs,hv,-⟩
    subst vs
    simp only [List.getElem?_cons_zero,Option.getD_some]
    iframe

end Simulation

section Properties

private def bijLinkInv (ips : SeqProductCase) (_ _ _ : Unit) (x₁ x₂ x : UPred heap_bijUR)
    (ics₁ ics₂ : List SeqProductCase) : Prop :=
  ics₁ = ics₂ ∧
    match ips with
    | none => x ⊣⊢ x₁ ∗ x₂
    | some SPLeft => x₁ = iprop(x ∗ x₂)
    | some SPRight => x₂ = iprop(x ∗ x₁)

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_combine]
theorem rec_heap_bij_combine (fns₁ fns₂ : GSet Ident) (m₁ m₂ : Module.{s,0} rec_event)
    (h₀₁ h₀₂ h₀ : GMap Prov (GMap Int RecVal)) [VisNoAng m₁.m_trans] [VisNoAng m₂.m_trans]
    (hd : h₀₁ ##ₘ h₀₂) (he : h₀ = h₀₁ ∪ₘ h₀₂) :
    trefines (rec_link fns₁ fns₂ (rec_heap_bij h₀₁ m₁) (rec_heap_bij h₀₂ m₂))
      (rec_heap_bij h₀ (rec_link fns₁ fns₂ m₁ m₂)) := by
  subst h₀
  refine prepost_link.{0,0,0,0,0,s,0,0,0,0,0} bijLinkInv
    rec_heap_bij_pre rec_heap_bij_post rec_heap_bij_pre rec_heap_bij_post
    rec_heap_bij_pre rec_heap_bij_post (rec_link_filter fns₁ fns₂) (rec_link_filter fns₁ fns₂)
    m₁ m₂ () () (rec_heap_bij_init h₀₁) (rec_heap_bij_init h₀₂) (rec_heap_bij_init (h₀₁ ∪ₘ h₀₂))
    [] [] () ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p cs e p' cs' e' ok hr
    cases e <;> simp only [rec_link_filter] at hr <;> grind
  · exact ⟨rfl,rec_heap_bij_init_union _ _ hd⟩
  · rintro ⟨⟩ ⟨⟩ ⟨⟩ x₁ x₂ x cs _ _ cs' e _ ⟨rfl,hx⟩ ⟨rfl,rfl,hr⟩ vs hs x' hsat
    refine ⟨rfl,vs,hs,event_set_vals_heap e vs hs,cs',iprop(x' ∗ x₂),true,?_,rfl,?_,fun _ => ⟨rfl,rfl⟩⟩
    · iSatMono hsat
      rw [hx.to_eq]
      iintro ⟨⟨ha,hb⟩,hy,hx⟩
      iframe
    exact ⟨rfl,rfl,by cases e <;> exact hr⟩

  · rintro ⟨⟩ ⟨⟩ ⟨⟩ x₁ x₂ x cs _ _ cs' e _ ⟨rfl,hx⟩ ⟨rfl,rfl,hr⟩ vs hs x' hsat
    refine ⟨rfl,vs,hs,event_set_vals_heap e vs hs,cs',iprop(x' ∗ x₁),true,?_,rfl,?_,fun _ => ⟨rfl,rfl⟩⟩
    · iSatMono hsat
      rw [hx.to_eq]
      iintro ⟨⟨ha,hb⟩,hy,hx⟩
      iframe
    exact ⟨rfl,rfl,by cases e <;> exact hr⟩
  · rintro ⟨⟩ ⟨⟩ ⟨⟩ _ x₂ x cs _ e _ ⟨rfl,rfl⟩ vs hi cs' _ x' hsat ⟨rfl,rfl,hr⟩
    refine ⟨rfl,vals_of_event e,heap_of_event e,cs',iprop(x ∗ x'),true,?_,?_,fun _ => ⟨rfl,rfl⟩⟩
    · iSatMono hsat
      simp only [heap_of_event_event_set_vals_heap]
      iintro ⟨hx,⟨⟨hb,hv⟩,-⟩,ha,hc⟩
      ihave %hlen := bigSepL2_length $$ hv
      rw [vals_of_event_event_set_vals_heap e vs hi hlen]
      iframe
    exact ⟨by cases e <;> rfl,rfl,by cases e <;> exact hr⟩
  · rintro ⟨⟩ ⟨⟩ ⟨⟩ _ x₂ x cs _ e _ ⟨rfl,rfl⟩ vs hi cs' _ x' hsat ⟨rfl,rfl,hr⟩
    refine ⟨e,cs',true,⟨rfl,rfl,?_⟩,rfl,rfl,vs,hi,iprop(x' ∗ x₂),?_,rfl,rfl,.rfl⟩
    · cases e <;> exact hr
    iSatMono hsat
    iintro ⟨hx,hy,ha,hc⟩
    iframe

  · rintro ⟨⟩ ⟨⟩ ⟨⟩ x₁ _ x cs _ e _ ⟨rfl,rfl⟩ vs hi cs' _ x' hsat ⟨rfl,rfl,hr⟩
    refine ⟨rfl,vals_of_event e,heap_of_event e,cs',iprop(x ∗ x'),true,?_,?_,fun _ => ⟨rfl,rfl⟩⟩
    · iSatMono hsat
      simp only [heap_of_event_event_set_vals_heap]
      iintro ⟨hx,⟨⟨hb,hv⟩,-⟩,ha,hc⟩
      ihave %hlen := bigSepL2_length $$ hv
      rw [vals_of_event_event_set_vals_heap e vs hi hlen]
      iframe
    exact ⟨by cases e <;> rfl,rfl,by cases e <;> exact hr⟩
  · rintro ⟨⟩ ⟨⟩ ⟨⟩ x₁ _ x cs _ e _ ⟨rfl,rfl⟩ vs hi cs' _ x' hsat ⟨rfl,rfl,hr⟩
    refine ⟨e,cs',true,⟨rfl,rfl,?_⟩,rfl,rfl,vs,hi,iprop(x₁ ∗ x'),?_,rfl,rfl,.rfl⟩
    · cases e <;> exact hr
    iSatMono hsat
    iintro ⟨hx,hy,ha,hc⟩
    iframe

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_sim_call_bind]
theorem rec_heap_bij_sim_call_bind (args : List RecExpr) (vs' ws' : List RecVal) (es ei : RecExpr)
    (Ks Ki : List ExprEctx) (vss vsi : GMap Ident RecVal) (vfi vfs : RecVal)
    (n : Ordinal.{s}) (b : Bool) (hi hs : HeapState) (fns₁ fns₂ : GMap Ident FnDef)
    (rf r INV : UPred heap_bijUR)
    [hfi : RecExprFill ei Ki (Call (Val vfi) (vs'.map Val ++ args.map (subst_map vsi)))]
    [hfs : RecExprFill es Ks (Call (Val vfs) (ws'.map Val ++ args.map (subst_map vss)))]
    (hsat : satisfiable iprop(heap_bij_inv hi hs [] ∗ ([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗
      ([∗list] _i ↦ v;w ∈ vs';ws', val_in_bij v w) ∗ val_in_bij vfi vfs ∗ INV ∗ r ∗ rf))
    (_hd : (FiniteMap.dom_set vss : GSet Ident) ⊆ FiniteMap.dom_set vsi)
    (hc : rec_heap_bij_call n fns₁ fns₂ INV)
    (hk : ∀ (vs ws : List RecVal) hi' hs' b' n' rf' f, n' ⊆ n →
      satisfiable iprop(heap_bij_inv hi' hs' [] ∗ ([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗
        ([∗list] _i ↦ v;w ∈ vs' ++ vs;ws' ++ ws, val_in_bij v w) ∗ INV ∗ r ∗ rf') →
      Rec (expr_fill Ki (Call (Val (ValFn f)) ((vs' ++ vs).map Val))) hi' () fns₁
        ⪯{rec_trans, rec_heap_bij_trans rec_trans, n', b'}
        ((SMProg,Rec (expr_fill Ks (Call (Val (ValFn f)) ((ws' ++ ws).map Val))) hs' () fns₂),
          ((PPInside,()),uPred_shrink rf')))
    (ha : ∀ e ∈ args, ∀ es ei hi hs (n : Ordinal.{s}) b Ki Ks r rf,
      RecExprFill es Ks (subst_map vss e) → RecExprFill ei Ki (subst_map vsi e) →
      rec_heap_bij_call n fns₁ fns₂ INV →
      satisfiable iprop(heap_bij_inv hi hs [] ∗ ([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ INV ∗ r ∗ rf) →
      rec_heap_bij_return n fns₁ fns₂ Ki Ks r INV →
      Rec ei hi () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n, b}
        ((SMProg,Rec es hs () fns₂),((PPInside,()),uPred_shrink rf))) :
    Rec ei hi () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n, b}
      ((SMProg,Rec es hs () fns₂),((PPInside,()),uPred_shrink rf)) := by
  obtain ⟨rfl⟩ := hfi
  obtain ⟨rfl⟩ := hfs
  induction args generalizing n b vs' ws' hs hi rf with
  | nil =>
    specialize hk [] []
    simp only [List.map_nil,List.append_nil] at hk ⊢
    tstep_s
    rintro f rfl
    iSatStart hsat
    iintro ⟨hb,hm,hvs,hf,hi,hr,hrf⟩
    ihave %he := bijScalar _ _ (by intro a b e; cases e) $$ hf
    subst vfi
    iSatStop hs'
    apply hk hi hs b n rf f (o_le.refl _)
    iSatMono hs'
    iframe
  | cons e args ih =>
    let X := iprop(([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ ([∗list] _i ↦ v;w ∈ vs';ws', val_in_bij v w) ∗
      val_in_bij vfi vfs ∗ r)
    refine ha e List.mem_cons_self _ _ hi hs n b _ _ X rf
      (rec_expr_fill_expr_fill _ Ks _ _ (he := rec_expr_fill_expr_fill _
        [CallCtx vfs ws' (args.map (subst_map vss))] _ _ (he := rec_expr_fill_end _)))
      (rec_expr_fill_expr_fill _ Ki _ _ (he := rec_expr_fill_expr_fill _
        [CallCtx vfi vs' (args.map (subst_map vsi))] _ _ (he := rec_expr_fill_end _))) hc ?_ ?_
    · iSatMono hsat
      iintro ⟨hb,#hm,#hvs,hf,hi,hr,hrf⟩
      unfold X
      iframe hb hm hvs hf hi hr hrf
    clear hsat
    intro n' v w hi' hs' rf' b' hn hs
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    have happ (xs : List RecVal) (x : RecVal) (l : List RecExpr) :
        xs.map Val ++ Val x :: l = (xs ++ [x]).map Val ++ l := by simp
    rw [happ,happ]
    refine ih (vs' ++ [v]) (ws' ++ [w]) n' b' hi' hs' rf' ?_
      (rec_heap_bij_call_mono n n' _ _ _ hc hn) ?_ (fun y hy => ha y (List.mem_cons_of_mem _ hy))
    · iSatMono hs
      unfold X
      iintro ⟨hb,hv,hi,⟨hm,hvs,hf,hr⟩,hrf⟩
      iframe
      iapply bigSepL2_nil.mpr
      itrivial
    intro vs ws hi'' hs'' b'' n'' rf'' f hn' hs
    simp only [List.append_assoc] at hs ⊢
    exact hk (v::vs) (w::ws) hi'' hs'' b'' n'' rf'' f (o_le.trans hn' hn) hs

end Properties

section Reflexivity

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_sim_refl_static]
theorem rec_heap_bij_sim_refl_static (INV : UPred heap_bijUR) (vss vsi : GMap Ident RecVal)
    (e es ei : RecExpr) (hi hs : HeapState) (n : Ordinal.{s}) (b : Bool) (Ki Ks : List ExprEctx)
    (fns₁ fns₂ : GMap Ident FnDef) (r rf : UPred heap_bijUR)
    [hfs : RecExprFill es Ks (subst_map vss e)] [hfi : RecExprFill ei Ki (subst_map vsi e)]
    (hd : (FiniteMap.dom_set vss : GSet Ident) ⊆ FiniteMap.dom_set vsi)
    (hc : rec_heap_bij_call n fns₁ fns₂ INV) (hk : rec_heap_bij_return n fns₁ fns₂ Ki Ks r INV)
    (ht : is_static_expr false e)
    (hsat : satisfiable iprop(heap_bij_inv hi hs [] ∗ ([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ INV ∗ r ∗ rf)) :
    Rec ei hi () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n, b}
      ((SMProg,Rec es hs () fns₂),((PPInside,()),uPred_shrink rf)) := by
  induction e using expr_ind generalizing vss vsi es ei hi hs n b Ki Ks r rf
  all_goals obtain ⟨rfl⟩ := hfs; obtain ⟨rfl⟩ := hfi
  case alloc | free | ret | wait => cases ht
  case var x =>
    simp only [subst_map]
    cases he : vss !! x with
    | none => tstep_s
    | some v =>
      obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp
        (mem_dom_set.mp (hd x (mem_dom_set.mpr (Option.isSome_of_eq_some he))))
      rw [hw]
      apply hk _ _ _ _ _ _ b (o_le.refl _)
      iSatMono hsat
      iintro ⟨hb,hm,hi,hr,hrf⟩
      iframe hb hi hr hrf
      iapply bigSepM2_lookup hw he $$ hm
  case val v =>
    simp only [subst_map]
    apply hk _ _ _ _ _ _ b (o_le.refl _)
    iSatMono hsat
    iintro ⟨hb,-,hi,hr,hrf⟩
    iframe
    cases v <;> try cases ht
    all_goals simp only [val_in_bij]; ipureintro; trivial
  case bin e₁ op e₂ ih₁ ih₂ =>
    simp only [is_static_expr,Bool.and_eq_true] at ht
    simp only [subst_map]
    refine ih₁ vss vsi _ _ hi hs n b _ _
      iprop(([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ r) rf hd hc ?_ ht.1 ?_
    case refine_2 =>
      iSatMono hsat
      iintro ⟨hb,#hm,hi,hr,hrf⟩
      iframe hb hm hi hr hrf
    clear hsat
    intro n' vi vs hi' hs' rf' b' hn hs
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    refine ih₂ vss vsi _ _ hi' hs' n' b' _ _
      iprop(([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ val_in_bij vi vs ∗ r)
      rf' hd (rec_heap_bij_call_mono _ _ _ _ _ hc hn) ?_ ht.2 ?_
    case refine_2 =>
      iSatMono hs
      iintro ⟨hb,#hv,hi,⟨#hm,hr⟩,hrf⟩
      iframe hb hm hv hi hr hrf
    clear hs
    intro n'' wi ws hi'' hs'' rf'' b'' hn' hs
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    tstep_s
    intro w hw
    iSatStart hs
    iintro ⟨hb,hw',hi,⟨-,hv,hr⟩,hrf⟩
    ihave ⟨%u,%hu,hu'⟩ := eval_binop_bij op vs ws vi wi w hw $$ hv hw'
    iSatStop hs'
    tstep_i
    refine ⟨u,hu,?_⟩
    apply hk _ _ _ _ _ _ _ (o_le.trans hn' hn)
    iSatMono hs'
    iframe

  case load e ih =>
    simp only [is_static_expr] at ht
    simp only [subst_map]
    refine ih vss vsi _ _ hi hs n b _ _
      iprop(([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ r) rf hd hc ?_ ht ?_
    case refine_2 =>
      iSatMono hsat
      iintro ⟨hb,#hm,hi,hr,hrf⟩
      iframe hb hm hi hr hrf
    clear hsat
    intro n' vi vs hi' hs' rf' b' hn hs
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    tstep_s
    rintro l ⟨⟩ v' rfl hl
    iSatStart hs
    iintro ⟨hb,hv,hi,⟨-,hr⟩,hrf⟩
    cases vi <;> try (simp only [val_in_bij]; icases hv with %h; contradiction)
    rename_i li t
    rw [show val_in_bij (ValLoc li t) (ValLoc l ()) = loc_in_bij li l from rfl]
    ihave ⟨%w,%hw,#hw'⟩ := heap_bij_inv_lookup hi' hs' li l v' [] hl (by simp) $$ hb hv
    iSatStop hs'
    tstep_i
    refine ⟨w,hw,?_⟩
    apply hk _ _ _ _ _ _ _ hn
    iSatMono hs'
    iframe hb hi hr hrf hw'
  case store e₁ e₂ ih₁ ih₂ =>
    simp only [is_static_expr,Bool.and_eq_true] at ht
    simp only [subst_map]
    refine ih₁ vss vsi _ _ hi hs n b _ _
      iprop(([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ r) rf hd hc ?_ ht.1 ?_
    case refine_2 =>
      iSatMono hsat
      iintro ⟨hb,#hm,hi,hr,hrf⟩
      iframe hb hm hi hr hrf
    clear hsat
    intro n' vi vs hi' hs' rf' b' hn hs
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    refine ih₂ vss vsi _ _ hi' hs' n' b' _ _
      iprop(([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ val_in_bij vi vs ∗ r)
      rf' hd (rec_heap_bij_call_mono _ _ _ _ _ hc hn) ?_ ht.2 ?_
    case refine_2 =>
      iSatMono hs
      iintro ⟨hb,#hv,hi,⟨#hm,hr⟩,hrf⟩
      iframe hb hm hv hi hr hrf
    clear hs
    intro n'' wi ws hi'' hs'' rf'' b'' hn' hs
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    tstep_s
    rintro l ⟨⟩ rfl hl
    iSatStartBupd hs
    iintro ⟨hb,#hw,hi,⟨-,hv,hr⟩,hrf⟩
    cases vi <;> try (simp only [val_in_bij]; icases hv with %h; contradiction)
    rename_i li t
    rw [show val_in_bij (ValLoc li t) (ValLoc l ()) = loc_in_bij li l from rfl]
    ihave %ha := heap_bij_inv_alive hi'' hs'' li l [] hl (by simp) $$ hb hv
    imod heap_bij_inv_update hi'' hs'' li l wi ws [] (by simp) hl $$ hb hv hw with hb
    imodintro
    iSatStop hs'
    tstep_i
    refine ⟨ha,?_⟩
    apply hk _ _ _ _ _ _ _ (o_le.trans hn' hn)
    iSatMono hs'
    iframe hb hi hr hrf hw
  case cond e e₁ e₂ ih ih₁ ih₂ =>
    simp only [is_static_expr,Bool.and_eq_true] at ht
    simp only [subst_map]
    refine ih vss vsi _ _ hi hs n b _ _
      iprop(([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ r) rf hd hc ?_ ht.1.1 ?_
    case refine_2 =>
      iSatMono hsat
      iintro ⟨hb,#hm,hi,hr,hrf⟩
      iframe hb hm hi hr hrf
    clear hsat
    intro n' vi vs hi' hs' rf' b' hn hs
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    tstep_s
    rintro cond rfl
    iSatStart hs
    iintro ⟨hb,hv,hi,⟨hm,hr⟩,hrf⟩
    ihave %he := bijScalar _ _ (by intro a b e; cases e) $$ hv
    subst vi
    iSatStop hsok
    tstep_i
    cases cond <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · refine ih₂ vss vsi _ _ hi' hs' n' true Ki Ks r rf' hd (rec_heap_bij_call_mono _ _ _ _ _ hc hn)
        (rec_heap_bij_return_mono _ _ _ _ _ _ _ _ hk hn) ht.2 ?_
      iSatMono hsok
      iframe
    refine ih₁ vss vsi _ _ hi' hs' n' true Ki Ks r rf' hd (rec_heap_bij_call_mono _ _ _ _ _ hc hn)
      (rec_heap_bij_return_mono _ _ _ _ _ _ _ _ hk hn) ht.1.2 ?_
    iSatMono hsok
    iframe
  case letE x e₁ e₂ ih₁ ih₂ =>
    simp only [is_static_expr,Bool.and_eq_true] at ht
    simp only [subst_map]
    refine ih₁ vss vsi _ _ hi hs n b _ _
      iprop(([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ r) rf hd hc ?_ ht.1 ?_
    case refine_2 =>
      iSatMono hsat
      iintro ⟨hb,#hm,hi,hr,hrf⟩
      iframe hb hm hi hr hrf
    clear hsat
    intro n' vi vs hi' hs' rf' b' hn hs
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    tstep_s
    tstep_i
    rw [← subst_subst_map_delete,← subst_subst_map_delete]
    refine ih₂ (<[x := vs]>vss) (<[x := vi]>vsi) _ _ hi' hs' n' true Ki Ks r rf' ?_
      (rec_heap_bij_call_mono _ _ _ _ _ hc hn) (rec_heap_bij_return_mono _ _ _ _ _ _ _ _ hk hn) ht.2 ?_
    · intro y hy
      rw [mem_dom_set,get?_insert_isSome] at hy ⊢
      exact hy.imp_right fun h => ⟨h.1,mem_dom_set.mp (hd y (mem_dom_set.mpr h.2))⟩
    iSatMono hs
    iintro ⟨hb,hv,hi,⟨hm,hr⟩,hrf⟩
    iframe hb hi hr hrf
    iapply bigSepM2_insert_elim (Φ := fun _ => val_in_bij) (i := x) $$ hv hm

  case call e args ih ihargs =>
    simp only [is_static_expr,is_static_expr_allArgs,List.all_eq_true,Bool.and_eq_true] at ht
    simp only [subst_map,subst_map_mapArgs]
    refine ih vss vsi _ _ hi hs n b _ _
      iprop(([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ r) rf hd hc ?_ ht.1 ?_
    case refine_2 =>
      iSatMono hsat
      iintro ⟨hb,#hm,hi,hr,hrf⟩
      iframe hb hm hi hr hrf
    clear hsat
    intro n' vi vs hi' hs' rf' b' hn hs
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    refine @rec_heap_bij_sim_call_bind args [] [] _ _ Ks Ki vss vsi vi vs n' b' hi' hs'
      fns₁ fns₂ rf' r INV (rec_expr_fill_expr_fill _ Ki _ _ (he := rec_expr_fill_end _))
      (rec_expr_fill_expr_fill _ Ks _ _ (he := rec_expr_fill_end _)) ?_ hd (rec_heap_bij_call_mono _ _ _ _ _ hc hn) ?_ ?_
    · iSatMono hs
      iintro ⟨hb,hv,hi,⟨hm,hr⟩,hrf⟩
      simp only [bigSepL2_nil.to_eq]
      iframe
    · clear hs
      intro vs ws hi'' hs'' b'' n'' rf'' f hn' hsat
      simp only [List.nil_append] at hsat ⊢
      have hall (xs : List RecVal) : List.Forall₂ (fun e v => e = Val v) (xs.map Val) xs := by
        induction xs with
        | nil => exact .nil
        | cons _ _ ih => exact .cons rfl ih
      refine hc n'' f _ _ Ki Ks (vs.map Val) (ws.map Val) vs ws hi'' hs'' b'' r rf''
        inferInstance inferInstance (o_le.trans hn' hn) (hall vs) (hall ws) ?_ ?_
      · iSatMono hsat
        iintro ⟨hb,-,hv,hi,hr,hrf⟩
        iframe
      intro u v i s rf hs
      exact hk _ _ _ _ _ _ true (o_le.trans hn' hn) hs
    intro x hx es ei hi hs n b Ki Ks r rf hfs hfi hc hs' hk
    exact @ihargs x hx vss vsi es ei hi hs n b Ki Ks r rf hfs hfi hd hc hk (ht.2 x hx) hs'

end Reflexivity

section ReflexiveWrapper

private theorem localsVal (li ls : List Loc) (ti ts : List label)
    (hi : li.length = ti.length) (hs : ls.length = ts.length) (he : li.length = ls.length) :
    ([∗list] _k ↦ i;s ∈ li;ls, loc_in_bij i s) ⊢
      [∗list] _k ↦ i;s ∈ List.zipWith ValLoc li ti;List.zipWith ValLoc ls ts, val_in_bij i s := by
  rw [(bigSepL2_forall (fun _ _ _ => inferInstance)).to_eq,
    (bigSepL2_forall (fun _ _ _ => inferInstance)).to_eq]
  iintro h
  isplit
  · ipureintro
    simp only [List.length_zipWith]
    omega
  iintro %k %x %y %hx %hy
  icases h with ⟨-,hh⟩
  rw [List.getElem?_zipWith] at hx hy
  split at hx <;> try contradiction
  split at hy <;> try contradiction
  cases hx
  cases hy
  simp only [val_in_bij]
  iapply hh $$ %k %_ %_ %_ %_ <;> assumption

private theorem staticVal (ls : List Loc) (ts : List label) (he : ls.length = ts.length) :
    ([∗list] l ∈ ls, loc_in_bij l l) ⊢
      [∗list] _k ↦ i;s ∈ List.zipWith ValLoc ls ts;List.zipWith ValLoc ls ts, val_in_bij i s := by
  iintro h
  iapply bigSepL_sepL2_diag
  rw [(big_sepL_zip_with_same_length _ _ _ _ he).to_eq]
  simp only [val_in_bij]
  iapply bigSepL2_const_sepL_left.mpr
  isplit
  · ipureintro
    exact he
  iexact h

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_refl]
theorem rec_heap_bij_refl (fns : GMap Ident FnDef) :
    trefines (rec_mod.{s} fns) (rec_heap_bij (fds_init_heap (PartialMap.map fd_static_vars fns)) (rec_mod fns)) := by
  let INV := iprop([∗map] f ↦ fn ∈ fns, [∗list] l ∈ static_locs f fn.fd_static_vars, loc_in_bij l l)
  refine rec_heap_bij_proof INV fns fns _ rfl (fun _ _ hf => ⟨_,hf,rfl,rfl⟩) ?_ ?_
  · intro hi hs
    iintro hinit hb
    imod heap_bij_inv_share_inits _ _ _ $$ hb hinit with ⟨hs,hb⟩
    imodintro
    unfold INV
    rw [IrisAdapter.bigSepM_fmap]
    iframe
  intro n Ki Ks f fn fn' vs ws hi hs r rf hf hf' hv hw hsat hc hk
  cases Option.some.inj (hf.symm.trans hf')
  rw [subst_l_subst_map _ _ _ hv.symm,subst_l_subst_map _ _ _ hw.symm]
  tstep_s
  let sizes := fn.fd_vars.map Prod.snd
  let ls := heap_fresh_list sizes ∅ hs
  let ts := sizes.map (fun _ => ())
  obtain ⟨hs',as'⟩ := heap_alloc_list_fresh sizes ∅ hs
  have hls : label_state_alloc_list sizes ls ts () () := label_state_alloc_list_default sizes ls
  refine ⟨ls,ts,hs',(),as',hls,?_⟩
  intro hp
  tstep_i
  rintro li ti hi' ⟨⟩ ai hli
  refine ⟨hp,?_⟩
  have hsn : sizes.length = ls.length := heap_alloc_list_length _ ls _ _ as'
  have hin : sizes.length = li.length := heap_alloc_list_length _ _ _ _ ai
  have hst : sizes.length = ts.length := label_state_alloc_list_length _ _ _ _ _ hls hsn
  have hit : sizes.length = ti.length := label_state_alloc_list_length _ _ _ _ _ hli hin
  have hsl : (static_locs f fn.fd_static_vars).length =
      (static_labels f (fn.fd_static_vars.map Prod.snd) ()).length := by
    rw [static_locs,List.length_map,static_provs_length,static_labels_length,List.length_map]
  have hsize : sizes.length = fn.fd_vars.length := List.length_map _
  have hsta : (static_locs f fn.fd_static_vars).length = fn.fd_static_vars.length := by
    rw [static_locs,List.length_map,static_provs_length]
  simp only [subst_static,List.nil_append]
  simp (disch := first | omega | simp only [List.length_map,List.length_zipWith]; omega) only
    [subst_l_subst_map,← subst_map_subst_map]
  refine @rec_heap_bij_sim_refl_static INV _ _ fn.fd_body _ _ hi' hs' n true
    _ _ fns fns
    iprop(([∗list] _k ↦ i;s ∈ li;ls, loc_in_bij i s) ∗ r) rf
    (rec_expr_fill_expr_fill _ Ks _ _ (he := rec_expr_fill_FreeA _ _ _ _ (he := rec_expr_fill_end _)))
    (rec_expr_fill_expr_fill _ Ki _ _ (he := rec_expr_fill_FreeA _ _ _ _ (he := rec_expr_fill_end _)))
    ?_ hc ?_ fn.fd_static ?_
  · simp (disch := first | omega | simp only [List.length_map,List.length_zipWith]; omega) only
      [dom_union_L,dom_list_to_map_L,List.map_fst_zip]
    exact fun _ h => h
  · clear hsat
    intro n' u v i s rf' b hn hsat
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    tstep_s
    rintro s' ⟨⟩ hfree _
    tstep_i
    iSatStartBupd hsat
    iintro ⟨hb,hv,hi,⟨hl,hr⟩,hrf⟩
    imod heap_bij_inv_free_list i s s' (li.zip sizes) (ls.zip sizes) li ls sizes sizes hi hi' hs hs'
      hfree (by rw [List.map_snd_zip (Nat.le_of_eq hin),List.map_snd_zip (Nat.le_of_eq hsn)])
      (List.map_fst_zip (Nat.le_of_eq hin.symm)).symm (List.map_fst_zip (Nat.le_of_eq hsn.symm)).symm ai as' $$ hb hl with ⟨%i',%hf',hb⟩
    imodintro
    iSatStop hsok
    refine ⟨i',(),hf',by trivial,?_⟩
    apply hk _ _ _ _ _ _ _ hn
    iSatMono hsok
    iframe
  iSatMonoBupd hsat
  iintro ⟨hb,hvs,#hi,hr,hrf⟩
  imod heap_bij_inv_alloc_list hi hs hi' hs' sizes li ls ai as' $$ hb with ⟨hb,#hl⟩
  imodintro
  simp only [← list_to_map_app]
  iframe hb hi hl hr hrf
  iapply big_sepM2_list_to_map_2 _ _ val_in_bij inferInstance _
  · simp (disch := first | omega | simp only [List.length_map,List.length_zipWith]; omega) only
      [List.map_append,List.map_fst_zip]
  simp (disch := first | omega | simp only [List.length_map,List.length_zipWith]; omega) only
    [List.map_append,List.map_snd_zip]
  rw [List.append_assoc,List.append_assoc]
  iapply bigSepL2_app_wand $$ hvs []
  iapply bigSepL2_app_wand $$ [] []
  · iapply staticVal _ _ hsl
    unfold INV
    iapply bigSepM_lookup hf $$ hi
  iapply localsVal li ls ti ts (hin.symm.trans hit) (hsn.symm.trans hst)
    (hin.symm.trans hsn) $$ hl

end ReflexiveWrapper

section Adequacy

private def bijClosed (hinit : GMap Prov (GMap Int RecVal)) (h : HeapState)
    (m : Module.{s,0} rec_event) (_ : Ordinal.{s})
    (x : (rec_closed h (rec_heap_bij hinit m)).m_trans.m_state)
    (y : (rec_closed h m).m_trans.m_state) : Prop :=
  ∃ rr, x.1.2.2.2 = uPred_shrink rr ∧ x.1.2.1.2 = y.1.2 ∧ x.2 = y.2 ∧
    ((x.2 = RCStart h ∧ x.1.2.1.1 = SMFilter ∧ x.1.2.2.1.1 = PPOutside ∧ x.1.1 = y.1.1 ∧
      y.1.1 = SMFilter ∧ rr = rec_heap_bij_init hinit) ∨
     (((∃ e, x.1.2.1.1 = SMProgRecv e ∧ y.1.1 = SMProgRecv e) ∨
       (x.1.2.1.1 = SMProg ∧ y.1.1 = SMProg)) ∧
       x.1.1 = SMProg ∧ x.2 = RCRunning ∧ x.1.2.2.1.1 = PPInside))

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_rec_closed]
theorem rec_heap_bij_rec_closed (hinit bs : GMap Prov (GMap Int RecVal)) (m : Module.{s,0} rec_event)
    (hh : PartialMap.submap hinit bs) :
    let h := heap_from_blocks bs
    trefines (rec_closed h (rec_heap_bij hinit m)) (rec_closed h m) := by
  intro h
  apply tsim_implies_trefines
  intro n
  refine tsim_remember (bijClosed hinit h m) _ _ _ _ ?_ (fun _ _ _ _ _ h => h) ?_
  · exact ⟨_,rfl,rfl,rfl,.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  rintro n' _ loop ⟨⟨c₁,⟨⟨cf,s₁⟩,⟨⟨pp,⟨⟩⟩,x⟩⟩⟩,t₁⟩ ⟨⟨c₂,s₂⟩,t₂⟩ hb
  dsimp only [bijClosed] at hb
  obtain ⟨rr,rfl,rfl,rfl,hb⟩ := hb
  simp only [rec_closed,rec_closed_filter,seq_map_mod,rec_heap_bij]
  rcases hb with ⟨rfl,rfl,rfl,he,rfl,rfl⟩|⟨hr,rfl,rfl,rfl⟩
  · subst c₁
    tstep_i
    apply steps_impl_step_end
    intro ev Q hstep
    cases hstep
    rename_i f vs
    refine ⟨_,rfl,?_⟩
    tstep_s
    refine ⟨some (SMEEmit (ERCStart f vs)),rfl,?_⟩
    apply steps_spec_step_end _ _ _ _ _ RCStartS
    rintro _ rfl
    tstep_i
    apply steps_impl_step_end
    intro ev Q hstep
    cases hstep
    refine ⟨_,rfl,?_⟩
    tstep_s
    refine ⟨some (SMEReturn (¿ERCall f (vs.map ValNum) h ())),?_⟩
    apply steps_spec_step_end _ _ _ _ _ RCRecvStartS
    rintro _ rfl
    tstep_i
    intro ev he
    cases he
    tstep_i
    simp only [rec_heap_bij_pre,pp_to_ex,heap_of_event,vals_of_event,event_set_vals_heap]
    refine ⟨vs.map ValNum,h,iprop(True),?_,?_⟩
    · refine satisfiable_mono _ _ (heap_bij_inv_init bs) ?_
      unfold rec_heap_bij_init
      iintro ⟨hb,hi,hs⟩
      iframe hb
      isplitl [hi hs]
      · isplitl [hi]
        · iapply bigSepM_subseteq hh $$ hi
        iapply bigSepM_subseteq hh $$ hs
      simp only [(bigSepL2_map_left _).to_eq,(bigSepL2_map_right _).to_eq]
      iapply bigSepL2_intro
      isplit
      · ipureintro
        rfl
      imodintro
      iintro %k %x %y %hx %hy
      obtain rfl := Option.some.inj (hx.symm.trans hy)
      simp only [val_in_bij]
      ipureintro
      trivial
    apply loop _ _ _ (o_le.refl _)
    exact ⟨_,rfl,rfl,rfl,.inr ⟨.inl ⟨_,rfl,rfl⟩,rfl,rfl,rfl⟩⟩
  rcases hr with ⟨e,rfl,rfl⟩|⟨rfl,rfl⟩
  · tstep_both
    apply steps_impl_step_end
    intro ev Q hstep
    cases ev with
    | some e' =>
      rintro rfl
      tstep_trace
      refine ⟨some e,rfl,?_⟩
      apply steps_spec_step_end _ _ _ _ _ hstep
      intro y hy
      refine TTraceEnd ?_ .nil
      refine ⟨y,hy,?_⟩
      apply loop _ _ _ (o_le.refl _)
      exact ⟨_,rfl,rfl,rfl,.inr ⟨.inr ⟨rfl,rfl⟩,rfl,rfl,rfl⟩⟩
    | none =>
      tstep_trace
      refine ⟨none,?_⟩
      apply steps_spec_step_end _ _ _ _ _ hstep
      intro y hy
      refine TTraceEnd ?_ .nil
      refine ⟨y,hy,?_⟩
      apply loop _ _ _ (o_le.refl _)
      exact ⟨_,rfl,rfl,rfl,.inr ⟨.inl ⟨_,rfl,rfl⟩,rfl,rfl,rfl⟩⟩
  tstep_both
  apply steps_impl_step_end
  intro ev Q hstep
  tstep_trace
  refine ⟨ev,?_⟩
  apply steps_spec_step_end _ _ _ _ _ hstep
  intro y hy
  cases ev with
  | none =>
    refine TTraceEnd ?_ .nil
    refine ⟨y,hy,?_⟩
    apply loop _ _ _ (o_le.refl _)
    exact ⟨_,rfl,rfl,rfl,.inr ⟨.inr ⟨rfl,rfl⟩,rfl,rfl,rfl⟩⟩
  | some e =>
    refine TTraceEnd ?_ .nil
    refine ⟨y,hy,?_⟩
    tstep_i
    intro hd
    simp only [rec_heap_bij_post,pp_to_all]
    intro vs hi r hs
    tstep_both
    apply steps_impl_step_end
    obtain ⟨d,e⟩ := e
    change d = _ at hd
    subst d
    intro ev R hclosed
    cases hclosed <;> intro he
    · cases e <;> simp only [event_set_vals_heap] at he <;> cases he
      rename_i f t w g
      tstep_trace
      refine ⟨some (SMERecv (Outgoing,ERCall f w g t)),rfl,?_⟩
      apply steps_spec_step_end _ _ _ _ _ RCRunningS
      rintro _ rfl
      refine TTraceEnd ?_ .nil
      refine ⟨_,rfl,?_⟩
      tstep_both
      apply steps_impl_step_end
      intro ev Q hstep
      cases hstep
      tstep_trace
      refine ⟨none,?_⟩
      apply steps_spec_step_end _ _ _ _ _ RCRecvCall1S
      rintro _ ⟨zs,rfl,rfl⟩
      refine TTraceEnd ?_ .nil
      simp only [heap_of_event,vals_of_event] at hs
      iSatStart hs
      iintro ⟨hr,⟨⟨hb,hv⟩,-⟩,hrr⟩
      ihave %hev := big_sepL2_ValNum_inv_r _ _ $$ hv
      subst vs
      iSatStop hsat
      refine ⟨_,⟨zs,rfl,rfl⟩,?_⟩
      tstep_i
      apply steps_impl_step_end
      intro ev R hc
      cases hc
      rename_i rv
      refine ⟨_,rfl,?_⟩
      tstep_s
      refine ⟨some (SMEEmit (ERCCall f zs rv)),rfl,?_⟩
      apply steps_spec_step_end _ _ _ _ _ RCRecvCall2S
      rintro _ rfl
      tstep_i
      apply steps_impl_step_end
      intro ev R hc
      cases hc
      refine ⟨_,rfl,?_⟩
      tstep_s
      refine ⟨some (SMEReturn (¿ERReturn (ValNum rv) g ())),?_⟩
      apply steps_spec_step_end _ _ _ _ _ RCRecvRetS
      rintro _ rfl
      tstep_i
      intro ev he
      cases he
      tstep_i
      simp only [rec_heap_bij_pre,pp_to_ex,heap_of_event,vals_of_event,event_set_vals_heap]
      refine ⟨[ValNum rv],g,iprop(True),?_,?_⟩
      · iSatMono hsat
        iframe
        rw [bigSepL2_cons.to_eq,bigSepL2_nil.to_eq]
        isplit
        · simp only [val_in_bij]
          ipureintro
          trivial
        itrivial
      apply loop _ _ _ (o_le.refl _)
      exact ⟨_,rfl,rfl,rfl,.inr ⟨.inl ⟨_,rfl,rfl⟩,rfl,rfl,rfl⟩⟩
    cases e <;> simp only [event_set_vals_heap] at he <;> cases he
    rename_i t v g
    tstep_trace
    refine ⟨some (SMERecv (Outgoing,ERReturn v g t)),rfl,?_⟩
    apply steps_spec_step_end _ _ _ _ _ RCRunningEndS
    rintro _ rfl
    tstep_trace
    refine ⟨none,?_⟩
    apply steps_spec_step_end _ _ _ _ _ RCRecvEnd1EndS
    rintro _ ⟨z,rfl,rfl⟩
    simp only [heap_of_event,vals_of_event] at hs
    iSatStart hs
    iintro ⟨-,⟨⟨-,hv⟩,-⟩,-⟩
    have hnum := big_sepL2_ValNum_inv_r vs [z]
    simp only [List.map_cons,List.map_nil] at hnum
    ihave %hev := hnum $$ hv
    subst vs
    iSatStop
    refine TTraceEnd ?_ .nil
    refine ⟨_,rfl,?_⟩
    tstep_i
    apply steps_impl_step_end
    intro ev R hc
    cases hc
    refine ⟨_,⟨z,rfl,rfl⟩,?_⟩
    tstep_i
    apply steps_impl_step_end
    intro ev R hc
    cases hc
    refine ⟨_,rfl,?_⟩
    tstep_s
    refine ⟨some (SMEEmit (ERCEnd (ValNum z))),rfl,?_⟩
    apply steps_spec_step_end _ _ _ _ _ RCEndS
    rintro _ rfl
    tstep_i
    apply steps_impl_step_end
    intro ev R hc
    cases hc

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_trefines_implies_ctx_refines]
theorem rec_heap_bij_trefines_implies_ctx_refines (fnsi fnss : GMap Ident FnDef)
    (hdom : (FiniteMap.dom_set fnsi : GSet Ident) = FiniteMap.dom_set fnss)
    (hst : PartialMap.map fd_static_vars fnsi = PartialMap.map fd_static_vars fnss)
    (href : trefines (rec_mod.{s} fnsi)
      (rec_heap_bij (fds_init_heap (PartialMap.map fd_static_vars fnss)) (rec_mod fnss))) :
    rec_ctx_refines.{s} fnsi fnss := by
  intro c _
  have trim (m : GMap Ident FnDef) : m ∪ₘ c = m ∪ₘ (PartialMap.difference c m) := map_difference_union_r m c
  have maps (m d : GMap Ident FnDef) :
      PartialMap.map fd_static_vars (m ∪ₘ d) =
        PartialMap.map fd_static_vars m ∪ₘ PartialMap.map fd_static_vars d := LawfulPartialMap.map_union
  have he : PartialMap.difference c fnsi = PartialMap.difference c fnss := map_difference_eq_dom_L c fnsi fnss hdom
  unfold rec_syn_link
  rw [trim fnsi,trim fnss,maps,maps,hst,congrArg (PartialMap.map fd_static_vars) he]
  refine trefines.trans ?_ (rec_heap_bij_rec_closed _ _ _ (fun _ _ hx => hx))
  apply seq_map_mod_trefines
  refine trefines.trans (rec_syn_link_refines_link _ _ (map_disjoint_difference_r' fnsi c)) ?_
  rw [hdom,he]
  refine trefines.trans (rec_link_trefines _ _ _ _ _ _ href (rec_heap_bij_refl _)) ?_
  have hd := disjoint_map (f := fd_static_vars) (g := fd_static_vars) (map_disjoint_difference_r' fnss c)
  refine trefines.trans (rec_heap_bij_combine _ _ _ _ _ _ _ (fds_init_heap_disj _ _ hd)
    (fds_init_heap_union _ _ hd)) ?_
  exact rec_heap_bij_trefines _ _ _ (rec_link_refines_syn_link _ _ (map_disjoint_difference_r' fnss c))

end Adequacy

namespace rec_heap_bij_example

local prefix:max "ι" => Ident.ofString

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_example.bij_alloc]
def bij_alloc : FnDef :=
  ⟨[],[],[(ι"tmp",1)],LetE ι"_" (Store (Var ι"tmp") (Val (ValNum 1)))
     (LetE ι"_" (Call (Val (ValFn ι"ext")) []) (Load (Var ι"tmp"))),rfl⟩

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_example.bij_alloc_opt]
def bij_alloc_opt : FnDef :=
  ⟨[],[],[],LetE ι"_" (Call (Val (ValFn ι"ext")) []) (Val (ValNum 1)),rfl⟩

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_example.bij_alloc_opt_refines]
theorem bij_alloc_opt_refines :
    trefines (rec_mod.{s} (<[ι"f" := bij_alloc_opt]>∅))
      (rec_heap_bij ∅ (rec_mod (<[ι"f" := bij_alloc]>∅))) := by
  apply rec_heap_bij_proof iprop(True)
  · rw [dom_insert_L,dom_insert_L]
  · intro f fn hf
    simp only [get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,_root_.or_false] at hf
    obtain ⟨rfl,rfl⟩ := hf
    exact ⟨_,get?_insert_eq rfl,rfl,rfl⟩
  · intro hi hs
    iintro - hb
    imodintro
    iframe
  intro n Ki Ks f fi fs vi vs hi hs r rf hfi hfs hvi hvs hsat hc hr
  simp only [get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,_root_.or_false] at hfi hfs
  obtain ⟨rfl,rfl⟩ := hfi
  obtain ⟨_,rfl⟩ := hfs
  obtain rfl := List.length_eq_zero_iff.mp (show vi.length = 0 from hvi)
  obtain rfl := List.length_eq_zero_iff.mp (show vs.length = 0 from hvs)
  let l := heap_fresh ∅ hs
  have hf := heap_fresh_is_fresh ∅ hs
  tstep_s
  refine ⟨[l],[()],heap_alloc hs l 1,(),⟨l,[],rfl,hf,rfl,rfl⟩,
    label_state_alloc_list_default [1] [l],?_⟩
  intro _
  tstep_i
  rintro ls ts h' ⟨⟩ ⟨rfl,rfl⟩ ht
  refine ⟨by simp [bij_alloc_opt],?_⟩
  simp (disch := decide) only [bij_alloc,bij_alloc_opt,List.nil_append,List.map_nil,List.map_cons,
    List.zip_cons_cons,List.zip_nil_left,List.zipWith_cons_cons,List.zipWith_nil_left,
    subst_l,subst_static,subst,subst_mapArgs,ite_eq_left]
  tstep_s
  rintro l' ⟨⟩ he ha
  cases he
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
  tstep_s
  simp (disch := decide) only [subst,subst_mapArgs,List.map_nil,
    ite_eq_right,List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
  let saved := iprop((l.1 ↦∗hs (<[l.2 := ValNum 1]>zero_block 1)) ∗ r)
  refine hc n ι"ext" _ _ (LetECtx ι"_" (Val (ValNum 1)) :: FreeACtx [] :: Ki)
    (LetECtx ι"_" (Load (Val (ValLoc l ()))) :: FreeACtx [(l,1)] :: Ks)
    [] [] [] [] _ _ _ saved rf ⟨rfl⟩ ⟨rfl⟩ (o_le.refl _) .nil .nil ?_ ?_
  · iSatMonoBupd hsat
    iintro ⟨hb,hv,-,hr,hrf⟩
    imod heap_bij_inv_alloc_s _ _ l 1 [] hf $$ hb with ⟨hb,hl⟩
    imod heap_bij_inv_update_in_block_s _ _ l (ValNum 1) _ _ ha $$ hb hl with ⟨hb,hl⟩
    imodintro
    unfold saved
    iframe
  clear hsat
  intro vi vs hi' hs' rf' ht'
  iSatStart ht'
  iintro ⟨hb,-,-,⟨hl,hr⟩,hrf⟩
  ihave %hl' := heap_bij_inv_lookup_block_s _ _ _ _ _ _ $$ hb hl
  iSatStop ht''
  simp only [expr_fill_cons,expr_fill_item]
  tstep_i
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item,subst]
  tstep_i
  refine ⟨hi',(),rfl,trivial,?_⟩
  tstep_s
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item,subst]
  tstep_s
  rintro l' ⟨⟩ v' he hv
  cases he
  rw [h_block_lookup2,hl',get?_insert_eq rfl] at hv
  cases hv
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
  tstep_s
  rintro h'' ⟨⟩ ⟨_,_,rfl⟩ _
  apply hr _ _ _ _ _ _ _ (o_le.refl _)
  iSatMonoBupd ht''
  imod heap_bij_inv_free_s l _ _ _ _ $$ hb hl with ⟨hb,-⟩
  imodintro
  iframe
  simp only [val_in_bij]
  ipureintro
  trivial

@[rocq_alias dimsum.examples.rec_heap_bij2.rec_heap_bij_example.bij_alloc_ctx_refines]
theorem bij_alloc_ctx_refines :
    rec_ctx_refines.{s} (<[ι"f" := bij_alloc_opt]>∅) (<[ι"f" := bij_alloc]>∅) := by
  apply rec_heap_bij_trefines_implies_ctx_refines
  · rw [dom_insert_L,dom_insert_L]
  · rw [map_insert,map_insert]
    rfl
  rw [map_insert,map_empty,fds_init_heap_insert _ _ _ (get?_empty _),fds_init_heap_empty,map_union_empty]
  change trefines _ (rec_heap_bij ∅ _)
  exact bij_alloc_opt_refines

end rec_heap_bij_example

end DimSum.Examples
