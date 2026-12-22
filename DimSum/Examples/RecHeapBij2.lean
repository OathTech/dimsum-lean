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

@[rocq_alias dimsum.examples.rec_heap_bij2.heap_bijUR_shrink]
instance heap_bijUR_shrink : Shrink.{0,0} heap_bijUR := by solve_shrink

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
  induction inj' using LawfulFiniteMap.induction_on with
  | hemp =>
    iintro - -
    ipureintro
    exact map_empty_subseteq inj
  | hins p a m hp ih =>
    iintro ha hs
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
  induction m using LawfulFiniteMap.induction_on with
  | hemp => rw [map_empty_union]; exact BIUpdate.intro
  | hins p a m hp ih =>
    obtain ⟨hp',hd'⟩ := (disjoint_insert_left_iff hp).mp (disjoint_comm hd)
    rw [← insert_union_l]
    iintro ha
    imod ih (disjoint_comm hd') $$ ha with ha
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
  induction vl generalizing zl with
  | nil =>
    iintro hs
    ihave %he := bigSepL2_nil_inv_left $$ hs
    ipureintro
    exact he.symm
  | cons v vl ih =>
    iintro hs
    icases bigSepL2_cons_inv_left.mp $$ hs with ⟨%a,%as',%he,hv,hs⟩
    cases zl with
    | nil => cases he
    | cons z zl =>
      cases he
      ihave %hv := bijScalar _ _ (by intro a b e; cases e) $$ hv
      ihave %ht := ih zl $$ hs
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
  induction xs generalizing hi hs lsi lss with
  | nil =>
    obtain ⟨rfl,rfl⟩ := ai
    obtain ⟨rfl,rfl⟩ := as'
    iintro hb
    imodintro
    iframe
    iapply bigSepL2_nil.mpr
    itrivial
  | cons x xs ih =>
    obtain ⟨li,lsi,rfl,fi,ai⟩ := ai
    obtain ⟨ls,lss,rfl,fs,as'⟩ := as'
    rw [bigSepL2_cons.to_eq]
    iintro hb
    imod heap_bij_inv_alloc hi hs li ls x [] fi fs (by simp) $$ hb with ⟨hb,hl⟩
    imod ih _ _ _ _ ai as' $$ hb with ⟨hb,hls⟩
    imodintro
    iframe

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
  induction lss generalizing hi hs lis xsi xss hi₀ hs₀ with
  | nil =>
    have he' : lis = [] := List.map_eq_nil_iff.mp he
    subst lis
    change hs' = hs at hf
    subst hs'
    iintro hb -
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
    iintro hb ⟨hl,hls⟩
    ihave %hri : ⌜heap_range hi li z'⌝ $$ [hb hl]
    · unfold heap_bij_inv
      icases hb with ⟨hi,hs,hb⟩
      iapply heap_in_bij_range hi hs li ls z' [] fs.2.1 hr (by simp) $$ hi hs hb hl
    imod heap_bij_inv_free hi hs li ls [] z' (by simp) fi.2.1 fs.2.1 hr $$ hb hl with hb
    imod ih _ _ _ _ _ _ _ hf he ai as' $$ hb hls with ⟨%hi',%hf',hb⟩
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
  induction m using LawfulFiniteMap.induction_on with
  | hemp =>
    iintro hb - - -
    imodintro
    iframe
    iapply bigSepM_empty.mpr
    itrivial
  | hins p b m hp ih =>
    simp only [(bigSepM_insert hp).to_eq]
    iintro hb ⟨hi,hi'⟩ ⟨hs,hs'⟩ ⟨hv,hv'⟩
    imod heap_bij_inv_share hi hs p b $$ hb hi hs hv with ⟨hb,hl⟩
    imod ih $$ hb hi' hs' hv' with ⟨hb,hls⟩
    imodintro
    iframe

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
  induction fns using LawfulFiniteMap.induction_on generalizing hi hs with
  | hemp =>
    iintro hb -
    imodintro
    iframe
    iapply bigSepM_empty.mpr
    itrivial
  | hins f fn m hf ih =>
    rw [fds_init_heap_insert f fn m hf,(rec_heap_bij_init_union _ _
      (fds_init_heap_map_disjoint _ _ _ hf)).to_eq,(bigSepM_insert hf).to_eq]
    iintro hb ⟨hf,hm⟩
    imod ih hi hs $$ hb hm with ⟨hm,hb⟩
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

end DimSum.Examples
