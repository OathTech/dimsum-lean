/-
Shared sections from dimsum_examples/coroutine_example.v and memmove.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Examples.Print
public import DimSum.Examples.RecToAsm2

/-! The print calls shared by the two assembly linking proofs. -/

@[expose] public section

noncomputable section
namespace DimSum.Examples
namespace PrintProofs
open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS
local stepindex Nat
local prefix:max "ι" => Ident.ofString
local notation "Regs" => GMap Ident Int
local notation "Mem" => GMap Int (Option Int)
universe s
attribute [local instance] default_rec_label_params
local bi (UPred rec_to_asmUR)
local notation "PC" => ι"PC"
local notation "SP" => ι"SP"
local notation "LR" => ι"R30"
local notation "R0" => ι"R0"
local notation "R8" => ι"R8"
local notation "MAIN" => ι"main"
local notation "PRINT" => ι"print"
local notation "Dom" => (fun m : GMap Int asm_instr => (FiniteMap.dom_set m : GSet Int))
local notation "Res" => UPred rec_to_asmUR
local notation "RT" => spec rec_event Unit void
local notation "AT" => spec asm_event Unit void
local notation "Src" => spec_trans asm_event Unit

abbrev syscall (z : Int) (next : AT) : AT :=
  Spec.bind (TExist (List Int)) fun args =>
  Spec.bind (TExist Mem) fun m =>
  Spec.bind (TAssert (print_args z args)) fun _ =>
  Spec.bind (TVis (Outgoing,EASyscallCall args m)) fun _ =>
  Spec.bind (TReceive (fun y : Int × Mem => (Incoming,EASyscallRet y.1 y.2))) fun y =>
  Spec.bind (TAssume (y.2 = m)) fun _ => next

abbrev program_print (z : Int) (h : HeapState) (P : RecEvent → Prop) (k : RecEvent → RT) : RT :=
  Spec.bind (TVis (Outgoing,ERCall PRINT [ValNum z] h ())) fun _ =>
  Spec.bind (TExist RecEvent) fun e =>
  Spec.bind (TVis (Incoming,e)) fun _ =>
  Spec.bind (TAssume (P e)) fun _ => k e

abbrev linked (ins : GSet Int) (ft : GMap Ident Int) :=
  asm_link_trans ins (Dom print_asm) (rec_to_asm_trans ins ft (spec_trans rec_event Unit)) Src

abbrev running (ins : GSet Int) (ft : GMap Ident Int) (cs : List RecToAsmStackItem)
    (lr : Regs) (t : RT) (p : AT) : (linked ins ft).m_state :=
  (((MLFRun (some SPLeft),none),((SMProg,(t,())),
    ((PPInside,R2A cs lr),uPred_shrink (r2a_f2i_full ft)))),(p,()))

abbrev payload (rs : Regs) (m : Mem) (sz : Nat) (h : HeapState)
    (vs : List RecVal) (avs : List Int) : Res :=
  iprop(r2a_mem_inv (rs !!! SP) sz m ∗ r2a_heap_inv h ∗
    [∗list] _i ↦ v;av ∈ vs;avs, r2a_val_rel v av)

abbrev call_res (f : Ident) (rs : Regs) (m : Mem) (sz : Nat) (h : HeapState)
    (vs : List RecVal) (avs : List Int) : Res :=
  iprop(payload rs m sz h vs avs ∗ r2a_f2i_incl (<[f := rs !!! PC]>∅) ∅ ∗ True)

abbrev init_res (mo : Mem) (ft : GMap Ident Int) (ins : GSet Int) : Res :=
  iprop(r2a_mem_map mo ∗ ([∗map] p ↦ b ∈ (∅ : GMap Prov (GMap Int RecVal)), p ↦∗h b) ∗
    r2a_f2i_incl ft ins)

theorem initial_sat (ft : GMap Ident Int) (ins : GSet Int) (mo : Mem) (rs : Regs) (m : Mem)
    (sz : Nat) (hpc : ft !! MAIN = some (rs !!! PC)) (hd : r2a_mem_stack_mem (rs !!! SP) sz ##ₘ mo)
    (hs : r2a_mem_stack_mem (rs !!! SP) sz ∪ₘ mo ⊆ m) :
    satisfiable iprop(init_res mo ft ins ∗ call_res MAIN rs m sz ∅ [] [] ∗ r2a_f2i_full ft) := by
  refine satisfiable_mono _ _ (r2a_res_init m ∅ ft) ?_
  unfold init_res call_res payload r2a_mem_inv
  rw [h_blocks_empty,bigSepM_empty.to_eq,bigSepL2_nil.to_eq]
  iintro ⟨hm,hb,hh,-,#ht⟩
  ihave hb := bigSepM_subseteq hs $$ hb
  ihave ⟨hs,ho⟩ := (r2a_mem_map_union _ _ hd).mp $$ hb
  ihave hs := r2a_mem_stack_init _ _ $$ hs
  ihave hc := r2a_f2i_full_to_singleton ft _ _ hpc $$ ht
  ihave hi := r2a_f2i_incl_from_full ft ft ins (fun _ _ h => h) (fun _ _ _ h => h) $$ ht
  iframe
  iframe hc hi ht

private theorem read_same {r : Ident} {rs : Regs} {v : Int} : (<[r := v]>rs) !!! r = v := by
  unfold getD
  rw [get?_insert_eq rfl]
  rfl

private theorem read_ne {r j : Ident} {rs : Regs} {v : Int} (h : r ≠ j) :
    (<[r := v]>rs) !!! j = rs !!! j := by
  unfold getD
  rw [get?_insert_ne h]

theorem print_addr_mem : print_addr ∈ Dom print_asm := by
  rw [mem_dom_set,print_asm,deep_to_asm_instrs_is_Some]
  decide

private abbrev after_print (rs : Regs) (a : Int) :=
  <[PC := rs !!! LR]>(<[R0 := a]>(<[R8 := NR_PRINT]>rs))

private theorem after_value (rs : Regs) (a : Int) :
    r2a_regs_ret (after_print rs a) rs a := by
  constructor
  · rw [after_print,read_ne (by decide : PC ≠ R0),read_same]
  rw [after_print,map_preserved_insert_r_not_in _ _ _ _ _ (by decide),
    map_preserved_insert_r_not_in _ _ _ _ _ (by decide),
    map_preserved_insert_r_not_in _ _ _ _ _ (by decide)]
  exact map_preserved_eq _ _

private theorem print_pre {ft : GMap Ident Int} {rs : Regs} {m : Mem} {sz : Nat} {h : HeapState}
    {z : Int} {avs : List Int} {rest : Res}
    (hf : ft !! PRINT = some print_addr) (ha : r2a_args_pure 0 avs rs)
    (hs : satisfiable iprop(rest ∗ call_res PRINT rs m sz h [ValNum z] avs ∗ r2a_f2i_full ft)) :
    rs !!! PC = print_addr ∧ rs !!! R0 = z := by
  unfold call_res payload at hs
  iSatStart hs
  iintro ⟨-,⟨⟨-,-,hv⟩,hc,-⟩,ht⟩
  ihave %hp := r2a_f2i_full_singleton _ _ _ _ $$ ht hc
  ihave hv := r2a_args_intro 0 _ _ _ ha $$ hv
  rw [(r2a_args_cons _ _ _ _ R0 rfl).to_eq,r2a_val_rel]
  icases hv with ⟨%hv,-⟩
  iSatStop
  exact ⟨Option.some.inj (hp.symm.trans hf),hv⟩

private theorem print_return {ft : GMap Ident Int} {rs : Regs} {m : Mem} {sz : Nat} {h : HeapState}
    {z : Int} {avs : List Int} {rest : Res} (a : Int)
    (hs : satisfiable iprop(rest ∗ call_res PRINT rs m sz h [ValNum z] avs ∗ r2a_f2i_full ft)) :
    satisfiable iprop(rest ∗ (payload (after_print rs a) m sz h [ValNum a] [a] ∗ True) ∗
      r2a_f2i_full ft) := by
  unfold call_res payload at *
  rw [after_print,read_ne (by decide : PC ≠ SP),read_ne (by decide : R0 ≠ SP),
    read_ne (by decide : R8 ≠ SP),bigSepL2_cons.to_eq,bigSepL2_nil.to_eq,r2a_val_rel]
  iSatMono hs
  iintro ⟨hr,⟨⟨hm,hh,-⟩,-⟩,ht⟩
  iframe
  ipureintro
  exact ⟨rfl,trivial⟩

theorem print_step (ins : GSet Int) (ft : GMap Ident Int) (n : Ordinal.{1})
    (cs : List RecToAsmStackItem) (lr : Regs) (t : RT) (p : AT) (z : Int) (h : HeapState)
    (P : RecEvent → Prop) (k : RecEvent → RT) (next : AT)
    (hd : ins ## Dom print_asm) (hf : ft !! PRINT = some print_addr)
    (ht : t ≈ program_print z h P k) (hp : p ≈ print_spec)
    (hok : ∀ a, P (ERReturn (ValNum a) h ()))
    (resume : ∀ lr' t' p' a, t' ≈ k (ERReturn (ValNum a) h ()) → p' ≈ print_spec →
      running ins ft cs lr' t' p' ⪯{linked ins ft,Src,n,true} (next,())) :
    running ins ft cs lr t p ⪯{linked ins ft,Src,n,true} (syscall z next,()) := by
  unfold running
  unfold program_print at ht
  unfold print_spec TReceive at hp
  haveI : SpecEq t _ := ⟨ht⟩
  haveI : SpecEq p _ := ⟨hp⟩
  tstep_i
  clear_spec
  tstep_i
  intro _ rs m sz avs ha hi hl _ rest hs
  have sat : satisfiable iprop(rest ∗ call_res PRINT rs m sz h [ValNum z] avs ∗ r2a_f2i_full ft) := hs
  obtain ⟨hpc,harg⟩ := print_pre hf ha sat
  rintro side s e ok ⟨he,rfl,_,rfl,hside,_⟩ _
  subst e
  rw [ite_eq_right hi,hpc,ite_eq_left print_addr_mem] at hside
  subst side
  simp only [link_to_case,ite_true]
  tstep_i
  clear_spec
  tstep_i
  rintro ⟨x,y⟩
  clear_spec
  tstep_i
  intro he
  cases he
  clear_spec
  tstep_i
  refine ⟨hpc,?_⟩
  clear_spec
  tstep_i
  refine ⟨?_,?_⟩
  · have hn : rs !!! LR ∉ Dom print_asm := not_elem_of_disjoint _ _ _ hl hd
    simpa [mem_dom_set] using hn
  clear_spec
  tstep_i
  intro args
  clear_spec
  tstep_i
  intro hargs
  clear_spec
  tstep_i
  rintro side s e ok ⟨he,rfl,_,rfl,rfl,_⟩ _
  subst e
  clear_spec
  unfold syscall TReceive
  tstep_s
  refine ⟨args,?_⟩
  clear_spec
  tstep_s
  refine ⟨m,?_⟩
  clear_spec
  tstep_s
  refine ⟨harg ▸ hargs,?_⟩
  clear_spec
  tstep_s
  refine ⟨rfl,?_⟩
  clear_spec
  simp only [link_to_case,ite_true]
  tstep_i

  rintro e side s e' ok ⟨he,rfl,hs'⟩
  subst e'
  cases e with
  | EAJump => cases hs'.1
  | EASyscallCall => cases hs'.1
  | EASyscallRet ret mem' =>
    obtain ⟨he,rfl,_,_⟩ := hs'
    cases he
    simp only [link_to_case,ite_true]
    tstep_s
    refine ⟨(ret,mem'),?_⟩
    clear_spec
    tstep_s
    refine ⟨rfl,?_⟩
    clear_spec
    tstep_s
    intro he
    clear_spec
    change mem' = m at he
    subst mem'
    tstep_i
    rintro ⟨x,y⟩
    clear_spec
    tstep_i
    intro he
    cases he
    clear_spec
    tstep_i
    rintro side s e ok ⟨he,rfl,_,rfl,hside,_⟩ _
    subst e
    rw [read_same,ite_eq_left hl] at hside
    subst side
    simp only [link_to_case,ite_true]
    intro p' hp'
    tstep_i
    rintro e he
    cases he
    tstep_i
    refine ⟨false,h,sz,[ValNum ret],[ret],_,_,⟨rfl,rfl⟩,rs,cs,?_,after_value rs ret,
      r2a_f2i_full ft,print_return ret sat,?_⟩
    · rw [read_same]
    iSatClear
    tstep_i
    intro e
    clear_spec
    tstep_i
    intro he
    cases he
    clear_spec
    tstep_i
    refine ⟨hok ret,?_⟩
    intro t' ht'
    exact resume _ _ _ ret ht' hp'


abbrev entry (body : HeapState → RT) : RT :=
  Spec.bind (TReceive (fun x : (Ident × List RecVal) × HeapState =>
    (Incoming,ERCall x.1.1 x.1.2 x.2 ()))) fun x =>
  Spec.bind (TAssume (x.1.1 = MAIN)) fun _ =>
  Spec.bind (TAssume (x.1.2 = [])) fun _ => body x.2

abbrev start_spec (a : Int) (avoid : GSet Int) (pre : Regs → Mem → Prop) (post : Regs → AT) : AT :=
  Spec.bind (TReceive (fun x : Regs × Mem => (Incoming,EAJump x.1 x.2))) fun x =>
  Spec.bind (TAssume (x.1 !!! PC = a)) fun _ =>
  Spec.bind (TAssume (x.1 !!! LR ∉ avoid)) fun _ =>
  Spec.bind (TAssume (pre x.1 x.2)) fun _ => post x.1

theorem start (ins : GSet Int) (ft : Regs) (mo : Mem) (a : Int) (avoid : GSet Int)
    (pre : Regs → Mem → Prop) (post : Regs → AT) (body : HeapState → RT)
    (hf : ft !! MAIN = some a) (ha : a ∈ ins) (hi : ins ⊆ avoid)
    (hm : ∀ rs m, pre rs m → ∃ sz, r2a_mem_stack_mem (rs !!! SP) sz ##ₘ mo ∧
      r2a_mem_stack_mem (rs !!! SP) sz ∪ₘ mo ⊆ m)
    (resume : ∀ (n : Ordinal.{1}) (rs : Regs), rs !!! LR ∉ avoid → ∀ t, t ≈ body ∅ →
      running ins ft [R2AI false (rs !!! LR) rs] rs t print_spec
        ⪯{linked ins ft,Src,n,true} (post rs,())) :
    trefines (asm_link ins (Dom print_asm)
        (rec_to_asm ins ft mo ∅ (spec_mod (entry body) ())) (spec_mod print_spec ()))
      (spec_mod (start_spec a avoid pre post) ()) := by
  apply tsim_implies_trefines
  intro n
  change (((MLFRun none,none),((SMFilter,(entry body,())),
    ((PPOutside,R2A [] ∅),uPred_shrink (init_res mo ft ins)))),(print_spec,()))
      ⪯{linked ins ft,Src,n,false} (start_spec a avoid pre post,())
  unfold start_spec entry TReceive
  tstep_i
  rintro e p s e' ok ⟨he',rfl,hs⟩
  subst e'
  cases e with
  | EASyscallCall args m => exact False.elim (hs.2.2.2 rfl)
  | EASyscallRet v m => cases hs.1
  | EAJump rs m =>
    obtain ⟨_,rfl,he,_⟩ := hs
    tstep_s
    refine ⟨(rs,m),?_⟩
    clear_spec
    tstep_s
    refine ⟨rfl,?_⟩
    clear_spec
    tstep_s
    intro hp
    clear_spec
    tstep_s
    intro hl
    clear_spec
    tstep_s
    intro hpre
    clear_spec
    obtain ⟨sz,hd,hmem⟩ := hm rs m hpre
    have hpc : rs !!! PC ∈ ins := hp.symm ▸ ha
    rw [ite_eq_left hpc] at he
    cases he
    simp only [link_to_case,ite_true]
    tstep_i
    rintro e he
    cases he
    tstep_i
    refine ⟨true,∅,sz,[],[],MAIN,?_,hpc,fun h => hl (hi _ h),r2a_f2i_full ft,
      initial_sat ft ins mo rs m sz (by rw [show rs !!! PC = a from hp,hf]) hd hmem,?_⟩
    · simp [r2a_args_pure]
    tstep_i
    rintro ⟨⟨f,vs⟩,h⟩
    clear_spec
    tstep_i
    intro he
    cases he
    clear_spec
    tstep_i
    refine ⟨rfl,?_⟩
    clear_spec
    tstep_i
    refine ⟨rfl,?_⟩
    intro t ht
    exact resume n rs hl t ht

end PrintProofs

end DimSum.Examples
