/-
DimSum, dimsum_examples/coroutine.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
import DimSum.SeqProduct
import DimSum.Link
public import DimSum.SpecMod
import DimSum.Examples.Rec
import DimSum.Examples.Asm
public import DimSum.Examples.RecToAsm2

/-! Coroutine library, assembly implementation of yield and transfer across two wrappers. -/

@[expose] public section

noncomputable section
namespace DimSum.Examples

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS
local stepindex Nat
local prefix:max "ι" => Ident.ofString
local notation "Regs" => GMap Ident Int
local notation "Mem" => GMap Int (Option Int)
local notation "saved(" i ")" => Option.getD saved_registers[i]? default
universe s

/-! ## Saved registers (11–205) -/

@[rocq_alias dimsum.examples.coroutine.yield_addr]
def yield_addr : Int := 2000

@[rocq_alias dimsum.examples.coroutine.coro_state_addr]
def coro_state_addr : Int := 3000

@[rocq_alias dimsum.examples.coroutine.coro_saved_regs]
def coro_saved_regs : List Ident := saved_registers ++ [ι"PC"]

@[rocq_alias dimsum.examples.coroutine.coro_get_regs]
def coro_get_regs (regs : Regs) : List Int :=
  coro_saved_regs.map fun r => regs !!! r

@[rocq_alias dimsum.examples.coroutine.coro_regs_mem_n]
def coro_regs_mem_n (regs : Regs) (n : Nat) : Mem :=
  FiniteMap.map_seqZ coro_state_addr (((coro_get_regs regs).take n).map some)

@[rocq_alias dimsum.examples.coroutine.coro_regs_mem]
def coro_regs_mem (regs : Regs) : Mem := coro_regs_mem_n regs coro_saved_regs.length

@[rocq_alias dimsum.examples.coroutine.coro_regs_regs_n]
def coro_regs_regs_n (regs : Regs) (n : Nat) : Regs :=
  ofList ((coro_saved_regs.take n).map fun x => (x,regs !!! x))

@[rocq_alias dimsum.examples.coroutine.coro_regs_regs]
def coro_regs_regs (regs : Regs) : Regs :=
  ofList (coro_saved_regs.map fun x => (x,regs !!! x))

@[rocq_alias dimsum.examples.coroutine.coro_saved_regs_length]
theorem coro_saved_regs_length : coro_saved_regs.length = 13 := rfl

@[rocq_alias dimsum.examples.coroutine.coro_saved_regs_lookup_saved]
theorem coro_saved_regs_lookup_saved (i : Nat) (hi : i < 12) :
    coro_saved_regs[i]? = some saved(i) := by
  rw [coro_saved_regs,List.getElem?_append_left (show i < saved_registers.length from hi),
    List.getElem?_eq_getElem (show i < saved_registers.length from hi)]
  rfl

@[rocq_alias dimsum.examples.coroutine.coro_saved_regs_take_PC]
theorem coro_saved_regs_take_PC (r : Ident) (hr : r ≠ ι"PC") :
    r ∈ coro_saved_regs.take 12 ↔ r ∈ coro_saved_regs := by
  change r ∈ saved_registers ↔ r ∈ saved_registers ++ [ι"PC"]
  simp [hr]

@[rocq_alias dimsum.examples.coroutine.coro_saved_regs_take_saved]
theorem coro_saved_regs_take_saved (r : Ident) (i : Nat) (hi : i < 12) (hr : r ≠ saved(i)) :
    r ∈ coro_saved_regs.take (i + 1) ↔ r ∈ coro_saved_regs.take i := by
  have hk := coro_saved_regs_lookup_saved i hi
  rw [List.take_add_one,hk]
  simp [hr]

local macro "expand_saved" : tactic =>
  `(tactic| simp only [coro_regs_regs,coro_saved_regs,saved_registers,List.cons_append,
    List.nil_append,List.map_cons,List.map_nil,ofList_cons,← insert_union_l,
    show (ofList [] : Regs) = ∅ from rfl,map_empty_union])

@[rocq_alias dimsum.examples.coroutine.coro_regs_regs_args_preserved]
theorem coro_regs_regs_args_preserved (rs rs' : Regs) :
    map_preserved args_registers rs (coro_regs_regs rs' ∪ₘ rs) := by
  expand_saved
  repeat rw [map_preserved_insert_r_not_in _ _ _ _ _ (by decide)]
  exact map_preserved_eq _ _

@[rocq_alias dimsum.examples.coroutine.coro_regs_regs_touched_scramble]
theorem coro_regs_regs_touched_scramble (rs rs' rs'' : Regs)
    (h : map_scramble touched_registers rs rs') :
    map_scramble touched_registers rs (coro_regs_regs rs'' ∪ₘ rs') := by
  expand_saved
  repeat rw [map_scramble_insert_r_in _ _ _ _ _ (by decide)]
  exact h

@[rocq_alias dimsum.examples.coroutine.coro_regs_regs_saved_preserved]
theorem coro_regs_regs_saved_preserved (rs rs' rs'' : Regs)
    (h : map_preserved saved_registers rs rs'') :
    map_preserved saved_registers rs (coro_regs_regs rs'' ∪ₘ rs') := by
  unfold map_preserved at h
  expand_saved
  repeat
    rw [map_preserved_insert_r_in _ _ _ _ _ (by decide)]
    constructor
    · apply h; decide
  rw [map_preserved_insert_r_not_in _ _ _ _ _ (by decide)]
  apply map_preserved_nil'
  decide

@[rocq_alias dimsum.examples.coroutine.coro_regs_mem_dom]
theorem coro_regs_mem_dom (rs rs' : Regs) :
    (FiniteMap.dom_set (coro_regs_mem rs) : GSet Int) = FiniteMap.dom_set (coro_regs_mem rs') := by
  apply LawfulSet.ext
  intro i
  simp only [mem_dom_set,coro_regs_mem,coro_regs_mem_n,lookup_map_seqZ_is_Some,
    List.length_map,List.length_take,coro_get_regs]

private theorem project_some (xs : List Ident) (h : xs.Nodup) (rs : Regs) (r : Ident) (v : Int) :
    (ofList (xs.map fun x => (x,rs !!! x)) : Regs) !! r = some v ↔ r ∈ xs ∧ v = rs !!! r := by
  rw [list_to_map_lookup_Some_NoDup,← List.mem_iff_getElem?,List.mem_map]
  · constructor
    · rintro ⟨x,hx,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨hx,rfl⟩
    · rintro ⟨hx,rfl⟩
      exact ⟨r,hx,rfl⟩
  · simpa [Function.comp_def]

private theorem saved_nodup : coro_saved_regs.Nodup := by decide

private theorem mem_saved (r : Ident) :
    r ∈ coro_saved_regs ↔ r ∈ ι"PC" :: saved_registers := by
  simp [coro_saved_regs,_root_.or_comm]

@[rocq_alias dimsum.examples.coroutine.coro_regs_regs_lookup_in]
theorem coro_regs_regs_lookup_in (r : Ident) (rs rs' : Regs)
    (hr : r ∈ ι"PC" :: saved_registers) :
    (coro_regs_regs rs ∪ₘ rs') !!! r = rs !!! r :=
  lookup_total_correct _ _ _ ((lookup_union_Some_raw _ _ _ _).mpr
    (.inl ((project_some _ saved_nodup _ _ _).mpr ⟨(mem_saved _).mpr hr,rfl⟩)))

private theorem none_iff {x : Option Int} {P : Prop} {a : Int}
    (h : ∀ v, x = some v ↔ P ∧ v = a) : x = none ↔ ¬ P := by
  constructor
  · intro he hp
    have he' := (h a).mpr ⟨hp,rfl⟩
    rw [he] at he'
    contradiction
  · intro hn
    cases hx : x with
    | none => rfl
    | some v => exact (hn ((h v).mp hx).1).elim

@[rocq_alias dimsum.examples.coroutine.coro_regs_regs_lookup_not_in]
theorem coro_regs_regs_lookup_not_in (r : Ident) (rs rs' : Regs)
    (hr : r ∉ ι"PC" :: saved_registers) :
    (coro_regs_regs rs ∪ₘ rs') !!! r = rs' !!! r := by
  have hn : coro_regs_regs rs !! r = none :=
    (none_iff (project_some _ saved_nodup rs r)).mpr (fun h => hr ((mem_saved _).mp h))
  unfold getD
  rw [lookup_union_r _ _ _ hn]

theorem coro_saved_regs_def : coro_saved_regs = saved_registers ++ [ι"PC"] := rfl

attribute [irreducible] coro_saved_regs

@[rocq_alias dimsum.examples.coroutine.coro_regs_regs_lookup_Some]
theorem coro_regs_regs_lookup_Some (rs : Regs) (r : Ident) (v : Int) :
    coro_regs_regs rs !! r = some v ↔ r ∈ coro_saved_regs ∧ v = rs !!! r :=
  project_some _ saved_nodup rs r v

@[rocq_alias dimsum.examples.coroutine.coro_regs_regs_n_lookup_Some]
theorem coro_regs_regs_n_lookup_Some (rs : Regs) (r : Ident) (v : Int) (i : Nat) :
    coro_regs_regs_n rs i !! r = some v ↔ r ∈ coro_saved_regs.take i ∧ v = rs !!! r :=
  project_some _ (saved_nodup.take) rs r v

@[rocq_alias dimsum.examples.coroutine.coro_regs_regs_lookup_None]
theorem coro_regs_regs_lookup_None (rs : Regs) (r : Ident) :
    coro_regs_regs rs !! r = none ↔ r ∉ coro_saved_regs :=
  none_iff (coro_regs_regs_lookup_Some rs r)

@[rocq_alias dimsum.examples.coroutine.coro_regs_regs_n_lookup_None]
theorem coro_regs_regs_n_lookup_None (rs : Regs) (r : Ident) (i : Nat) :
    coro_regs_regs_n rs i !! r = none ↔ r ∉ coro_saved_regs.take i :=
  none_iff fun v => coro_regs_regs_n_lookup_Some rs r v i

@[rocq_alias dimsum.examples.coroutine.coro_get_regs_lookup_Some]
theorem coro_get_regs_lookup_Some (rs : Regs) (i : Nat) (v : Int) :
    (coro_get_regs rs)[i]? = some v ↔ ∃ r, coro_saved_regs[i]? = some r ∧ v = rs !!! r := by
  simp only [coro_get_regs,List.getElem?_map,Option.map_eq_some_iff]
  simp [eq_comm]

@[rocq_alias dimsum.examples.coroutine.coro_regs_mem_n_lookup_Some]
theorem coro_regs_mem_n_lookup_Some (k : Nat) (rs : Regs) (i : Nat) (j v : Int)
    (_hi : (i : Int) ≤ 13) (hj : j = coro_state_addr + k) :
    coro_regs_mem_n rs i !! j = some (some v) ↔
      ∃ r, coro_saved_regs[k]? = some r ∧ (k : Int) < i ∧ v = rs !!! r := by
  subst j
  rw [coro_regs_mem_n,lookup_map_seqZ_Some,List.getElem?_map,Option.map_eq_some_iff,
    show (coro_state_addr + k - coro_state_addr).toNat = k by omega]
  simp only [List.getElem?_take,Option.some.injEq,exists_eq_right]
  split
  · simp [coro_get_regs_lookup_Some,show (k : Int) < i by omega,
      show coro_state_addr ≤ coro_state_addr + k by omega]
  · simp [show ¬ (k : Int) < i by omega]

@[rocq_alias dimsum.examples.coroutine.coro_regs_mem_lookup_Some]
theorem coro_regs_mem_lookup_Some (k : Nat) (rs : Regs) (j v : Int)
    (hj : j = coro_state_addr + k) :
    coro_regs_mem rs !! j = some (some v) ↔
      ∃ r, coro_saved_regs[k]? = some r ∧ (k : Int) < 13 ∧ v = rs !!! r := by
  rw [coro_regs_mem,coro_saved_regs_length]
  exact coro_regs_mem_n_lookup_Some _ _ _ _ _ (by decide) hj

@[rocq_alias dimsum.examples.coroutine.coro_regs_mem_n_lookup_None]
theorem coro_regs_mem_n_lookup_None (rs : Regs) (i : Nat) (j : Int) :
    coro_regs_mem_n rs i !! j = none ↔ j < coro_state_addr ∨ coro_state_addr + min (i : Int) 13 ≤ j := by
  rw [coro_regs_mem_n,lookup_map_seqZ_None,List.length_map,List.length_take,
    coro_get_regs,List.length_map,coro_saved_regs_length]
  omega

@[rocq_alias dimsum.examples.coroutine.coro_regs_mem_n_insert]
theorem coro_regs_mem_n_insert (rs : Regs) (i : Nat) (v : Int) (r : Ident)
    (hk : coro_saved_regs[i]? = some r) :
    <[coro_state_addr + i := some v]>(coro_regs_mem_n rs i) =
      coro_regs_mem_n (<[r := v]>rs) (i + 1) := by
  have hlt := (List.getElem?_eq_some_iff.mp hk).choose
  have hi : i < 13 := coro_saved_regs_length ▸ hlt
  apply equiv_iff_eq.mp
  intro j
  by_cases he : coro_state_addr + i = j
  · subst j
    rw [get?_insert_eq rfl]
    exact ((coro_regs_mem_n_lookup_Some i _ _ _ _ (by omega) rfl).mpr
      ⟨r,hk,by omega,(lookup_total_insert_eq _ _ _).symm⟩).symm
  rw [get?_insert_ne he]
  simp only [coro_regs_mem_n,lookup_map_seqZ,List.getElem?_map,List.getElem?_take]
  by_cases hj : coro_state_addr ≤ j
  · rw [ite_eq_left hj,ite_eq_left hj]
    by_cases hj' : (j - coro_state_addr).toNat < i
    · rw [ite_eq_left hj',ite_eq_left (by omega : (j - coro_state_addr).toNat < i+1)]
      congr 1
      apply Option.ext
      intro v'
      rw [coro_get_regs_lookup_Some,coro_get_regs_lookup_Some]
      apply _root_.exists_congr
      intro x
      apply _root_.and_congr_right
      intro hx
      have hne : r ≠ x := by
        rintro rfl
        have := (List.Nodup.getElem?_inj hlt saved_nodup).mp (hk.trans hx.symm)
        omega
      rw [lookup_total_insert_ne _ _ _ _ hne]
    · rw [ite_eq_right hj',ite_eq_right (by omega : ¬ (j - coro_state_addr).toNat < i+1)]
  · rw [ite_eq_right hj,ite_eq_right hj]

@[rocq_alias dimsum.examples.coroutine.coro_regs_mem_n_rs_eq]
theorem coro_regs_mem_n_rs_eq (rs₁ rs₂ : Regs) (n : Nat)
    (heq : ∀ i, rs₁ !!! i = rs₂ !!! i) :
    coro_regs_mem_n rs₁ n = coro_regs_mem_n rs₂ n := by
  unfold coro_regs_mem_n coro_get_regs
  rw [funext heq]

@[rocq_alias dimsum.examples.coroutine.coro_regs_mem_n_0]
theorem coro_regs_mem_n_0 (rs : Regs) : coro_regs_mem_n rs 0 = ∅ := map_seqZ_nil _

@[rocq_alias dimsum.examples.coroutine.coro_regs_regs_n_0]
theorem coro_regs_regs_n_0 (rs : Regs) : coro_regs_regs_n rs 0 = ∅ := rfl

/-! ## Yield (209–435) -/

local notation "PC" => ι"PC"
local notation "LR" => ι"R30"
local notation "R16" => ι"R16"
local notation "R17" => ι"R17"
local notation "R0" => ι"R0"
local notation "SP" => ι"SP"

@[rocq_alias dimsum.examples.coroutine.yield_swap_reg]
def yield_swap_reg (r : Ident) (o : Int) : List DeepAsmInstr :=
  [Aload R16 R17 o, Astore r R17 o, Amov r R16]

abbrev yield_swaps :=
  (locked saved_registers).mapIdx fun i r => yield_swap_reg r i

abbrev yield_code : List DeepAsmInstr :=
  [Amov R17 coro_state_addr, Amov R16 (ImmediateOp 0)] ++ yield_swaps.flatten ++
    [Aload R16 R17 saved_registers.length, Astore LR R17 saved_registers.length, Abranch true R16]

@[rocq_alias dimsum.examples.coroutine.yield_asm]
def yield_asm : GMap Int asm_instr := deep_to_asm_instrs yield_addr yield_code

@[rocq_alias dimsum.examples.coroutine.yield_asm_dom]
def yield_asm_dom : GSet Int :=
  locked (fun m : GMap Int asm_instr => (FiniteMap.dom_set m : GSet Int)) yield_asm

abbrev yield_saved_pc (rs : Regs) := <[PC := rs !!! LR]>rs

abbrev yield_output (rsold rs : Regs) (mem : Mem) (r16 r17 : Int) : AsmEvent :=
  EAJump (<[R16 := r16]>(<[R17 := r17]>(coro_regs_regs rsold ∪ₘ rs)))
    (coro_regs_mem (yield_saved_pc rs) ∪ₘ mem)

@[rocq_alias dimsum.examples.coroutine.yield_spec]
def yield_spec : spec asm_event Regs void :=
  Spec.forever (
  Spec.bind (TReceive (fun x : Regs × Mem => (Incoming,EAJump x.1 x.2))) fun x =>
  Spec.bind (TAssume (x.1 !!! PC = yield_addr)) fun _ =>
  Spec.bind (TAssume (x.1 !!! LR ∉ yield_asm_dom)) fun _ =>
  Spec.bind TGet fun rsold =>
  Spec.bind (TAssume (coro_regs_mem rsold ⊆ x.2)) fun _ =>
  Spec.bind (TPut (yield_saved_pc x.1)) fun _ =>
  Spec.bind (TExist Int) fun r16 =>
  Spec.bind (TExist Int) fun r17 =>
  TVis (Outgoing,yield_output rsold x.1 x.2 r16 r17))

private theorem yield_swaps_length : yield_swaps.flatten.length = 36 := by
  unfold yield_swaps
  rw [← lock]
  rfl

private theorem yield_lookup (i j : Nat) (hi : i < 12) (hj : j < 3)
    (pc : Int) (hpc : pc = yield_addr + (2 + (i : Int) * 3 + j)) :
    yield_asm !! pc = (yield_swap_reg saved(i) i)[j]?.map deep_to_asm_instr := by
  rw [yield_asm,deep_to_asm_instrs_lookup_nat (2+i*3+j) _ _ _ (by omega)]
  unfold yield_code
  rw [List.append_assoc,List.getElem?_append_right (by simp; omega)]
  rw [show 2 + i*3 + j - [Amov R17 coro_state_addr, Amov R16 (ImmediateOp 0)].length =
    i*3 + j by simp; omega]
  rw [List.getElem?_append_left (by rw [yield_swaps_length]; omega)]
  have h : yield_swaps[i]? = some (yield_swap_reg saved(i) i) := by
    unfold yield_swaps
    rw [← lock,List.getElem?_mapIdx,List.getElem?_eq_getElem (show i < saved_registers.length from hi)]
    rfl
  have hall : ∀ k ∈ yield_swaps, k.length = 3 := by
    intro l hl
    obtain ⟨k,he⟩ := List.mem_iff_getElem?.mp hl
    rw [yield_swaps,List.getElem?_mapIdx] at he
    obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp he
    rfl
  obtain ⟨x,hx⟩ : ∃ x, (yield_swap_reg saved(i) i)[j]? = some x :=
    ⟨_,List.getElem?_eq_getElem (show j < (yield_swap_reg saved(i) i).length from hj)⟩
  rw [join_lookup_Some_same_length_2 3 _ i j _ _ hall hj h hx,hx]

private theorem yield_last (j : Nat) (pc : Int) (hp : pc = yield_addr + (38 + j)) :
    yield_asm !! pc =
      [Aload R16 R17 saved_registers.length,Astore LR R17 saved_registers.length,
        Abranch true R16][j]?.map deep_to_asm_instr := by
  rw [yield_asm,deep_to_asm_instrs_lookup_nat (38+j) _ _ _ (by omega)]
  unfold yield_code
  rw [List.getElem?_append_right (by rw [List.length_append,yield_swaps_length]; simp)]
  rw [List.length_append,yield_swaps_length]
  simp

private def swap_regs (old rs : Regs) (i : Nat) (r16 : Int) : Regs :=
  <[PC := yield_addr + (2 + (i : Int) * 3)]>
    (<[R16 := r16]>(<[R17 := coro_state_addr]>(coro_regs_regs_n old i ∪ₘ rs)))

private def swap_mem (old rs : Regs) (m : Mem) (i : Nat) : Mem :=
  coro_regs_mem_n rs i ∪ₘ coro_regs_mem old ∪ₘ m

private theorem read_slot (old rs : Regs) (m : Mem) (i : Nat) (r : Ident)
    (hi : coro_saved_regs[i]? = some r) :
    swap_mem old rs m i !! (coro_state_addr + i) = some (some (old !!! r)) := by
  have hlt := (List.getElem?_eq_some_iff.mp hi).choose
  rw [coro_saved_regs_length] at hlt
  exact (lookup_union_Some_raw _ _ _ _).mpr (.inl
    ((lookup_union_Some_raw _ _ _ _).mpr (.inr
      ⟨(coro_regs_mem_n_lookup_None _ _ _).mpr (.inr (by omega)),
        (coro_regs_mem_lookup_Some i _ _ _ rfl).mpr ⟨r,hi,by omega,rfl⟩⟩)))

private theorem save_slot (old rs : Regs) (m : Mem) (i : Nat) (r : Ident)
    (hi : coro_saved_regs[i]? = some r) :
    <[coro_state_addr + i := some ((coro_regs_regs_n old i ∪ₘ rs) !!! r)]>(swap_mem old rs m i) =
      swap_mem old rs m (i+1) := by
  have hn : coro_regs_regs_n old i !! r = none := by
    refine (coro_regs_regs_n_lookup_None _ _ _).mpr ?_
    intro h
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp h
    rw [List.getElem?_take] at hj
    split at hj
    · have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi).choose
        saved_nodup).mp (hi.trans hj.symm)
      omega
    · contradiction
  rw [swap_mem,swap_mem,insert_union_l,insert_union_l,coro_regs_mem_n_insert _ _ _ _ hi]
  congr 1
  congr 1
  apply coro_regs_mem_n_rs_eq
  intro j
  by_cases he : r = j
  · subst j
    rw [lookup_total_insert_eq]
    unfold getD
    rw [lookup_union_r _ _ _ hn]
  · rw [lookup_total_insert_ne _ _ _ _ he]

private theorem restore_slot (old : Regs) (i : Nat) (hi : i < 12) :
    <[saved(i) := old !!! saved(i)]>(coro_regs_regs_n old i) = coro_regs_regs_n old (i+1) := by
  apply equiv_iff_eq.mp
  intro j
  by_cases he : saved(i) = j
  · subst j
    rw [get?_insert_eq rfl]
    refine ((coro_regs_regs_n_lookup_Some _ _ _ _).mpr ⟨?_,rfl⟩).symm
    rw [List.take_add_one,coro_saved_regs_lookup_saved _ hi]
    simp
  rw [get?_insert_ne he]
  cases hj : coro_regs_regs_n old i !! j with
  | some v =>
    rw [eq_comm,coro_regs_regs_n_lookup_Some,coro_saved_regs_take_saved _ _ hi (Ne.symm he)]
    exact (coro_regs_regs_n_lookup_Some _ _ _ _).mp hj
  | none =>
    rw [eq_comm,coro_regs_regs_n_lookup_None,coro_saved_regs_take_saved _ _ hi (Ne.symm he)]
    exact (coro_regs_regs_n_lookup_None _ _ _).mp hj

private theorem restore_pc (old rs : Regs) :
    <[PC := old !!! PC]>(coro_regs_regs_n old 12 ∪ₘ rs) = coro_regs_regs old ∪ₘ rs := by
  rw [insert_union_l]
  congr 1
  apply equiv_iff_eq.mp
  intro j
  by_cases he : PC = j
  · subst j
    rw [get?_insert_eq rfl]
    exact ((coro_regs_regs_lookup_Some _ _ _).mpr
      ⟨(mem_saved _).mpr (.head _),rfl⟩).symm
  rw [get?_insert_ne he]
  cases hj : coro_regs_regs old !! j with
  | some v =>
    rw [coro_regs_regs_n_lookup_Some,coro_saved_regs_take_PC _ (Ne.symm he)]
    exact (coro_regs_regs_lookup_Some _ _ _).mp hj
  | none =>
    rw [coro_regs_regs_n_lookup_None,coro_saved_regs_take_PC _ (Ne.symm he)]
    exact (coro_regs_regs_lookup_None _ _).mp hj

private abbrev swap_inv (old rs : Regs) (m : Mem) (t : spec asm_event Regs void)
    (_ : Ordinal.{1}) (a : AsmState.{1}) (y : SpecState asm_event Regs) : Prop :=
  ∃ (i : Nat) (r16 : Int), i ≤ saved_registers.length ∧
    y.1 = t ∧ a.asm_cur_instr = ARunning [] ∧
    a.asm_regs = swap_regs old rs i r16 ∧ a.asm_mem = swap_mem old rs m i ∧
    a.asm_instrs = yield_asm ∧ y.2 = yield_saved_pc rs

private theorem saved_other (i : Nat) (hi : i < 12) :
    PC ≠ saved(i) ∧ R16 ≠ saved(i) ∧ R17 ≠ saved(i) := by
  have hm : saved(i) ∈ saved_registers := by
    rw [List.getElem?_eq_getElem (show i < saved_registers.length from hi)]
    exact List.getElem_mem _
  exact ⟨fun h => (by decide : PC ∉ saved_registers) (h.symm ▸ hm),
    fun h => (by decide : R16 ∉ saved_registers) (h.symm ▸ hm),
    fun h => (by decide : R17 ∉ saved_registers) (h.symm ▸ hm)⟩

private theorem swap_next (old rs : Regs) (m : Mem) (t : spec asm_event Regs void)
    (n : Ordinal.{1}) (i : Nat) (a : Int) (hi : i < 12)
    (ih : ∀ k x y, k ⊆ n → swap_inv old rs m t k x y →
      x ⪯{asm_trans,spec_trans asm_event Regs,k,true} y) :
    (⟨ARunning [],swap_regs old rs i a,swap_mem old rs m i,yield_asm⟩ : AsmState.{1})
      ⪯{asm_trans,spec_trans asm_event Regs,n,false} (t,yield_saved_pc rs) := by
  obtain ⟨hpc,h16,h17⟩ := saved_other i hi
  have hr := read_slot old rs m i _ (coro_saved_regs_lookup_saved i hi)
  tstep_i
  rintro p rfl
  rw [yield_lookup i 0 hi (by decide) _ (by rw [swap_regs,lookup_total_insert_eq]; omega)]
  simp only [yield_swap_reg,List.getElem?_cons_zero,Option.map_some,deep_to_asm_instr]
  tstep_i
  simp (disch := decide) only [swap_regs,lookup_total_insert_ne,lookup_total_insert_eq]
  refine ⟨_,hr,?_⟩
  tstep_i
  tstep_i
  rintro p rfl
  simp (disch := decide) only [lookup_total_insert_ne,lookup_total_insert_eq]
  rw [yield_lookup i 1 hi (by decide) _ (by omega)]
  simp only [yield_swap_reg,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,deep_to_asm_instr]
  tstep_i
  simp (disch := first | assumption | decide) only [lookup_total_insert_ne,lookup_total_insert_eq]
  refine ⟨_,hr,?_⟩
  tstep_i
  tstep_i
  rintro p rfl
  simp only [lookup_total_insert_eq]
  rw [yield_lookup i 2 hi (by decide) _ (by omega)]
  simp only [yield_swap_reg,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,deep_to_asm_instr]
  tstep_i
  tstep_i
  apply ih _ _ _ (o_le.refl _)
  refine ⟨i+1,old !!! saved(i),show i+1 ≤ 12 by omega,rfl,rfl,?_,?_,rfl,rfl⟩
  · simp (disch := first | assumption | exact Ne.symm hpc | decide) only
      [op_lookup,lookup_total_insert_ne,lookup_total_insert_eq,insert_insert_same]
    rw [swap_regs,← restore_slot old i hi,← insert_union_l,
      insert_insert_comm hpc,insert_insert_same,insert_insert_comm (show PC ≠ R16 by decide),
      insert_insert_same,insert_insert_comm hpc,insert_insert_same,
      insert_insert_comm h16,insert_insert_comm h17]
    congr 1
    omega
  · exact save_slot old rs m _ _ (coro_saved_regs_lookup_saved i hi)

private theorem yield_absent (pc : Int) (h : pc ∉ yield_asm_dom) :
    yield_asm !! pc = none := by
  rw [yield_asm_dom,← lock,mem_dom_set] at h
  exact Option.eq_none_iff_forall_not_mem.mpr (fun x hx => h (by rw [show yield_asm !! pc = some x from hx]; rfl))

private theorem union_subset_saved {a m : Mem} (hm : a ⊆ m) : a ∪ₘ m = m := by
  apply equiv_iff_eq.mp
  intro j
  rw [lookup_union]
  cases hj : a !! j with
  | none => rfl
  | some x => exact (hm j x hj).symm

private theorem save_pc (old rs : Regs) (m : Mem) (hm : coro_regs_mem old ⊆ m) :
    <[coro_state_addr + (12 : Nat) := some (rs !!! LR)]>(swap_mem old rs m 12) =
      coro_regs_mem (yield_saved_pc rs) ∪ₘ m := by
  have he := union_subset_saved hm
  rw [swap_mem,insert_union_l,insert_union_l,
    coro_regs_mem_n_insert rs _ _ PC (by rw [coro_saved_regs_def]; rfl),
    ← map_union_assoc,he,coro_regs_mem,coro_saved_regs_length]

private def swap_post (old rs : Regs) (m : Mem) (t : spec asm_event Regs void)
    (n : Ordinal.{1}) : Prop :=
  ∀ k, k ⊆ n → ∀ rs' m', yield_output old rs m (old !!! PC) coro_state_addr = EAJump rs' m' →
    (⟨AWaiting,rs',m',yield_asm⟩ : AsmState.{1})
      ⪯{asm_trans,spec_trans asm_event Regs,k,true,option_trace (¡(EAJump rs' m'))}
        (t,yield_saved_pc rs)

private theorem swap_finish (old rs : Regs) (m : Mem) (t : spec asm_event Regs void)
    (n : Ordinal.{1}) (a : Int) (hp : old !!! PC ∉ yield_asm_dom) (hm : coro_regs_mem old ⊆ m)
    (post : swap_post old rs m t n) :
    (⟨ARunning [],swap_regs old rs 12 a,swap_mem old rs m 12,yield_asm⟩ : AsmState.{1})
      ⪯{asm_trans,spec_trans asm_event Regs,n,false} (t,yield_saved_pc rs) := by
  have hr := read_slot old rs m 12 PC (by rw [coro_saved_regs_def]; rfl)
  have hl : coro_regs_regs_n old 12 !! LR = none := by
    rw [coro_regs_regs_n_lookup_None,coro_saved_regs_def]
    decide
  have he : (coro_regs_regs_n old 12 ∪ₘ rs) !!! LR = rs !!! LR := by
    unfold getD
    rw [lookup_union_r _ _ _ hl]
  have hlen : saved_registers.length = 12 := rfl
  tstep_i
  rintro p rfl
  rw [yield_last 0 _ (by rw [swap_regs,lookup_total_insert_eq]; omega)]
  simp only [List.getElem?_cons_zero,Option.map_some,deep_to_asm_instr]
  tstep_i
  simp (disch := decide) only [swap_regs,lookup_total_insert_ne,lookup_total_insert_eq,hlen]
  refine ⟨_,hr,?_⟩
  tstep_i
  tstep_i
  rintro p rfl
  simp (disch := decide) only [lookup_total_insert_ne,lookup_total_insert_eq]
  rw [yield_last 1 _ (by omega)]
  simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,deep_to_asm_instr]
  tstep_i
  simp (disch := decide) only [lookup_total_insert_ne,lookup_total_insert_eq,he,hlen]
  refine ⟨_,hr,?_⟩
  tstep_i
  tstep_i
  rintro p rfl
  simp only [lookup_total_insert_eq]
  rw [yield_last 2 _ (by omega)]
  simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,deep_to_asm_instr]
  tstep_i
  tstep_i
  rintro p rfl
  simp (disch := decide) only [lookup_total_insert_eq,lookup_total_insert_ne,op_lookup,ite_true]
  rw [yield_absent _ hp]
  apply post _ (o_le.refl _)
  rw [yield_output,save_pc _ _ _ hm]
  simp only [insert_insert_same]
  rw [insert_insert_comm (show PC ≠ R16 by decide),insert_insert_same,insert_insert_same,
    insert_insert_comm (show R16 ≠ PC by decide),insert_insert_comm (show R17 ≠ PC by decide),
    restore_pc]

private theorem run_swaps (old rs : Regs) (m : Mem) (t : spec asm_event Regs void)
    (n : Ordinal.{1}) (hp : old !!! PC ∉ yield_asm_dom) (hm : coro_regs_mem old ⊆ m)
    (post : swap_post old rs m t n) :
    (⟨ARunning [],swap_regs old rs 0 0,swap_mem old rs m 0,yield_asm⟩ : AsmState.{1})
      ⪯{asm_trans,spec_trans asm_event Regs,n,true} (t,yield_saved_pc rs) := by
  refine tsim_remember (swap_inv old rs m t) _ _ _ _
    ⟨0,0,Nat.zero_le _,rfl,rfl,rfl,rfl,rfl,rfl⟩ (fun _ _ _ _ _ h => h) ?_
  rintro k hk ih ⟨_,_,_,_⟩ ⟨_,_⟩ ⟨i,a,hi,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change i ≤ 12 at hi
  by_cases he : i = 12
  · subst i
    apply swap_finish old rs m _ k a hp hm
    intro j hj
    exact post _ (o_le.trans hj (o_le.trans (o_le_S k) hk))
  · exact swap_next old rs m _ k i a (by omega) ih

private theorem start_swaps (old rs : Regs) (m : Mem) (t : spec asm_event Regs void)
    (n : Ordinal.{1}) (hp : old !!! PC ∉ yield_asm_dom) (hpc : rs !!! PC = yield_addr)
    (hm : coro_regs_mem old ⊆ m) (post : swap_post old rs m t n) :
    (⟨ARunning [],rs,m,yield_asm⟩ : AsmState.{1})
      ⪯{asm_trans,spec_trans asm_event Regs,n,true} (t,yield_saved_pc rs) := by
  tstep_i
  rintro p rfl
  have hfirst : yield_asm !! yield_addr = some (deep_to_asm_instr (Amov R17 coro_state_addr)) := by
    rw [yield_asm,yield_code,List.cons_append,List.cons_append,deep_to_asm_instrs_cons,get?_insert_eq rfl]
  rw [hpc,hfirst]
  change (⟨ARunning (deep_to_asm_instr (Amov R17 coro_state_addr)),rs,m,yield_asm⟩ : AsmState.{1})
    ⪯{asm_trans,spec_trans asm_event Regs,n,true} _
  rw [deep_to_asm_instr]
  tstep_i
  tstep_i
  tstep_i
  rintro p rfl
  simp (disch := decide) only [lookup_total_insert_ne,lookup_total_insert_eq,hpc]
  rw [yield_asm,deep_to_asm_instrs_lookup_nat 1 _ _ _ (by omega)]
  change (⟨ARunning (deep_to_asm_instr (Amov R16 (ImmediateOp 0))),_,m,yield_asm⟩ : AsmState.{1})
    ⪯{asm_trans,spec_trans asm_event Regs,n,true} _
  rw [deep_to_asm_instr]
  tstep_i
  tstep_i
  have h := run_swaps old rs m t n hp hm post
  have he := union_subset_saved hm
  rw [swap_regs,swap_mem,coro_regs_regs_n_0,coro_regs_mem_n_0,map_empty_union,map_empty_union,he] at h
  simp (disch := decide) only [op_lookup,lookup_total_insert_ne,lookup_total_insert_eq]
  rw [insert_insert_comm (show PC ≠ R16 by decide),insert_insert_same]
  exact h

private def yield_inv (_ : Ordinal.{1}) (a : AsmState.{1}) (y : SpecState asm_event Regs) : Prop :=
  y.1 ≈ yield_spec ∧ a.asm_cur_instr = AWaiting ∧ a.asm_instrs = yield_asm ∧
    y.2 !!! PC ∉ yield_asm_dom

@[rocq_alias dimsum.examples.coroutine.yield_asm_refines_spec]
theorem yield_asm_refines_spec (regs : Regs) (hp : regs !!! PC ∉ yield_asm_dom) :
    trefines (asm_mod yield_asm) (spec_mod yield_spec regs) := by
  apply tsim_implies_trefines
  intro n
  change asm_init yield_asm ⪯{asm_trans,spec_trans asm_event Regs,n,false} (yield_spec,regs)
  refine tsim_remember yield_inv _ _ _ _
    ⟨spec_equiv_equiv.refl _,rfl,rfl,hp⟩ (fun _ _ _ _ _ h => h) ?_
  rintro k _ ih ⟨_,_,_,_⟩ ⟨t,old⟩ ⟨ht,rfl,rfl,ho⟩
  apply (tsim_spec_r_proper asm_event Regs asm_trans k false rfl rfl
    (σ := (t,old)) (τ := (yield_spec,old)) ⟨ht,rfl⟩).mpr
  unfold yield_spec TReceive
  tstep_i
  intro p ins rs m _ _
  tstep_s
  apply spec_rel_tsim_r
  tstep_s
  refine ⟨(rs,m),?_⟩
  apply spec_rel_tsim_r
  tstep_s
  refine ⟨rfl,?_⟩
  apply spec_rel_tsim_r
  tstep_s
  intro hpc
  apply spec_rel_tsim_r
  tstep_s
  intro hlr
  apply spec_rel_tsim_r
  tstep_s
  apply spec_rel_tsim_r
  tstep_s
  intro hm
  apply spec_rel_tsim_r
  tstep_s
  apply spec_rel_tsim_r
  apply start_swaps old rs m _ _ ho hpc hm
  intro j hj rs' m' he
  cases he
  tstep_s
  refine ⟨old !!! PC,?_⟩
  apply spec_rel_tsim_r
  tstep_s
  refine ⟨coro_state_addr,?_⟩
  apply spec_rel_tsim_r
  tstep_s
  refine ⟨rfl,?_⟩
  intro t' ht'
  refine ih _ _ _ hj ⟨ht',rfl,rfl,?_⟩
  change yield_saved_pc rs !!! PC ∉ yield_asm_dom
  rw [yield_saved_pc,lookup_total_insert_eq]
  exact hlr

/-! ## Coroutine linking (438–523) -/

@[rocq_alias dimsum.examples.coroutine.coro_link_filter_case]
inductive CoroLinkFilterCase where
  | CPFInit
  | CPFLeft
  | CPFRight

attribute [rocq_alias dimsum.examples.coroutine.CPFInit] CoroLinkFilterCase.CPFInit
attribute [rocq_alias dimsum.examples.coroutine.CPFLeft] CoroLinkFilterCase.CPFLeft
attribute [rocq_alias dimsum.examples.coroutine.CPFRight] CoroLinkFilterCase.CPFRight
export CoroLinkFilterCase (CPFInit CPFLeft CPFRight)

@[rocq_alias dimsum.examples.coroutine.coro_link_filter_case_inhabited]
instance coro_link_filter_case_inhabited : Inhabited CoroLinkFilterCase := ⟨CPFRight⟩

section Coroutine
variable [RecLabelParams]

@[rocq_alias dimsum.examples.coroutine.coro_link_filter]
def coro_link_filter (fns₁ fns₂ : GSet Ident) :
    LinkRel RecEvent (CoroLinkFilterCase × Option Ident) :=
  fun p s e p' s' e' ok =>
    match s.1, p with
    | CPFInit, none =>
        ∃ f vs h ς, e = ERCall f vs h ς ∧ e' = e ∧ p' = some SPLeft ∧
          ok = decide (f ∈ fns₁) ∧ s' = (CPFLeft,s.2)
    | CPFInit, _ => False
    | CPFLeft, none | CPFRight, none =>
        e' = e ∧ p' = (match s.1 with | CPFRight => some SPRight | _ => some SPLeft) ∧
        s' = s ∧ ok = (match e with | ERCall .. => false | _ => true)
    | CPFLeft, _ =>
        p = some SPLeft ∧
        match e with
        | ERCall f vs h ς =>
            if f = ι"yield" then
              e' = (match s.2 with | some g => ERCall g vs h ς
                                   | none => ERReturn (vs[0]?.getD default) h ς) ∧
              p' = some SPRight ∧ s' = (CPFRight,none) ∧ ok = decide (vs.length = 1)
            else
              e' = e ∧ p' = (if f ∈ fns₂ then some SPRight else none) ∧ s' = s ∧
                ok = decide (f ∉ fns₂)
        | ERReturn .. => e' = e ∧ p' = none ∧ s' = (CPFInit,s.2) ∧ ok = true
    | CPFRight, _ =>
        p = some SPRight ∧
        match e with
        | ERCall f vs h ς =>
            if f = ι"yield" then
              e' = ERReturn (vs[0]?.getD default) h ς ∧ p' = some SPLeft ∧
              s' = (CPFLeft,none) ∧ ok = decide (vs.length = 1)
            else
              e' = e ∧ p' = (if f ∈ fns₁ then some SPLeft else none) ∧ s' = s ∧
                ok = decide (f ∉ fns₁)
        | ERReturn .. => ok = false ∧ e' = e ∧ p' = some SPRight ∧ s' = s

@[rocq_alias dimsum.examples.coroutine.coro_link_trans]
abbrev coro_link_trans (fns₁ fns₂ : GSet Ident) (m₁ m₂ : ModTrans rec_event) :
    ModTrans rec_event := link_trans (coro_link_filter fns₁ fns₂) m₁ m₂

@[rocq_alias dimsum.examples.coroutine.coro_link]
abbrev coro_link (fns₁ fns₂ : GSet Ident) (finit : Ident) (m₁ m₂ : Module rec_event) :
    Module rec_event :=
  ⟨coro_link_trans fns₁ fns₂ m₁.m_trans m₂.m_trans,
    (((MLFRun none,(CPFInit,some finit)),m₁.m_init),m₂.m_init)⟩

@[rocq_alias dimsum.examples.coroutine.coro_link_trefines]
theorem coro_link_trefines (m₁ m₁' m₂ m₂' : Module.{s,0} rec_event)
    (fns₁ fns₂ : GSet Ident) (finit : Ident) [VisNoAng m₁.m_trans] [VisNoAng m₂.m_trans] :
    trefines m₁ m₁' → trefines m₂ m₂' →
    trefines (coro_link fns₁ fns₂ finit m₁ m₂) (coro_link fns₁ fns₂ finit m₁' m₂') :=
  link_mod_trefines (coro_link_filter fns₁ fns₂) m₁ m₂ m₁' m₂' (CPFInit,some finit)

end Coroutine

/-! ## Linking with two Rec-to-Asm wrappers (526–961) -/

section CoroSpec
attribute [local instance] default_rec_label_params
local bi (UPred rec_to_asmUR)
local notation "Res" => UPred rec_to_asmUR
local notation "Stack" => List RecToAsmStackItem
private abbrev RT := ModTrans.{1,0} rec_event
local notation "YT" => spec asm_event Regs void
local notation "Y" => ι"yield"
local notation "YMap" => (<[Y := yield_addr]>(∅ : GMap Ident Int))
local notation "YTable" => r2a_f2i_incl YMap yield_asm_dom

private structure Layout where
  fns₁ : GSet Ident
  fns₂ : GSet Ident
  ins₁ : GSet Int
  ins₂ : GSet Int
  ft₁ : GMap Ident Int
  ft₂ : GMap Ident Int
  hyf : Y ∉ fns₁ ∪ fns₂
  hi : ins₁ ## ins₂
  hf : fns₁ ## fns₂
  hy : yield_asm_dom ## ins₁ ∪ ins₂
  hy₁ : ft₁ !! Y = some yield_addr
  hy₂ : ft₂ !! Y = some yield_addr
  hw₁ : f2i_fns_ins_wf ft₁ fns₁ ins₁
  hw₂ : f2i_fns_ins_wf ft₂ fns₂ ins₂
  hag : map_agree ft₁ ft₂

private abbrev Layout.ins (d : Layout) := yield_asm_dom ∪ d.ins₁ ∪ d.ins₂
private abbrev Layout.ft (d : Layout) := d.ft₁ ∪ₘ d.ft₂
private abbrev Layout.left (d : Layout) := r2a_f2i_incl d.ft₁ d.ins₁
private abbrev Layout.right (d : Layout) := r2a_f2i_incl d.ft₂ d.ins₂

private abbrev linked (d : Layout) (l r : RT) :=
  asm_link_trans yield_asm_dom (d.ins₁ ∪ d.ins₂) (spec_trans asm_event Regs)
    (asm_link_trans d.ins₁ d.ins₂
      (rec_to_asm_trans d.ins₁ d.ft₁ l) (rec_to_asm_trans d.ins₂ d.ft₂ r))

private abbrev wrapped (d : Layout) (l r : RT) :=
  rec_to_asm_trans d.ins d.ft (coro_link_trans d.fns₁ d.fns₂ l r)

private abbrev active (d : Layout) (yr : Regs) (ssz : Nat) (other combined : Res) : Res :=
  iprop(YTable ∗ d.left ∗ d.right ∗ r2a_mem_stack (yr !!! SP) ssz ∗
    r2a_mem_map (coro_regs_mem yr) ∗ other ∗ combined)

private def coro_inv (d : Layout) (l r : RT) (_ : Ordinal.{1}) (a : (linked d l r).m_state)
    (b : (wrapped d l r).m_state) : Prop :=
  match a,b with
  | (((py,sy),(yt,yr)),(((pc,sc),((sm₁,x₁),((pp₁,R2A cs₁ lr₁),z₁))),
        ((sm₂,x₂),((pp₂,R2A cs₂ lr₂),z₂)))),
    ((sm,(((lc,c),x₁'),x₂')),((pp,R2A cs lr),z)) =>
    ∃ cret cregs rx₁ rx₂ rx,
      z₁ = uPred_shrink rx₁ ∧ z₂ = uPred_shrink rx₂ ∧ z = uPred_shrink rx ∧
      yt ≈ yield_spec ∧ x₁' = x₁ ∧ x₂' = x₂ ∧
      py = MLFRun (some SPRight) ∧ sy = none ∧ sc = none ∧
      sm = SMProg ∧ pp = PPInside ∧ cs = [R2AI false cret cregs] ∧
      cret ∉ d.ins ∧
      match c.1 with
      | CPFLeft => ∃ ssz,
          pc = MLFRun (some SPLeft) ∧ sm₁ = SMProg ∧ pp₁ = PPInside ∧ cs₁ = cs ∧
          map_scramble touched_registers lr lr₁ ∧ (rx₁ ⊣⊢ active d yr ssz rx₂ rx) ∧
          sm₂ = SMFilter ∧ pp₂ = PPOutside ∧
          (match c.2 with
           | some _ => cs₂ = []
           | none => ∃ regs₁ ret₂ regs₂,
             cs₂ = [R2AI true (yr !!! PC) regs₁,R2AI false ret₂ regs₂] ∧
             map_preserved saved_registers regs₁ yr) ∧
          lc = MLFRun (some SPLeft) ∧ yr !!! PC ∈ d.ins₂ ∧
          (match c.2 with
           | some f => d.ft₂ !! f = some (yr !!! PC) ∧ f ∈ d.fns₂
           | none => True)
      | CPFRight => ∃ ssz regs₁ ret₂ regs₂,
          pc = MLFRun (some SPRight) ∧ sm₁ = SMFilter ∧ pp₁ = PPOutside ∧
          cs₁ = [R2AI true (yr !!! PC) regs₁,R2AI false cret cregs] ∧
          map_preserved saved_registers regs₁ yr ∧
          map_scramble touched_registers lr lr₂ ∧ (rx₂ ⊣⊢ active d yr ssz rx₁ rx) ∧
          sm₂ = SMProg ∧ pp₂ = PPInside ∧ cs₂ = [R2AI false ret₂ regs₂] ∧
          lc = MLFRun (some SPRight) ∧ yr !!! PC ∈ d.ins₁
      | CPFInit => False

private abbrev resume_coro (d : Layout) (l r : RT) (n : Ordinal.{1}) : Prop :=
  ∀ k a b, k ⊆ n → coro_inv d l r k a b → a ⪯{linked d l r,wrapped d l r,k,true} b

private abbrev Control := CoroLinkFilterCase × Option Ident

-- Give each product its expected type from the surrounding transition.
-- Keeping the constructors visible lets instance search descend both links.
local macro "at_prog " x:term:max sm:term:max pp:term:max cs:term:max lr:term:max rx:term:max : term =>
  `((($sm,$x),(($pp,R2A $cs $lr),uPred_shrink $rx)))

local macro "at_link " yt:term:max yr:term:max pc:term:max a:term:max b:term:max : term =>
  `((((MLFRun (some SPRight),none),($yt,$yr)),((($pc,none),$a),$b)))

local macro "at_wrap " x:term:max y:term:max lc:term:max c:term:max cs:term:max lr:term:max rx:term:max :
    term =>
  `(at_prog ((($lc,$c),$x),$y) SMProg PPInside $cs $lr $rx)

private theorem enter_left (d : Layout) (l r : RT) (n : Ordinal.{1})
    (x : l.m_state) (y : r.m_state) (yt : YT) (yr : Regs) (e : RecEvent) (c : Control)
    (other : (rec_to_asm_trans d.ins₂ d.ft₂ r).m_state)
    (cs₁ cs : Stack) (lr₁ lr : Regs) (rx₁ rx : Res)
    (loop : resume_coro d l r n)
    (h : ∀ x, coro_inv d l r n
      (at_link yt yr (MLFRun (some SPLeft)) (at_prog x SMProg PPInside cs₁ lr₁ rx₁) other)
      (at_wrap x y (MLFRun (some SPLeft)) c cs lr rx)) :
    at_link yt yr (MLFRun (some SPLeft)) (at_prog x (SMProgRecv (Incoming,e)) PPInside cs₁ lr₁ rx₁) other
      ⪯{linked d l r,wrapped d l r,n,true}
      at_wrap x y (MLFRecv SPLeft e) c cs lr rx := by
  refine tsim_mirror l x
    (fun m => linked d m r)
    (fun m => wrapped d m r)
    (fun z => at_link yt yr (MLFRun (some SPLeft)) (at_prog z (SMProgRecv (Incoming,e)) PPInside cs₁ lr₁ rx₁) other)
    (fun z => at_wrap z y (MLFRecv SPLeft e) c cs lr rx) _ _ ?_
  intro z j hj step
  tstep_both
  apply step
  rintro (_|a) Q hs hloop
  · tstep_trace
    exact ⟨none,tsim_mirror_s _ _ (fun _ => _) (fun _ => _) _ _ _ _ hs hloop⟩
  rintro he
  subst a
  tstep_trace
  refine ⟨¿e,rfl,steps_spec_step_end _ _ _ _ _ hs ?_⟩
  intro w hw
  exact TTraceEnd ⟨w,hw,loop _ _ _ (o_le.trans (o_le_S j) hj) (h w)⟩ .nil

private theorem enter_right (d : Layout) (l r : RT) (n : Ordinal.{1})
    (x : l.m_state) (y : r.m_state) (yt : YT) (yr : Regs) (e : RecEvent) (c : Control)
    (other : (rec_to_asm_trans d.ins₁ d.ft₁ l).m_state)
    (cs₁ cs : Stack) (lr₁ lr : Regs) (rx₁ rx : Res)
    (loop : resume_coro d l r n)
    (h : ∀ y, coro_inv d l r n
      (at_link yt yr (MLFRun (some SPRight)) other (at_prog y SMProg PPInside cs₁ lr₁ rx₁))
      (at_wrap x y (MLFRun (some SPRight)) c cs lr rx)) :
    at_link yt yr (MLFRun (some SPRight)) other (at_prog y (SMProgRecv (Incoming,e)) PPInside cs₁ lr₁ rx₁)
      ⪯{linked d l r,wrapped d l r,n,true}
      at_wrap x y (MLFRecv SPRight e) c cs lr rx := by
  refine tsim_mirror r y
    (linked d l)
    (wrapped d l)
    (fun z => at_link yt yr (MLFRun (some SPRight)) other (at_prog z (SMProgRecv (Incoming,e)) PPInside cs₁ lr₁ rx₁))
    (fun z => at_wrap x z (MLFRecv SPRight e) c cs lr rx) _ _ ?_
  intro z j hj step
  tstep_both
  apply step
  rintro (_|a) Q hs hloop
  · tstep_trace
    exact ⟨none,tsim_mirror_s _ _ (fun _ => _) (fun _ => _) _ _ _ _ hs hloop⟩
  rintro he
  subst a
  tstep_trace
  refine ⟨¿e,rfl,steps_spec_step_end _ _ _ _ _ hs ?_⟩
  intro w hw
  exact TTraceEnd ⟨w,hw,loop _ _ _ (o_le.trans (o_le_S j) hj) (h w)⟩ .nil

private theorem resume_mono {d : Layout} {l r : RT} {n k : Ordinal}
    (loop : resume_coro d l r n) (hk : k ⊆ n) : resume_coro d l r k :=
  fun _ _ _ h => loop _ _ _ (o_le.trans h hk)

private theorem yield_address : yield_addr ∈ yield_asm_dom := by
  rw [yield_asm_dom,← lock,mem_dom_set,yield_asm,deep_to_asm_instrs_lookup_nat 0 _ _ _ (by omega)]
  rfl

private theorem yield_wf : f2i_fns_ins_wf YMap {Y} yield_asm_dom := by
  constructor
  · intro f i hi
    simp only [get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,_root_.or_false] at hi
    obtain ⟨rfl,rfl⟩ := hi
    exact iff_of_true yield_address (LawfulSet.mem_singleton.mpr rfl)
  · intro f hf
    cases LawfulSet.mem_singleton.mp hf
    exact mem_dom_set.mpr (Option.isSome_iff_exists.mpr ⟨_,get?_insert_eq rfl⟩)

private theorem table_split (d : Layout)
    (h₁ : map_Forall (fun f i => i ∉ d.ins₂ ∨ d.ft₂ !! f = some i) d.ft₁)
    (h₂ : map_Forall (fun f i => i ∉ d.ins₁ ∨ d.ft₁ !! f = some i) d.ft₂)
    (hy : map_Forall (fun f i => f = Y ∨ i ∉ yield_asm_dom) d.ft) :
    r2a_f2i_incl d.ft d.ins ⊣⊢ (YTable ∗ d.left) ∗ d.right := by
  have hft : r2a_f2i_incl d.ft d.ins ⊣⊢
      r2a_f2i_incl d.ft₁ (yield_asm_dom ∪ d.ins₁) ∗ d.right := by
    apply r2a_f2i_incl_union _ _ _ _ d.hag
    · intro i f hi he
      rcases LawfulSet.mem_union.mp hi with hi | hi
      · have he' : d.ft !! f = some i := by
          unfold Layout.ft
          rw [show d.ft₁ ∪ₘ d.ft₂ = d.ft₂ ∪ₘ d.ft₁ from map_union_comm_agree _ _ d.hag]
          exact (lookup_union_Some_raw _ _ _ _).mpr (.inl he)
        obtain rfl := (hy f i he').resolve_right (fun h => h hi)
        rw [d.hy₂] at he
        exact he ▸ d.hy₁
      · exact (h₂ _ _ he).resolve_left (fun h => h hi)
    · exact fun i f hi he => (h₁ _ _ he).resolve_left (fun h => h hi)
  rw [hft.to_eq]
  have hag : map_agree YMap d.ft₁ := by
    apply map_agree_spec.mpr
    intro f a b ha hb
    simp only [get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,_root_.or_false] at ha
    obtain ⟨rfl,rfl⟩ := ha
    exact Option.some.inj (d.hy₁.symm.trans hb)
  have hu : YMap ∪ₘ d.ft₁ = d.ft₁ := by
    apply equiv_iff_eq.mp
    intro f
    by_cases he : Y = f
    · subst f
      rw [lookup_union,get?_insert_eq rfl,d.hy₁]
      rfl
    · rw [lookup_union_r _ _ _ (by rw [get?_insert_ne he,get?_empty])]
  have hy' := r2a_f2i_incl_union YMap d.ft₁ yield_asm_dom d.ins₁ hag
  rw [hu] at hy'
  rw [(hy' (by
    intro i f hi he
    have hyf := hy f i ((lookup_union_Some_raw _ _ _ _).mpr (.inl he))
    obtain rfl := hyf.resolve_right (fun h => h hi)
    rw [get?_insert_eq rfl,← d.hy₁,he]) (by
    intro i f _ he
    simp only [get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,_root_.or_false] at he
    obtain ⟨rfl,rfl⟩ := he
    exact d.hy₁)).to_eq]
  exact .rfl

private abbrev init_res (mo : Mem) (table : Res) : Res :=
  iprop(r2a_mem_map mo ∗ ([∗map] p ↦ b ∈ (∅ : GMap Prov (GMap Int RecVal)), p ↦∗h b) ∗ table)

private abbrev saved_mem (yr : Regs) (ssz : Nat) :=
  r2a_mem_stack_mem (yr !!! SP) ssz ∪ₘ coro_regs_mem yr

private theorem initial_call (d : Layout) (l r : RT) (x : l.m_state) (y : r.m_state)
    (finit : Ident) (yr : Regs) (ssz : Nat) (n : Ordinal.{1})
    (hinit : d.ft₂ !! finit = some (yr !!! PC)) (hf : finit ∈ d.fns₂)
    (hpc : yr !!! PC ∈ d.ins₂)
    (hsplit : r2a_f2i_incl d.ft d.ins ⊣⊢ (YTable ∗ d.left) ∗ d.right)
    (hm : r2a_mem_stack_mem (yr !!! SP) ssz ##ₘ coro_regs_mem yr)
    (loop : resume_coro d l r n) :
    (((MLFRun none,none),(yield_spec,yr)),(((MLFRun none,none),
      at_prog x SMFilter PPOutside [] ∅ (init_res ∅ d.left)),
      at_prog y SMFilter PPOutside [] ∅ (init_res ∅ d.right)))
      ⪯{linked d l r,wrapped d l r,n,false}
      at_prog (((MLFRun none,(CPFInit,some finit)),x),y) SMFilter PPOutside [] ∅
        (init_res (saved_mem yr ssz) (r2a_f2i_incl d.ft d.ins)) := by
  tstep_i
  rintro e p s e' ok ⟨he',rfl,hs⟩
  subst e'
  cases e with
  | EASyscallCall args m => exact False.elim (hs.2.2.2 rfl)
  | EASyscallRet v m => cases hs.1
  | EAJump rs m =>
    obtain ⟨_,rfl,he,_⟩ := hs
    tstep_s
    refine ⟨_,rfl,?_⟩
    tstep_s
    intro b h sz vs avs
    cases b
    case false =>
      rintro v a _ regs tail heq
      cases heq
    intro f ha hi hl rx hsat
    tstep_s
    refine ⟨ERCall f vs h (),SPLeft,(CPFLeft,some finit),_,decide (f ∈ d.fns₁),
      ⟨f,vs,h,(),rfl,rfl,rfl,rfl,rfl⟩,rfl,?_⟩
    tstep_s
    intro hfn
    simp only [link_to_case,ite_true]
    iSatStart hsat
    rw [init_res,hsplit.to_eq]
    iintro ⟨⟨hm₀,-,⟨hy,#ht⟩,#ht'⟩,hpre,hx⟩
    iSatStop hsat
    have hlpc : rs !!! PC ∈ d.ins₁ := by
      iSatStart hsat
      icases hpre with ⟨-,hcall,-⟩
      ihave %hc := f2i_fns_ins_wf_in_fns d.ft₁ _ _ f _ d.hw₁ hfn $$ ht hcall
      iSatStop
      exact hc
    have hu : rs !!! PC ∈ d.ins₁ ∪ d.ins₂ := LawfulSet.mem_union.mpr (.inl hlpc)
    rw [ite_eq_right (fun h => d.hy _ ⟨h,hu⟩),ite_eq_left hu] at he
    cases he
    tstep_i
    rintro e p s e' ok ⟨he',rfl,hs⟩ hx
    cases he'
    cases hx
    obtain ⟨_,rfl,hp,_⟩ := hs
    rw [ite_eq_left hlpc] at hp
    cases hp
    simp only [link_to_case,ite_true]
    tstep_i
    rintro e ha'
    cases ha'
    tstep_i
    refine ⟨true,h,sz,vs,avs,f,ha,hlpc,?_,active d yr ssz (init_res ∅ d.right) rx,?_,?_⟩
    · exact fun h => hl (LawfulSet.mem_union.mpr (.inl (LawfulSet.mem_union.mpr (.inr h))))
    · iSatMono hsat
      rw [saved_mem,(r2a_mem_map_union _ _ hm).to_eq]
      icases hm₀ with ⟨hs,hc⟩
      ihave hs' := r2a_mem_stack_init _ _ $$ hs
      unfold init_res active r2a_mem_map
      simp only [bigSepM_empty.to_eq,emp_sep.to_eq]
      iframe
      iframe ht ht'
    apply enter_left d l r _ x y _ _ _ _ _ _ _ _ _ _ _ loop
    intro z
    exact ⟨_,_,_,_,_,rfl,rfl,rfl,spec_equiv_equiv.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      hl,ssz,rfl,rfl,rfl,rfl,map_scramble_eq _ _,.rfl,rfl,rfl,rfl,rfl,hpc,hinit,hf⟩

private abbrev restore_regs (yr rs : Regs) (a b : Int) :=
  <[R16 := a]>(<[R17 := b]>(coro_regs_regs yr ∪ₘ rs))

private theorem restore_entry (yr rs : Regs) (a b : Int) :
    restore_regs yr rs a b !!! PC = yr !!! PC := by
  rw [restore_regs,lookup_total_insert_ne _ _ _ _ (by decide : R16 ≠ PC),
    lookup_total_insert_ne _ _ _ _ (by decide : R17 ≠ PC)]
  exact coro_regs_regs_lookup_in _ _ _ (by decide)

private theorem restore_stack (yr rs : Regs) (a b : Int) :
    restore_regs yr rs a b !!! SP = yr !!! SP := by
  rw [restore_regs,lookup_total_insert_ne _ _ _ _ (by decide : R16 ≠ SP),
    lookup_total_insert_ne _ _ _ _ (by decide : R17 ≠ SP)]
  exact coro_regs_regs_lookup_in _ _ _ (by decide)

private theorem restore_lr (yr rs : Regs) (a b : Int) :
    restore_regs yr rs a b !!! LR = rs !!! LR := by
  rw [restore_regs,lookup_total_insert_ne _ _ _ _ (by decide : R16 ≠ LR),
    lookup_total_insert_ne _ _ _ _ (by decide : R17 ≠ LR)]
  exact coro_regs_regs_lookup_not_in _ _ _ (by decide)

private theorem restore_value (yr rs : Regs) (a b : Int) :
    restore_regs yr rs a b !!! R0 = rs !!! R0 := by
  rw [restore_regs,lookup_total_insert_ne _ _ _ _ (by decide : R16 ≠ R0),
    lookup_total_insert_ne _ _ _ _ (by decide : R17 ≠ R0)]
  exact coro_regs_regs_lookup_not_in _ _ _ (by decide)

private theorem restore_args (yr rs : Regs) (a b : Int) :
    map_preserved args_registers rs (restore_regs yr rs a b) := by
  rw [restore_regs,map_preserved_insert_r_not_in _ _ _ _ _ (by decide),
    map_preserved_insert_r_not_in _ _ _ _ _ (by decide)]
  exact coro_regs_regs_args_preserved _ _

private theorem restore_saved (yr rs old : Regs) (a b : Int)
    (h : map_preserved saved_registers old yr) :
    map_preserved saved_registers old (restore_regs yr rs a b) := by
  rw [restore_regs,map_preserved_insert_r_not_in _ _ _ _ _ (by decide),
    map_preserved_insert_r_not_in _ _ _ _ _ (by decide)]
  exact coro_regs_regs_saved_preserved _ _ _ h

private theorem restore_touched (yr rs lr prev : Regs) (a b : Int)
    (hl : map_scramble touched_registers lr prev) (hp : map_scramble touched_registers prev rs) :
    map_scramble touched_registers lr (restore_regs yr rs a b) := by
  rw [restore_regs,map_scramble_insert_r_in _ _ _ _ _ (by decide),
    map_scramble_insert_r_in _ _ _ _ _ (by decide)]
  exact coro_regs_regs_touched_scramble _ _ _ (Trans.trans hl hp)

private theorem saved_preserved (rs : Regs) : map_preserved saved_registers rs (yield_saved_pc rs) := by
  rw [yield_saved_pc,map_preserved_insert_r_not_in _ _ _ _ _ (by decide)]
  exact map_preserved_eq _ _

private theorem yield_steps (d : Layout) (l r : RT) (n : Ordinal.{1})
    (yt : YT) (yr rs : Regs) (m : Mem)
    (inner : (asm_link_trans d.ins₁ d.ins₂ (rec_to_asm_trans d.ins₁ d.ft₁ l)
      (rec_to_asm_trans d.ins₂ d.ft₂ r)).m_state)
    (src : (wrapped d l r).m_state)
    (ht : yt ≈ yield_spec) (hp : rs !!! PC = yield_addr) (hl : rs !!! LR ∉ yield_asm_dom)
    (hm : coro_regs_mem yr ⊆ m) (hy : yr !!! PC ∈ d.ins₁ ∪ d.ins₂)
    (k : ∀ t : YT, t ≈ yield_spec → ∀ a b,
       (((MLFRecv SPRight (yield_output yr rs m a b),none),(t,yield_saved_pc rs)),inner)
        ⪯{linked d l r,wrapped d l r,n,true} src) :
    (((MLFRecv SPLeft (EAJump rs m),none),(yt,yr)),inner)
      ⪯{linked d l r,wrapped d l r,n,true} src := by
  unfold yield_spec TReceive at ht
  haveI : SpecEq yt _ := ⟨ht⟩
  tstep_i
  intro_spec
  tstep_i
  rintro ⟨rs',m'⟩
  intro_spec
  tstep_i
  intro he
  cases he
  intro_spec
  tstep_i
  refine ⟨hp,?_⟩
  intro_spec
  tstep_i
  refine ⟨hl,?_⟩
  intro_spec
  tstep_i
  intro_spec
  tstep_i
  refine ⟨hm,?_⟩
  intro_spec
  tstep_i
  intro_spec
  tstep_i
  intro a
  intro_spec
  tstep_i
  intro b
  intro_spec
  tstep_i
  rintro p s e ok ⟨he,rfl,hs⟩ _
  subst e
  obtain ⟨_,rfl,hp',_⟩ := hs
  rw [show restore_regs yr rs a b !!! PC = yr !!! PC from restore_entry _ _ _ _,
    ite_eq_right (fun h => d.hy _ ⟨h,hy⟩),ite_eq_left hy] at hp'
  subst p
  intro t h
  exact k t h a b

private abbrev payload (rs : Regs) (m : Mem) (sz : Nat) (h : HeapState)
    (vs : List RecVal) (avs : List Int) : Res :=
  iprop(r2a_mem_inv (rs !!! SP) sz m ∗ r2a_heap_inv h ∗
    [∗list] _i ↦ v;av ∈ vs;avs, r2a_val_rel v av)

private abbrev call_res (f : Ident) (rs : Regs) (m : Mem) (sz : Nat) (h : HeapState)
    (vs : List RecVal) (avs : List Int) : Res :=
  iprop(payload rs m sz h vs avs ∗ r2a_f2i_incl (<[f := rs !!! PC]>∅) ∅ ∗ True)

private abbrev yield_sat (d : Layout) (yr rs : Regs) (m : Mem) (ssz sz : Nat) (h : HeapState)
    (vs : List RecVal) (avs : List Int) (rest other combined : Res) : Prop :=
  satisfiable iprop(rest ∗ call_res Y rs m sz h vs avs ∗ active d yr ssz other combined)

private theorem yield_pre {d : Layout} {yr rs : Regs} {m : Mem} {ssz sz : Nat} {h : HeapState}
    {vs : List RecVal} {avs : List Int} {rest other combined : Res}
    (hs : yield_sat d yr rs m ssz sz h vs avs rest other combined) :
    rs !!! PC = yield_addr ∧ coro_regs_mem yr ⊆ m := by
  unfold yield_sat call_res active payload at hs
  iSatStart hs
  iintro ⟨-,⟨⟨hm,-,-⟩,ht,-⟩,hy,-,-,-,hc,-⟩
  ihave %he := r2a_f2i_incl_agree_f Y _ _ _ _ _ _ (get?_insert_eq rfl)
    (get?_insert_eq rfl) $$ ht hy
  ihave %hl := r2a_mem_lookup_big _ _ _ _ $$ hm hc
  iSatStop
  exact ⟨he,hl⟩

private theorem yield_first {d : Layout} {yr rs : Regs} {m : Mem} {ssz sz : Nat} {h : HeapState}
    {vs : List RecVal} {avs : List Int} {rest other combined : Res}
    (a b : Int) (f : Ident) (hf : d.ft₂ !! f = some (yr !!! PC))
    (hs : yield_sat d yr rs m ssz sz h vs avs rest other combined) :
    satisfiable iprop(other ∗
      call_res f (restore_regs yr rs a b) (coro_regs_mem (yield_saved_pc rs) ∪ₘ m) ssz h vs avs ∗
        active d (yield_saved_pc rs) sz rest combined) := by
  unfold yield_sat call_res active payload at *
  rw [restore_stack,restore_entry,show yield_saved_pc rs !!! SP = rs !!! SP from
    lookup_total_insert_ne _ _ _ _ (by decide : PC ≠ SP)]
  iSatMonoBupd hs
  iintro ⟨hrest,⟨⟨hm,hh,hv⟩,-⟩,hy,h₁,#h₂,hs,hc,ho,hx⟩
  ihave ⟨hm,hs'⟩ := r2a_mem_swap_stack _ _ _ _ _ $$ hm hs
  imod r2a_mem_update_big _ _ _ _ _ (coro_regs_mem_dom _ _) $$ hm hc with ⟨hc',hm⟩
  imodintro
  ihave hf' := r2a_f2i_incl_single _ _ _ _ hf $$ h₂
  iframe
  iframe h₂ hf'

private theorem yield_return {d : Layout} {yr rs : Regs} {m : Mem} {ssz sz : Nat}
    {h : HeapState} {v : RecVal} {avs : List Int} {rest other combined : Res}
    (a b : Int) (ha : r2a_args_pure 0 avs rs)
    (hs : yield_sat d yr rs m ssz sz h [v] avs rest other combined) :
    satisfiable iprop(other ∗
      (payload (restore_regs yr rs a b) (coro_regs_mem (yield_saved_pc rs) ∪ₘ m) ssz h [v]
        [rs !!! R0] ∗ True) ∗ active d (yield_saved_pc rs) sz rest combined) := by
  unfold yield_sat call_res active payload at *
  rw [restore_stack,show yield_saved_pc rs !!! SP = rs !!! SP from
    lookup_total_insert_ne _ _ _ _ (by decide : PC ≠ SP),
    bigSepL2_cons.to_eq,bigSepL2_nil.to_eq]
  iSatMonoBupd hs
  iintro ⟨hrest,⟨⟨hm,hh,hv⟩,-⟩,hy,h₁,h₂,hs,hc,ho,hx⟩
  ihave hv := r2a_args_intro 0 [v] avs rs ha $$ hv
  rw [(r2a_args_cons _ _ _ _ R0 rfl).to_eq,(r2a_args_nil _ _).to_eq]
  icases hv with ⟨hv,-⟩
  ihave ⟨hm,hs'⟩ := r2a_mem_swap_stack _ _ _ _ _ $$ hm hs
  imod r2a_mem_update_big _ _ _ _ _ (coro_regs_mem_dom _ _) $$ hm hc with ⟨hc',hm⟩
  imodintro
  iframe

private theorem yield_to_right (d : Layout) (l r : RT) (n : Ordinal.{1})
    (x : l.m_state) (y : r.m_state) (yt : YT) (yr : Regs) (finit : Option Ident)
    (cret : Int) (cregs lr lr₁ lr₂ : Regs) (cs₂ : Stack)
    (ssz : Nat) (rx₂ rx : Res) (vs : List RecVal) (h : HeapState)
    (ht : yt ≈ yield_spec) (hret : cret ∉ d.ins) (hsc : map_scramble touched_registers lr lr₁)
    (hc : match finit with
      | some _ => cs₂ = []
      | none => ∃ regs₁ ret₂ regs₂,
          cs₂ = [R2AI true (yr !!! PC) regs₁,R2AI false ret₂ regs₂] ∧
          map_preserved saved_registers regs₁ yr)
    (hy : yr !!! PC ∈ d.ins₂)
    (hf : match finit with
      | some f => d.ft₂ !! f = some (yr !!! PC) ∧ f ∈ d.fns₂
      | none => True)
    (hlen : vs.length = 1) (loop : resume_coro d l r n) :
    at_link yt yr (MLFRun (some SPLeft))
      (at_prog x (SMFilterRecv (Outgoing,ERCall Y vs h ())) PPInside [R2AI false cret cregs]
        lr₁ (active d yr ssz rx₂ rx))
      (at_prog y SMFilter PPOutside cs₂ lr₂ rx₂)
    ⪯{linked d l r,wrapped d l r,n,true}
    at_wrap x y (MLFRecv SPRight (match finit with
      | some f => ERCall f vs h ()
      | none => ERReturn (vs[0]?.getD default) h ()))
      (CPFRight,none) [R2AI false cret cregs] lr rx := by
  tstep_i
  intro _ rs m sz avs ha hpc hl hscr rest hs
  have hsat : yield_sat d yr rs m ssz sz h vs avs rest rx₂ rx := hs
  obtain ⟨hp,hm⟩ := yield_pre hsat
  have hy1 : yield_addr ∉ d.ins₁ := fun h => d.hy _ ⟨yield_address,LawfulSet.mem_union.mpr (.inl h)⟩
  have hy2 : yield_addr ∉ d.ins₂ := fun h => d.hy _ ⟨yield_address,LawfulSet.mem_union.mpr (.inr h)⟩
  rintro p s ev ok ⟨he,rfl,_,rfl,hp',_⟩ _
  subst ev
  rw [hp,ite_eq_right hy1,ite_eq_right hy2] at hp'
  subst p
  rintro p s ev ok ⟨he,rfl,_,rfl,hp',_⟩ _
  subst ev
  rw [hp,ite_eq_left yield_address] at hp'
  subst p
  simp only [link_to_case,ite_true]
  apply yield_steps d l r _ _ _ _ _ _ _ ht hp
    (fun hy => d.hy _ ⟨hy,LawfulSet.mem_union.mpr (.inl hl)⟩) hm
    (LawfulSet.mem_union.mpr (.inr hy))
  intro t ht' a b
  tstep_i
  rintro e p s e' ok ⟨he,rfl,hs'⟩ he'
  cases he
  cases he'
  obtain ⟨_,rfl,hp',_⟩ := hs'
  rw [show restore_regs yr rs a b !!! PC = yr !!! PC from restore_entry _ _ _ _,
    ite_eq_right (fun h => d.hi _ ⟨h,hy⟩),ite_eq_left hy] at hp'
  cases hp'
  simp only [link_to_case,ite_true]
  tstep_i
  rintro e eq
  cases eq
  tstep_i

  cases finit with
  | some f =>
    change cs₂ = [] at hc
    subst cs₂
    refine ⟨true,h,ssz,vs,avs,f,r2a_args_pure_mono _ _ _ _ (restore_args yr rs a b) ha,
      ?_,?_,active d (yield_saved_pc rs) sz rest rx, yield_first a b f hf.1 hsat,?_⟩
    · exact (restore_entry yr rs a b).symm ▸ hy
    · rw [restore_lr]
      exact fun h => d.hi _ ⟨hl,h⟩
    apply enter_right d l r _ x y _ _ _ _ _ _ _ _ _ _ _ loop
    intro w
    refine ⟨cret,cregs,rest,_,rx,rfl,rfl,rfl,ht',rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hret,
      sz,rs,restore_regs yr rs a b !!! LR,restore_regs yr rs a b,rfl,rfl,rfl,?_,saved_preserved rs,
      restore_touched yr rs lr lr₁ a b hsc hscr,.rfl,rfl,rfl,rfl,rfl,?_⟩
    · rw [yield_saved_pc,lookup_total_insert_eq]
    · rwa [yield_saved_pc,lookup_total_insert_eq]
  | none =>
    obtain ⟨regs₁,ret₂,regs₂,rfl,hkeep⟩ := hc
    obtain _|⟨v,_|⟨w,ws⟩⟩ := vs <;> try cases hlen
    refine ⟨false,h,ssz,[v],[rs !!! R0],v,rs !!! R0,⟨rfl,rfl⟩,regs₁,[R2AI false ret₂ regs₂],
      ?_,⟨restore_value yr rs a b,restore_saved yr rs _ a b hkeep⟩,
      active d (yield_saved_pc rs) sz rest rx, yield_return a b ha hsat,?_⟩
    · rw [restore_entry]
    apply enter_right d l r _ x y _ _ _ _ _ _ _ _ _ _ _ loop
    intro w
    refine ⟨cret,cregs,rest,_,rx,rfl,rfl,rfl,ht',rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hret,
      sz,rs,ret₂,regs₂,rfl,rfl,rfl,?_,saved_preserved rs,
      restore_touched yr rs lr lr₁ a b hsc hscr,.rfl,rfl,rfl,rfl,rfl,?_⟩
    · rw [yield_saved_pc,lookup_total_insert_eq]
    · rwa [yield_saved_pc,lookup_total_insert_eq]

private theorem yield_to_left (d : Layout) (l r : RT) (n : Ordinal.{1})
    (x : l.m_state) (y : r.m_state) (yt : YT) (yr : Regs)
    (cret : Int) (cregs lr lr₁ lr₂ : Regs) (regs₁ : Regs) (ret₂ : Int) (regs₂ : Regs)
    (ssz : Nat) (rx₁ rx : Res) (vs : List RecVal) (h : HeapState)
    (ht : yt ≈ yield_spec) (hret : cret ∉ d.ins) (hsc : map_scramble touched_registers lr lr₂)
    (hc : map_preserved saved_registers regs₁ yr) (hy : yr !!! PC ∈ d.ins₁)
    (hlen : vs.length = 1) (loop : resume_coro d l r n) :
    at_link yt yr (MLFRun (some SPRight))
      (at_prog x SMFilter PPOutside [R2AI true (yr !!! PC) regs₁,R2AI false cret cregs] lr₁ rx₁)
      (at_prog y (SMFilterRecv (Outgoing,ERCall Y vs h ())) PPInside [R2AI false ret₂ regs₂]
        lr₂ (active d yr ssz rx₁ rx))
    ⪯{linked d l r,wrapped d l r,n,true}
    at_wrap x y (MLFRecv SPLeft (ERReturn (vs[0]?.getD default) h ()))
      (CPFLeft,none) [R2AI false cret cregs] lr rx := by
  tstep_i
  intro _ rs m sz avs ha hpc hl hscr rest hs
  have hsat : yield_sat d yr rs m ssz sz h vs avs rest rx₁ rx := hs
  obtain ⟨hp,hm⟩ := yield_pre hsat
  have hy1 : yield_addr ∉ d.ins₁ := fun h => d.hy _ ⟨yield_address,LawfulSet.mem_union.mpr (.inl h)⟩
  have hy2 : yield_addr ∉ d.ins₂ := fun h => d.hy _ ⟨yield_address,LawfulSet.mem_union.mpr (.inr h)⟩
  rintro p s ev ok ⟨he,rfl,_,rfl,hp',_⟩ _
  subst ev
  rw [hp,ite_eq_right hy1,ite_eq_right hy2] at hp'
  subst p
  rintro p s ev ok ⟨he,rfl,_,rfl,hp',_⟩ _
  subst ev
  rw [hp,ite_eq_left yield_address] at hp'
  subst p
  simp only [link_to_case,ite_true]
  apply yield_steps d l r _ _ _ _ _ _ _ ht hp
    (fun hy => d.hy _ ⟨hy,LawfulSet.mem_union.mpr (.inr hl)⟩) hm
    (LawfulSet.mem_union.mpr (.inl hy))
  intro t ht' a b
  tstep_i
  rintro e p s e' ok ⟨he,rfl,hs'⟩ he'
  cases he
  cases he'
  obtain ⟨_,rfl,hp',_⟩ := hs'
  rw [show restore_regs yr rs a b !!! PC = yr !!! PC from restore_entry _ _ _ _,
    ite_eq_left hy] at hp'
  cases hp'
  simp only [link_to_case,ite_true]
  tstep_i
  rintro e eq
  cases eq
  tstep_i
  obtain _|⟨v,_|⟨w,ws⟩⟩ := vs <;> try cases hlen
  refine ⟨false,h,ssz,[v],[rs !!! R0],v,rs !!! R0,⟨rfl,rfl⟩,regs₁,[R2AI false cret cregs],
    ?_,⟨restore_value yr rs a b,restore_saved yr rs _ a b hc⟩,
    active d (yield_saved_pc rs) sz rest rx,yield_return a b ha hsat,?_⟩
  · rw [restore_entry]
  apply enter_left d l r _ x y _ _ _ _ _ _ _ _ _ _ _ loop
  intro w
  refine ⟨cret,cregs,_,rest,rx,rfl,rfl,rfl,ht',rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hret,
    sz,rfl,rfl,rfl,rfl,restore_touched yr rs lr lr₂ a b hsc hscr,.rfl,rfl,rfl,
    ⟨rs,ret₂,regs₂,?_,saved_preserved rs⟩,rfl,?_,trivial⟩
  · rw [yield_saved_pc,lookup_total_insert_eq]
  · rwa [yield_saved_pc,lookup_total_insert_eq]

private theorem outside_pc {d : Layout} {yr rs : Regs} {m : Mem} {ssz sz : Nat} {h : HeapState}
    {vs : List RecVal} {avs : List Int} {rest other combined : Res} {f : Ident}
    (hny : f ≠ Y) (hpc : (rs !!! PC ∉ d.ins₁ ∧ f ∉ d.fns₂) ∨ (rs !!! PC ∉ d.ins₂ ∧ f ∉ d.fns₁))
    (hs : satisfiable iprop(rest ∗ call_res f rs m sz h vs avs ∗ active d yr ssz other combined)) :
    rs !!! PC ∉ d.ins := by
  unfold call_res active at hs
  iSatStart hs
  iintro ⟨-,⟨-,#hf,-⟩,ht,h₁,h₂,-⟩
  ihave %hy := f2i_fns_ins_wf_not_in_fns YMap {Y} _ f _ yield_wf
    (fun h => hny (LawfulSet.mem_singleton.mp h)) $$ ht hf
  rcases hpc with ⟨hi,hn⟩ | ⟨hi,hn⟩
  · ihave %hi' := f2i_fns_ins_wf_not_in_fns _ _ _ f _ d.hw₂ hn $$ h₂ hf
    iSatStop
    simp only [Layout.ins,LawfulSet.mem_union]
    exact fun h => h.elim (fun h => h.elim hy hi) hi'
  · ihave %hi' := f2i_fns_ins_wf_not_in_fns _ _ _ f _ d.hw₁ hn $$ h₁ hf
    iSatStop
    simp only [Layout.ins,LawfulSet.mem_union]
    exact fun h => h.elim (fun h => h.elim hy hi') hi

private theorem leave_sat {d : Layout} {yr : Regs} {ssz : Nat} {rest msg other rx : Res}
    (hs : satisfiable iprop(rest ∗ msg ∗ active d yr ssz other rx)) :
    satisfiable iprop(active d yr ssz other rest ∗ msg ∗ rx) := by
  unfold active at *
  iSatMono hs
  iintro ⟨hr,hm,hy,h₁,h₂,hs,hc,ho,hx⟩
  iframe

private theorem reenter_sat {d : Layout} {yr : Regs} {ssz : Nat} {rest msg other rx : Res}
    (hs : satisfiable iprop(active d yr ssz other rest ∗ msg ∗ rx)) :
    satisfiable iprop(rest ∗ msg ∗ active d yr ssz other rx) := by
  unfold active at *
  iSatMono hs
  iintro ⟨⟨hy,h₁,h₂,hs,hc,ho,hr⟩,hm,hx⟩
  iframe

private theorem split_outside (d : Layout) (a : Int) (ha : a ∉ d.ins) :
    a ∉ yield_asm_dom ∧ a ∉ d.ins₁ ∧ a ∉ d.ins₂ ∧ a ∉ d.ins₁ ∪ d.ins₂ := by
  simp only [Layout.ins,LawfulSet.mem_union] at *
  exact ⟨fun h => ha (.inl (.inl h)),fun h => ha (.inl (.inr h)),fun h => ha (.inr h),
    fun h => h.elim (fun h => ha (.inl (.inr h))) (fun h => ha (.inr h))⟩

private abbrev waiting_right (d : Layout) (yr : Regs) (finit : Option Ident) (cs₂ : Stack) : Prop :=
  (match finit with
   | some _ => cs₂ = []
   | none => ∃ regs₁ ret₂ regs₂,
       cs₂ = [R2AI true (yr !!! PC) regs₁,R2AI false ret₂ regs₂] ∧
       map_preserved saved_registers regs₁ yr) ∧
  (match finit with
   | some f => d.ft₂ !! f = some (yr !!! PC) ∧ f ∈ d.fns₂
   | none => True)

private theorem reenter_left (d : Layout) (l r : RT) (n : Ordinal.{1})
    (x : l.m_state) (y : r.m_state) (yt : YT) (yr : Regs) (finit : Option Ident)
    (cret : Int) (cregs : Regs) (addr : Int) (old : Regs) (lr lr₁ lr₂ : Regs)
    (cs₂ : Stack) (ssz : Nat) (rest rx₂ : Res)
    (ht : yt ≈ yield_spec) (hret : cret ∉ d.ins) (ha : addr ∈ d.ins₁)
    (hc : waiting_right d yr finit cs₂) (hy : yr !!! PC ∈ d.ins₂)
    (loop : resume_coro d l r n) :
    (((MLFRun none,none),(yt,yr)),(((MLFRun none,none),
      at_prog x SMFilter PPOutside [R2AI true addr old,R2AI false cret cregs] lr₁ rest),
      at_prog y SMFilter PPOutside cs₂ lr₂ rx₂))
      ⪯{linked d l r,wrapped d l r,n,true}
      at_prog (((MLFRun none,(CPFLeft,finit)),x),y) SMFilter PPOutside [R2AI true addr old,R2AI false cret cregs] lr
        (active d yr ssz rx₂ rest) := by
  tstep_i
  rintro e p s e' ok ⟨he',rfl,hs⟩
  subst e'
  cases e with
  | EASyscallCall args m => exact False.elim (hs.2.2.2 rfl)
  | EASyscallRet v m => cases hs.1
  | EAJump rs m =>
    obtain ⟨_,rfl,he,_⟩ := hs
    tstep_s
    refine ⟨_,rfl,?_⟩
    tstep_s
    intro b h sz vs avs
    cases b
    case true =>
      intro f _ _ _ rx _
      tstep_s
      refine ⟨ERCall f vs h (),SPLeft,(CPFLeft,finit),_,false,⟨rfl,rfl,rfl,rfl⟩,rfl,?_⟩
      simp only [link_to_case,Bool.false_eq_true,ite_false]
      tstep_s
    rintro v av ⟨rfl,rfl⟩ old' tail heq hregs rx hs
    cases heq
    tstep_s
    refine ⟨ERReturn v h (),SPLeft,(CPFLeft,finit),_,true,⟨rfl,rfl,rfl,rfl⟩,rfl,?_⟩
    simp only [link_to_case,ite_true]
    have hpc : rs !!! PC ∈ d.ins₁ := ha
    have hu : rs !!! PC ∈ d.ins₁ ∪ d.ins₂ := LawfulSet.mem_union.mpr (.inl hpc)
    rw [ite_eq_right (fun h => d.hy _ ⟨h,hu⟩),ite_eq_left hu] at he
    cases he
    tstep_i
    rintro e p s e' ok ⟨he',rfl,hs'⟩ hx
    cases he'
    cases hx
    obtain ⟨_,rfl,hp,_⟩ := hs'
    rw [ite_eq_left hpc] at hp
    cases hp
    simp only [link_to_case,ite_true]
    tstep_i
    rintro e ha'
    cases ha'
    tstep_i
    refine ⟨false,h,sz,[v],[av],v,av,⟨rfl,rfl⟩,_,_,rfl,hregs,
      active d yr ssz rx₂ rx,reenter_sat hs,?_⟩
    apply enter_left d l r _ x y _ _ _ _ _ _ _ _ _ _ _ loop
    intro z
    exact ⟨_,_,_,_,_,rfl,rfl,rfl,ht,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hret,
      ssz,rfl,rfl,rfl,rfl,map_scramble_eq _ _,.rfl,rfl,rfl,hc.1,rfl,hy,hc.2⟩

private theorem reenter_right (d : Layout) (l r : RT) (n : Ordinal.{1})
    (x : l.m_state) (y : r.m_state) (yt : YT) (yr : Regs) (finit : Option Ident)
    (cret : Int) (cregs : Regs) (addr : Int) (old : Regs) (lr lr₁ lr₂ : Regs)
    (regs₁ : Regs) (ret₂ : Int) (regs₂ : Regs) (ssz : Nat) (rest rx₁ : Res)
    (ht : yt ≈ yield_spec) (hret : cret ∉ d.ins) (ha : addr ∈ d.ins₂)
    (hc : map_preserved saved_registers regs₁ yr) (hy : yr !!! PC ∈ d.ins₁)
    (loop : resume_coro d l r n) :
    (((MLFRun none,none),(yt,yr)),(((MLFRun none,none),
      at_prog x SMFilter PPOutside [R2AI true (yr !!! PC) regs₁,R2AI false cret cregs] lr₁ rx₁),
      at_prog y SMFilter PPOutside [R2AI true addr old,R2AI false ret₂ regs₂] lr₂ rest))
      ⪯{linked d l r,wrapped d l r,n,true}
      at_prog (((MLFRun none,(CPFRight,finit)),x),y) SMFilter PPOutside [R2AI true addr old,R2AI false cret cregs] lr
        (active d yr ssz rx₁ rest) := by
  tstep_i
  rintro e p s e' ok ⟨he',rfl,hs⟩
  subst e'
  cases e with
  | EASyscallCall args m => exact False.elim (hs.2.2.2 rfl)
  | EASyscallRet v m => cases hs.1
  | EAJump rs m =>
    obtain ⟨_,rfl,he,_⟩ := hs
    tstep_s
    refine ⟨_,rfl,?_⟩
    tstep_s
    intro b h sz vs avs
    cases b
    case true =>
      intro f _ _ _ rx _
      tstep_s
      refine ⟨ERCall f vs h (),SPRight,(CPFRight,finit),_,false,⟨rfl,rfl,rfl,rfl⟩,rfl,?_⟩
      simp only [link_to_case,Bool.false_eq_true,ite_false]
      tstep_s
    rintro v av ⟨rfl,rfl⟩ old' tail heq hregs rx hs
    cases heq
    tstep_s
    refine ⟨ERReturn v h (),SPRight,(CPFRight,finit),_,true,⟨rfl,rfl,rfl,rfl⟩,rfl,?_⟩
    simp only [link_to_case,ite_true]
    have hpc : rs !!! PC ∈ d.ins₂ := ha
    have hu : rs !!! PC ∈ d.ins₁ ∪ d.ins₂ := LawfulSet.mem_union.mpr (.inr hpc)
    rw [ite_eq_right (fun h => d.hy _ ⟨h,hu⟩),ite_eq_left hu] at he
    cases he
    tstep_i
    rintro e p s e' ok ⟨he',rfl,hs'⟩ hx
    cases he'
    cases hx
    obtain ⟨_,rfl,hp,_⟩ := hs'
    rw [ite_eq_right (fun h => d.hi _ ⟨h,hpc⟩),ite_eq_left hpc] at hp
    cases hp
    simp only [link_to_case,ite_true]
    tstep_i
    rintro e ha'
    cases ha'
    tstep_i
    refine ⟨false,h,sz,[v],[av],v,av,⟨rfl,rfl⟩,_,_,rfl,hregs,
      active d yr ssz rx₁ rx,reenter_sat hs,?_⟩
    apply enter_right d l r _ x y _ _ _ _ _ _ _ _ _ _ _ loop
    intro z
    exact ⟨_,_,_,_,_,rfl,rfl,rfl,ht,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hret,
      ssz,regs₁,ret₂,regs₂,rfl,rfl,rfl,rfl,hc,map_scramble_eq _ _,.rfl,rfl,rfl,rfl,rfl,hy⟩

private theorem enter_again (d : Layout) (l r : RT) (n : Ordinal.{1})
    (x : l.m_state) (y : r.m_state) (yt : YT) (yr : Regs) (finit : Option Ident)
    (lr lr₁ lr₂ : Regs)
    (cs₂ : Stack) (ssz : Nat) (rest rx₂ : Res)
    (ht : yt ≈ yield_spec)
    (hc : waiting_right d yr finit cs₂) (hy : yr !!! PC ∈ d.ins₂)
    (loop : resume_coro d l r n) :
    (((MLFRun none,none),(yt,yr)),(((MLFRun none,none),
      at_prog x SMFilter PPOutside [] lr₁ rest),
      at_prog y SMFilter PPOutside cs₂ lr₂ rx₂))
      ⪯{linked d l r,wrapped d l r,n,true}
      at_prog (((MLFRun none,(CPFInit,finit)),x),y) SMFilter PPOutside [] lr
        (active d yr ssz rx₂ rest) := by
  tstep_i
  rintro e p s e' ok ⟨he',rfl,hs⟩
  subst e'
  cases e with
  | EASyscallCall args m => exact False.elim (hs.2.2.2 rfl)
  | EASyscallRet v m => cases hs.1
  | EAJump rs m =>
    obtain ⟨_,rfl,he,_⟩ := hs
    tstep_s
    refine ⟨_,rfl,?_⟩
    tstep_s
    intro b h sz vs avs
    cases b
    case false =>
      rintro v a _ old tail heq
      cases heq
    intro f hargs hi hl rx hs
    tstep_s
    refine ⟨ERCall f vs h (),SPLeft,(CPFLeft,finit),_,decide (f ∈ d.fns₁),
      ⟨f,vs,h,(),rfl,rfl,rfl,rfl,rfl⟩,rfl,?_⟩
    tstep_s
    intro hfn
    simp only [link_to_case,ite_true]
    have hpc : rs !!! PC ∈ d.ins₁ := by
      iSatStart hs
      iintro ⟨⟨-,ht₁,-⟩,⟨-,ht',-⟩,-⟩
      ihave %hm := f2i_fns_ins_wf_in_fns d.ft₁ _ _ f _ d.hw₁ hfn $$ ht₁ ht'
      iSatStop
      exact hm
    have hu : rs !!! PC ∈ d.ins₁ ∪ d.ins₂ := LawfulSet.mem_union.mpr (.inl hpc)
    rw [ite_eq_right (fun h => d.hy _ ⟨h,hu⟩),ite_eq_left hu] at he
    cases he
    tstep_i
    rintro e p s e' ok ⟨he',rfl,hs'⟩ hx
    cases he'
    cases hx
    obtain ⟨_,rfl,hp,_⟩ := hs'
    rw [ite_eq_left hpc] at hp
    cases hp
    simp only [link_to_case,ite_true]
    tstep_i
    rintro e ha'
    cases ha'
    tstep_i
    refine ⟨true,h,sz,vs,avs,f,hargs,hpc,(split_outside _ _ hl).2.1,
      active d yr ssz rx₂ rx,reenter_sat hs,?_⟩
    apply enter_left d l r _ x y _ _ _ _ _ _ _ _ _ _ _ loop
    intro z
    exact ⟨_,_,_,_,_,rfl,rfl,rfl,ht,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hl,
      ssz,rfl,rfl,rfl,rfl,map_scramble_eq _ _,.rfl,rfl,rfl,hc.1,rfl,hy,hc.2⟩

private theorem leave_left (d : Layout) (l r : RT) (n : Ordinal.{1})
    (x : l.m_state) (y : r.m_state) (yt : YT) (yr : Regs) (finit : Option Ident)
    (cret : Int) (cregs lr lr₁ lr₂ : Regs)
    (cs₂ : Stack) (ssz : Nat) (rx₂ rx : Res)
    (f : Ident) (vs : List RecVal) (h : HeapState) (ht : yt ≈ yield_spec)
    (hret : cret ∉ d.ins) (hsc : map_scramble touched_registers lr lr₁)
    (hc : waiting_right d yr finit cs₂) (hy : yr !!! PC ∈ d.ins₂)
    (hny : f ≠ Y) (hn : f ∉ d.fns₂) (loop : resume_coro d l r n) :
    at_link yt yr (MLFRun (some SPLeft))
      (at_prog x (SMFilterRecv (Outgoing,ERCall f vs h ())) PPInside [R2AI false cret cregs]
        lr₁ (active d yr ssz rx₂ rx))
      (at_prog y SMFilter PPOutside cs₂ lr₂ rx₂)
    ⪯{linked d l r,wrapped d l r,n,true}
    at_prog (((MLFRun none,(CPFLeft,finit)),x),y) (SMFilterRecv (Outgoing,ERCall f vs h ()))
      PPInside [R2AI false cret cregs] lr rx := by
  tstep_i
  intro _ rs m sz avs ha hi hl hscr rest hs
  have hall : rs !!! PC ∉ d.ins :=
    outside_pc (yr := yr) (ssz := ssz) hny (.inl ⟨hi,hn⟩) hs
  obtain ⟨hy',h₁,h₂,hu⟩ := split_outside _ _ hall
  rintro p s ev ok ⟨he,rfl,_,rfl,hp',_⟩ _
  subst ev
  rw [ite_eq_right h₁,ite_eq_right h₂] at hp'
  subst p
  rintro p s ev ok ⟨he,rfl,_,rfl,hp',_⟩ _
  subst ev
  rw [ite_eq_right hy',ite_eq_right hu] at hp'
  subst p
  tstep_s
  refine ⟨rs,m,sz,avs,ha,hall,LawfulSet.mem_union.mpr (.inl (LawfulSet.mem_union.mpr (.inr hl))),
    Trans.trans hsc hscr,active d yr ssz rx₂ rest,leave_sat hs,rfl,rfl,?_⟩
  clear hs
  exact reenter_left d l r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hret hl hc hy loop

private theorem leave_right (d : Layout) (l r : RT) (n : Ordinal.{1})
    (x : l.m_state) (y : r.m_state) (yt : YT) (yr : Regs) (finit : Option Ident)
    (cret : Int) (cregs lr lr₁ lr₂ : Regs)
    (regs₁ : Regs) (ret₂ : Int) (regs₂ : Regs) (ssz : Nat) (rx₁ rx : Res)
    (f : Ident) (vs : List RecVal) (h : HeapState) (ht : yt ≈ yield_spec)
    (hret : cret ∉ d.ins) (hsc : map_scramble touched_registers lr lr₂)
    (hc : map_preserved saved_registers regs₁ yr) (hy : yr !!! PC ∈ d.ins₁)
    (hny : f ≠ Y) (hn : f ∉ d.fns₁) (loop : resume_coro d l r n) :
    at_link yt yr (MLFRun (some SPRight))
      (at_prog x SMFilter PPOutside [R2AI true (yr !!! PC) regs₁,R2AI false cret cregs] lr₁ rx₁)
      (at_prog y (SMFilterRecv (Outgoing,ERCall f vs h ())) PPInside [R2AI false ret₂ regs₂]
        lr₂ (active d yr ssz rx₁ rx))
    ⪯{linked d l r,wrapped d l r,n,true}
    at_prog (((MLFRun none,(CPFRight,finit)),x),y) (SMFilterRecv (Outgoing,ERCall f vs h ()))
      PPInside [R2AI false cret cregs] lr rx := by
  tstep_i
  intro _ rs m sz avs ha hi hl hscr rest hs
  have hall : rs !!! PC ∉ d.ins :=
    outside_pc (yr := yr) (ssz := ssz) hny (.inr ⟨hi,hn⟩) hs
  obtain ⟨hy',h₁,h₂,hu⟩ := split_outside _ _ hall
  rintro p s ev ok ⟨he,rfl,_,rfl,hp',_⟩ _
  subst ev
  rw [ite_eq_right h₁,ite_eq_right h₂] at hp'
  subst p
  rintro p s ev ok ⟨he,rfl,_,rfl,hp',_⟩ _
  subst ev
  rw [ite_eq_right hy',ite_eq_right hu] at hp'
  subst p
  tstep_s
  refine ⟨rs,m,sz,avs,ha,hall,LawfulSet.mem_union.mpr (.inr hl),
    Trans.trans hsc hscr,active d yr ssz rx₁ rest,leave_sat hs,rfl,rfl,?_⟩
  clear hs
  exact reenter_right d l r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hret hl hc hy loop

private theorem return_left (d : Layout) (l r : RT) (n : Ordinal.{1})
    (x : l.m_state) (y : r.m_state) (yt : YT) (yr : Regs) (finit : Option Ident)
    (cret : Int) (cregs lr lr₁ lr₂ : Regs)
    (cs₂ : Stack) (ssz : Nat) (rx₂ rx : Res)
    (v : RecVal) (h : HeapState) (ht : yt ≈ yield_spec)
    (hret : cret ∉ d.ins) (hsc : map_scramble touched_registers lr lr₁)
    (hc : waiting_right d yr finit cs₂) (hy : yr !!! PC ∈ d.ins₂)
    (loop : resume_coro d l r n) :
    at_link yt yr (MLFRun (some SPLeft))
      (at_prog x (SMFilterRecv (Outgoing,ERReturn v h ())) PPInside [R2AI false cret cregs]
        lr₁ (active d yr ssz rx₂ rx))
      (at_prog y SMFilter PPOutside cs₂ lr₂ rx₂)
    ⪯{linked d l r,wrapped d l r,n,true}
    at_prog (((MLFRun none,(CPFInit,finit)),x),y) (SMFilterRecv (Outgoing,ERReturn v h ()))
      PPInside [R2AI false cret cregs] lr rx := by
  tstep_i
  intro _ rs m sz avs old tail heq hregs hscr rest hs
  cases heq
  obtain ⟨hy',h₁,h₂,hu⟩ := split_outside _ _ hret
  rintro p s ev ok ⟨he,rfl,_,rfl,hp',_⟩ _
  subst ev
  rw [ite_eq_right h₁,ite_eq_right h₂] at hp'
  subst p
  rintro p s ev ok ⟨he,rfl,_,rfl,hp',_⟩ _
  subst ev
  rw [ite_eq_right hy',ite_eq_right hu] at hp'
  subst p
  tstep_s
  refine ⟨rs,m,sz,avs,_,[],rfl,hregs,Trans.trans hsc hscr,
    active d yr ssz rx₂ rest,leave_sat hs,rfl,rfl,?_⟩
  clear hs
  exact enter_again d l r _ _ _ _ _ _ _ _ _ _ _ _ _ ht hc hy loop

private theorem run_left (d : Layout) (l r : RT) [VisNoAng l] (n : Ordinal.{1})
    (x : l.m_state) (y : r.m_state) (yt : YT) (yr : Regs) (finit : Option Ident)
    (cret : Int) (cregs lr lr₁ lr₂ : Regs)
    (cs₂ : Stack) (ssz : Nat) (rx₂ rx : Res)
    (ht : yt ≈ yield_spec) (hret : cret ∉ d.ins) (hsc : map_scramble touched_registers lr lr₁)
    (hc : waiting_right d yr finit cs₂) (hy : yr !!! PC ∈ d.ins₂)
    (loop : resume_coro d l r n) :
    at_link yt yr (MLFRun (some SPLeft))
      (at_prog x SMProg PPInside [R2AI false cret cregs] lr₁ (active d yr ssz rx₂ rx))
      (at_prog y SMFilter PPOutside cs₂ lr₂ rx₂)
    ⪯{linked d l r,wrapped d l r,n,false}
    at_wrap x y (MLFRun (some SPLeft)) (CPFLeft,finit) [R2AI false cret cregs] lr rx := by
  refine tsim_mirror l x
    (fun m => linked d m r)
    (fun m => wrapped d m r)
    (fun z => at_link yt yr (MLFRun (some SPLeft))
      (at_prog z SMProg PPInside [R2AI false cret cregs] lr₁ (active d yr ssz rx₂ rx))
      (at_prog y SMFilter PPOutside cs₂ lr₂ rx₂))
    (fun z => at_wrap z y (MLFRun (some SPLeft)) (CPFLeft,finit) [R2AI false cret cregs] lr rx) _ _ ?_
  intro z j hj step
  tstep_both
  apply step
  rintro (_|ev) Q hs hloop
  · tstep_trace
    exact ⟨none,tsim_mirror_s _ _ (fun _ => _) (fun _ => _) _ _ _ _ hs hloop⟩
  rcases ev with ⟨io,e⟩
  obtain ⟨w,hw⟩ := vis_no_all (m := l) _ _ _ hs
  refine TTraceEnd ⟨w,(hw w).mpr rfl,?_⟩ .nil
  cases io
  case Incoming =>
    tstep_i
    intro h
    cases h
  tstep_s
  refine ⟨¡e,?_⟩
  cases e with
  | ERCall f vs h u =>
    cases u
    by_cases he : f = Y
    · subst f
      refine ⟨some SPRight,(CPFRight,none),
        (match finit with
          | some g => ERCall g vs h ()
          | none => ERReturn (vs[0]?.getD default) h ()),decide (vs.length = 1),
        ⟨rfl,by simp only [ite_true, _root_.and_true]; cases finit <;> rfl⟩,
        steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro w' hw'
      cases (hw _).mp hw'
      tstep_s
      intro hlen
      simp only [link_to_case,ite_true]
      cases finit with
      | none =>
        exact yield_to_right d l r j w y yt yr none cret cregs lr lr₁ lr₂ cs₂
          ssz rx₂ rx vs h ht hret hsc hc.1 hy hc.2 hlen (resume_mono loop hj)
      | some f =>
        exact yield_to_right d l r j w y yt yr (some f) cret cregs lr lr₁ lr₂ cs₂
          ssz rx₂ rx vs h ht hret hsc hc.1 hy hc.2 hlen (resume_mono loop hj)
    · refine ⟨(if f ∈ d.fns₂ then some SPRight else none),(CPFLeft,finit),ERCall f vs h (),
        decide (f ∉ d.fns₂),⟨rfl,by simp only [ite_eq_right he, _root_.and_true]⟩,
        steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro w' hw'
      cases (hw _).mp hw'
      by_cases hn : f ∈ d.fns₂
      · simp only [ite_eq_left hn,decide_eq_false (show ¬(f ∉ d.fns₂) from fun h => h hn),link_to_case,
          Bool.false_eq_true,ite_false]
        tstep_s
      · simp only [ite_eq_right hn,decide_eq_true hn,link_to_case,ite_true]
        exact leave_left d l r j w y yt yr finit cret cregs lr lr₁ lr₂ cs₂
          ssz rx₂ rx f vs h ht hret hsc hc hy he hn (resume_mono loop hj)
  | ERReturn v h u =>
    cases u
    refine ⟨none,(CPFInit,finit),ERReturn v h (),true,⟨rfl,rfl,rfl,rfl,rfl⟩,
      steps_spec_step_end _ _ _ _ _ hs ?_⟩
    intro w' hw'
    cases (hw _).mp hw'
    exact return_left d l r j w y yt yr finit cret cregs lr lr₁ lr₂ cs₂
      ssz rx₂ rx v h ht hret hsc hc hy (resume_mono loop hj)

private theorem run_right (d : Layout) (l r : RT) [VisNoAng r] (n : Ordinal.{1})
    (x : l.m_state) (y : r.m_state) (yt : YT) (yr : Regs) (finit : Option Ident)
    (cret : Int) (cregs lr lr₁ lr₂ : Regs)
    (regs₁ : Regs) (ret₂ : Int) (regs₂ : Regs) (ssz : Nat) (rx₁ rx : Res)
    (ht : yt ≈ yield_spec) (hret : cret ∉ d.ins) (hsc : map_scramble touched_registers lr lr₂)
    (hc : map_preserved saved_registers regs₁ yr) (hy : yr !!! PC ∈ d.ins₁)
    (loop : resume_coro d l r n) :
    at_link yt yr (MLFRun (some SPRight))
      (at_prog x SMFilter PPOutside [R2AI true (yr !!! PC) regs₁,R2AI false cret cregs] lr₁ rx₁)
      (at_prog y SMProg PPInside [R2AI false ret₂ regs₂] lr₂ (active d yr ssz rx₁ rx))
    ⪯{linked d l r,wrapped d l r,n,false}
    at_wrap x y (MLFRun (some SPRight)) (CPFRight,finit) [R2AI false cret cregs] lr rx := by
  refine tsim_mirror r y
    (linked d l)
    (wrapped d l)
    (fun z => at_link yt yr (MLFRun (some SPRight))
      (at_prog x SMFilter PPOutside [R2AI true (yr !!! PC) regs₁,R2AI false cret cregs] lr₁ rx₁)
      (at_prog z SMProg PPInside [R2AI false ret₂ regs₂] lr₂ (active d yr ssz rx₁ rx)))
    (fun z => at_wrap x z (MLFRun (some SPRight)) (CPFRight,finit) [R2AI false cret cregs] lr rx) _ _ ?_
  intro z j hj step
  tstep_both
  apply step
  rintro (_|ev) Q hs hloop
  · tstep_trace
    exact ⟨none,tsim_mirror_s _ _ (fun _ => _) (fun _ => _) _ _ _ _ hs hloop⟩
  rcases ev with ⟨io,e⟩
  obtain ⟨w,hw⟩ := vis_no_all (m := r) _ _ _ hs
  refine TTraceEnd ⟨w,(hw w).mpr rfl,?_⟩ .nil
  cases io
  case Incoming =>
    tstep_i
    intro h
    cases h
  tstep_s
  refine ⟨¡e,?_⟩
  cases e with
  | ERCall f vs h u =>
    cases u
    by_cases he : f = Y
    · subst f
      refine ⟨some SPLeft,(CPFLeft,none),
        ERReturn (vs[0]?.getD default) h (),decide (vs.length = 1),
        ⟨rfl,by simp only [ite_true, _root_.and_true]⟩,
        steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro w' hw'
      cases (hw _).mp hw'
      tstep_s
      intro hlen
      simp only [link_to_case,ite_true]
      exact yield_to_left d l r j x w yt yr cret cregs lr lr₁ lr₂ regs₁ ret₂ regs₂
        ssz rx₁ rx vs h ht hret hsc hc hy hlen (resume_mono loop hj)
    · refine ⟨(if f ∈ d.fns₁ then some SPLeft else none),(CPFRight,finit),ERCall f vs h (),
        decide (f ∉ d.fns₁),⟨rfl,by simp only [ite_eq_right he, _root_.and_true]⟩,
        steps_spec_step_end _ _ _ _ _ hs ?_⟩
      intro w' hw'
      cases (hw _).mp hw'
      by_cases hn : f ∈ d.fns₁
      · simp only [ite_eq_left hn,decide_eq_false (show ¬(f ∉ d.fns₁) from fun h => h hn),link_to_case,
          Bool.false_eq_true,ite_false]
        tstep_s
      · simp only [ite_eq_right hn,decide_eq_true hn,link_to_case,ite_true]
        exact leave_right d l r j x w yt yr finit cret cregs lr lr₁ lr₂ regs₁ ret₂ regs₂
          ssz rx₁ rx f vs h ht hret hsc hc hy he hn (resume_mono loop hj)
  | ERReturn v h u =>
    cases u
    refine ⟨some SPRight,(CPFRight,finit),ERReturn v h (),false,⟨rfl,rfl,rfl,rfl,rfl⟩,
      steps_spec_step_end _ _ _ _ _ hs ?_⟩
    intro w' hw'
    cases (hw _).mp hw'
    simp only [link_to_case,Bool.false_eq_true,ite_false]
    tstep_s

private theorem run_coro (d : Layout) (l r : RT) [VisNoAng l] [VisNoAng r] (n : Ordinal.{1}) :
    resume_coro d l r n := by
  intro k a b _ h
  refine tsim_remember (coro_inv d l r) _ _ _ _ h (fun _ _ _ _ _ h => h) ?_
  rintro j _ loop
    ⟨⟨⟨py,sy⟩,yt,yr⟩,⟨⟨pc,sc⟩,⟨sm₁,x⟩,⟨pp₁,⟨cs₁,lr₁⟩⟩,z₁⟩,⟨sm₂,y⟩,⟨pp₂,⟨cs₂,lr₂⟩⟩,z₂⟩
    ⟨⟨sm,⟨⟨lc,cp,finit⟩,x'⟩,y'⟩,⟨pp,⟨cs,lr⟩⟩,z⟩
    ⟨cret,cregs,rx₁,rx₂,rx,rfl,rfl,rfl,ht,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hret,hs⟩
  cases cp with
  | CPFInit => cases hs
  | CPFLeft =>
    obtain ⟨sz,rfl,rfl,rfl,rfl,hsc,he,rfl,rfl,hc,rfl,hy,hf⟩ := hs
    rw [he.to_eq]
    exact run_left d l r j _ _ yt yr finit cret cregs lr lr₁ lr₂ cs₂ sz rx₂ rx
      ht hret hsc ⟨hc,hf⟩ hy loop
  | CPFRight =>
    obtain ⟨sz,regs₁,ret₂,regs₂,rfl,rfl,rfl,rfl,hc,hsc,he,rfl,rfl,rfl,rfl,hy⟩ := hs
    rw [he.to_eq]
    exact run_right d l r j _ _ yt yr finit cret cregs lr lr₁ lr₂ regs₁ ret₂ regs₂ sz rx₁ rx
      ht hret hsc hc hy loop

@[rocq_alias dimsum.examples.coroutine.coro_spec]
theorem coro_spec (finit : Ident) (regs_init : Regs) (ssz_init : Nat)
    (fns₁ fns₂ : GSet Ident) (m₁ m₂ : Module.{1,0} rec_event) (ins₁ ins₂ : GSet Int)
    (f2i₁ f2i₂ : GMap Ident Int) [VisNoAng m₁.m_trans] [VisNoAng m₂.m_trans] :
    let _fns := ({Y} : GSet Ident) ∪ fns₁ ∪ fns₂
    let ins := yield_asm_dom ∪ ins₁ ∪ ins₂
    let f2i := f2i₁ ∪ₘ f2i₂
    let mo := r2a_mem_stack_mem (regs_init !!! SP) ssz_init ∪ₘ coro_regs_mem regs_init
    f2i₂ !! finit = some (regs_init !!! PC) →
    finit ∈ fns₂ →
    Y ∉ fns₁ ∪ fns₂ →
    ins₁ ## ins₂ →
    fns₁ ## fns₂ →
    yield_asm_dom ## ins₁ ∪ ins₂ →
    f2i₁ !! Y = some yield_addr →
    f2i₂ !! Y = some yield_addr →
    f2i_fns_ins_wf f2i₁ fns₁ ins₁ →
    f2i_fns_ins_wf f2i₂ fns₂ ins₂ →
    map_agree f2i₁ f2i₂ →
    map_Forall (fun f i => i ∉ ins₂ ∨ f2i₂ !! f = some i) f2i₁ →
    map_Forall (fun f i => i ∉ ins₁ ∨ f2i₁ !! f = some i) f2i₂ →
    map_Forall (fun f i => f = Y ∨ i ∉ yield_asm_dom) f2i →
    r2a_mem_stack_mem (regs_init !!! SP) ssz_init ##ₘ coro_regs_mem regs_init →
    trefines
      (asm_link yield_asm_dom (ins₁ ∪ ins₂) (asm_mod.{1} yield_asm)
        (asm_link ins₁ ins₂ (rec_to_asm ins₁ f2i₁ ∅ ∅ m₁) (rec_to_asm ins₂ f2i₂ ∅ ∅ m₂)))
      (rec_to_asm ins f2i mo ∅ (coro_link fns₁ fns₂ finit m₁ m₂)) := by
  intro _ ins ft mo hinit hfinit hyf hi hf hy hy₁ hy₂ hw₁ hw₂ hag h₁ h₂ ht hm
  let d : Layout := ⟨fns₁,fns₂,ins₁,ins₂,f2i₁,f2i₂,hyf,hi,hf,hy,hy₁,hy₂,hw₁,hw₂,hag⟩
  have hp := f2i_fns_ins_wf_in_fns_pure _ _ _ _ _ hw₂ hinit hfinit
  refine trefines.trans (asm_link_trefines _ _ _ _ _ _
    (yield_asm_refines_spec regs_init (fun h => hy _ ⟨h,LawfulSet.mem_union.mpr (.inr hp)⟩))
    (trefines.refl _)) ?_
  apply tsim_implies_trefines
  intro n
  exact initial_call d m₁.m_trans m₂.m_trans m₁.m_init m₂.m_init finit regs_init ssz_init n
    hinit hfinit hp (table_split d h₁ h₂ ht) hm (run_coro d _ _ n)

end CoroSpec

end DimSum.Examples
