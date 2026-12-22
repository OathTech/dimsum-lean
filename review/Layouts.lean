module

import DimSum.Link
import DimSum.ITree.ProgramLogic.Language
import DimSum.Examples.RecToAsm2
import DimSum.Examples.RecHeapBij2

namespace Layouts
open DimSum DimSum.Examples DimSum.ITree.ProgramLogic Iris Iris.ORA Iris.Std
attribute [local instance] default_rec_label_params

example : heap_fresh_list [3,1,2] (LawfulSet.ofList [-3,4]) ∅ =
    [(ProvBlock 5,0), (ProvBlock 6,0), (ProvBlock 7,0)] := by with_unfolding_all rfl
example : heap_fresh (LawfulSet.ofList [-3,-1]) ∅ = (ProvBlock 0,0) := by with_unfolding_all rfl
example :
    let l : Loc := (ProvBlock 4,0)
    heap_fresh ∅ (heap_free (heap_alloc ∅ l 1) l) = (ProvBlock 5,0) := by with_unfolding_all rfl
example (p : Prov) : (p, (5 : Int)) +ₗ (-2) +ₗ 4 = (p, 7) := rfl

example (t : GMap Ident Int) : (r2a_f2i_inj t).2.1 = some (toAgree t) := rfl
example (L : Language) (n : Nat) (pool : List L.expr) (s : L.state) :
    (((n,pool),s) : cfg L).1.2 = pool := rfl

variable (R : LinkRel Nat Bool) (m : ModTrans.{1,0} (io_event Nat)) (x y : m.m_state)

example :
    link_state_trans R m m (((MLFRecv SPRight 4,true),x),y) =
      (((some SPRight,x),y),((MLFRecv SPRight 4,true),true)) := by
  fail_if_success have _ : link_state_trans R m m (((MLFRecv SPRight 4,true),x),y) =
      (((some SPRight,y),x),((MLFRecv SPRight 4,true),true)) := rfl
  rfl
example :
    link_state_trans R m m (((MLFUb (some SPLeft),true),x),y) =
      (((some SPLeft,x),y),((MLFUb (some SPLeft),true),false)) := rfl

example (p : ModTrans.{1,0} Nat) (f : ModTrans.{1,0} (SMEvent Nat Bool))
    (x : p.m_state) (y : f.m_state) :
    seq_map_state_trans p f ((SMFilterRecv 9,x),y) =
      (((some SPRight,x),y),(SMFilterRecv 9,true)) := rfl

example (p : Module.{1,0} rec_event) : (rec_to_asm ∅ ∅ ∅ ∅ p).m_init.1 = (SMFilter,p.m_init) := rfl
example (p : Module.{1,0} rec_event) :
    (rec_to_asm ∅ ∅ ∅ ∅ p).m_init.2.1 = (PPOutside,R2A [] ∅) := rfl
example (p : Module.{1,0} rec_event) : (rec_heap_bij ∅ p).m_init.2.1 = (PPOutside,()) := rfl

local stepindex Nat
example (r : heapUR) : bi_own own_heap_s r = UPred.ownM (unit,r,unit) := rfl
example (r : heapUR) : bi_own own_heap_i r = UPred.ownM (unit,unit,r) := by
  fail_if_success have _ : bi_own own_heap_i r = UPred.ownM (unit,r,unit) := rfl
  rfl

end Layouts
