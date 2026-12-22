module

import DimSum.Examples.RecHeapBij

namespace DimSumTest.RecHeapBij
open DimSum DimSum.Examples DimSum.Examples.RecHeapBij

attribute [local instance] default_rec_label_params

open DimSum.Examples.RecHeapBij.rec_heap_bij_example

example (b : HeapBij) (i s₁ s₂ s₃ : Prov)
    (h₁ : hb_bij b !! s₁ = some (HBShared i))
    (h₂ : hb_bij b !! s₂ = some (HBShared i))
    (h₃ : hb_bij b !! s₃ = some (HBShared i)) : (s₁,s₂) = (s₃,s₁) := by
  simplify_bij
  rfl

example (b : HeapBij) (i s t : Prov)
    (h₁ : hb_bij b !! s = some (HBShared i))
    (h₂ : hb_bij b !! t = some (HBShared i)) :
    s = t ∧ hb_bij b !! t = some (HBShared i) := by
  constructor
  simplify_bij
  rfl
  exact h₂

example (a b : HeapBij) (i s t : Prov)
    (h₁ : hb_bij a !! s = some (HBShared i))
    (h₂ : hb_bij b !! t = some (HBShared i)) :
    hb_bij a !! s = hb_bij b !! t := by
  simplify_bij
  exact h₁.trans h₂.symm

#print axioms same_prov_kind_equiv
#print axioms same_prov_kind_static_l
#print axioms same_prov_kind_static_r
#print axioms same_prov_kind_is_ProvBlock_iff
#print axioms heap_bij_eq
#print axioms hb_shared_static_eq_s
#print axioms hb_shared_static_eq_i
#print axioms hb_shared_lookup
#print axioms hb_shared_lookup_Some
#print axioms hb_shared_lookup_None
#print axioms hb_shared_rev_lookup_Some
#print axioms elem_of_hb_shared_s
#print axioms hb_shared_s_empty
#print axioms elem_of_hb_shared_i
#print axioms hb_shared_i_static
#print axioms hb_shared_i_empty
#print axioms hb_priv_s_lookup_None
#print axioms hb_priv_s_lookup_Some
#print axioms elem_of_hb_provs_i
#print axioms hb_provs_i_empty
#print axioms hb_share_big_empty
#print axioms const_lookup
#print axioms hb_update_const_s_big_empty
#print axioms hb_update_const_s_big_insert
#print axioms hb_shared_i_hb_update_const_s_big
#print axioms hb_shared_s_hb_update_const_s_big
#print axioms hb_provs_i_hb_update_const_s_big
#print axioms hb_shared_i_hb_update_const_i_big
#print axioms hb_shared_s_hb_update_const_i_big
#print axioms hb_provs_i_hb_update_const_i_big
#print axioms hb_update_const_i_big_alt_eq
#print axioms hb_update_const_i_big_alt_empty
#print axioms hb_update_const_i_big_alt_insert
#print axioms hb_provs_i_delete_s
#print axioms hb_shared_delete_s
#print axioms hb_priv_s_delete_s
#print axioms hb_delete_s_big_empty
#print axioms hb_delete_s_big_insert
#print axioms hb_provs_i_delete_i
#print axioms hb_shared_delete_i
#print axioms hb_shared_s_delete_i
#print axioms hb_priv_s_delete_i
#print axioms hb_delete_i_big_empty
#print axioms hb_delete_i_big_insert
#print axioms hb_priv_s_share
#print axioms hb_priv_s_update_const_s
#print axioms hb_provs_i_share
#print axioms hb_provs_i_update_const_s
#print axioms hb_provs_i_update_const_i
#print axioms hb_shared_share
#print axioms hb_shared_update_const_s
#print axioms hb_shared_update_const_i
#print axioms heap_bij_statics_eq
#print axioms heap_bij_alloc_shared1
#print axioms heap_bij_alloc_shared
#print axioms heap_bij_alloc_shared_big
#print axioms heap_bij_shared_lookup
#print axioms heap_bij_shared_lookup_big
#print axioms heap_bij_alloc_const_s
#print axioms heap_bij_alloc_const_s_big
#print axioms heap_bij_alloc_const_i_disj
#print axioms heap_bij_alloc_const_i
#print axioms heap_bij_alloc_const_i_big
#print axioms heap_bij_free_const_s
#print axioms heap_bij_free_const_s_big
#print axioms heap_bij_free_const_i
#print axioms heap_bij_free_const_i_big
#print axioms heap_bij_const_s_lookup
#print axioms heap_bij_const_s_lookup_big
#print axioms heap_bij_const_i_lookup
#print axioms heap_bij_update_const_s
#print axioms heap_bij_update_all
#print axioms loc_in_bij_same_prov_kind
#print axioms big_sepL2_ValNum_inv_r
#print axioms eval_binop_bij
#print axioms heap_in_bij_mono_bij
#print axioms heap_in_bij_alive
#print axioms heap_in_bij_lookup
#print axioms heap_in_bij_update
#print axioms heap_in_bij_update_r
#print axioms heap_in_bij_share
#print axioms heap_in_bij_alloc
#print axioms heap_in_bij_alloc_r
#print axioms heap_in_bij_free
#print axioms heap_in_bij_free_r
#print axioms heap_bij_inv_lookup
#print axioms heap_bij_inv_alive
#print axioms heap_bij_inv_lookup_s
#print axioms heap_bij_inv_update
#print axioms heap_bij_inv_update_s
#print axioms heap_bij_inv_alloc_s
#print axioms heap_bij_inv_alloc
#print axioms heap_bij_inv_alloc_list
#print axioms heap_bij_inv_range
#print axioms heap_bij_inv_free_s
#print axioms heap_bij_inv_free
#print axioms heap_bij_inv_free_list
#print axioms heap_bij_inv_share
#print axioms heap_bij_inv_share_big
#print axioms rec_heap_bij_init_union
#print axioms heap_bij_inv_share_init
#print axioms heap_bij_inv_share_inits
#print axioms heap_bij_init
#print axioms heap_bij_inv_init
#print axioms rec_heap_bij_trefines
#print axioms rec_heap_bij_call_mono
#print axioms rec_heap_bij_return_mono
#print axioms rec_heap_bij_proof
#print axioms rec_heap_bij_combine
#print axioms rec_heap_bij_sim_call_bind
#print axioms rec_heap_bij_sim_refl_static
#print axioms rec_heap_bij_refl
#print axioms rec_heap_bij_rec_closed
#print axioms rec_heap_bij_trefines_implies_ctx_refines
#print axioms bij_alloc_opt_refines
#print axioms bij_alloc_ctx_refines

end DimSumTest.RecHeapBij
