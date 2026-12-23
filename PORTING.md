# Source correspondence

The [pinned Rocq development](https://gitlab.mpi-sws.org/iris/dimsum/-/tree/be5a4ccb58f985a7024f62afea362d0e404601bd)
contains both DimSum and Hotpot. All 79 active files in its
[`_CoqProject`](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/_CoqProject)
have Lean counterparts. This guide follows the dependencies of the
port. Line numbers refer to the Rocq files at this revision.

The correspondence covers mathematical meaning, design, theorem
structure and use by clients. Proof scripts use Lean and Iris-Lean
directly. A choice made by a Rocq hint may be an explicit theorem
argument or a named instance in Lean. The [review clients](review/README.md)
check the available results without requiring identical search behavior.

Differences are recorded with each source file. The numbers identify
(1) an upstream defect or design problem, (2) an idiom expressed
differently in Lean, (3) a requirement of an actual client, or
(4) a limitation of the pinned Iris-Lean interface. Comments and
aborted proofs supply no results. The [paper guide](PAPERS.md) groups
the main results by topic.

## Coverage

The links open the pinned source and the corresponding Lean module.
The final column gives the first and last distinct source names with
`rocq_alias` attributes, in declaration order. For repeated names use
the first occurrence. In particular `pure_steps_tp` occurs at both
241 and 347 in `itree/program_logic/language.v`. The notes below also
cover notation, section boundaries, opacity and consumers.
`DimSum.Stdpp` supplies additional std++ operations and `DimSumTest`
contains extra Lean clients. These files are outside the count.

| Rocq file | Lean module under DimSum | Source declarations |
| --- | --- | --- |
| [dimsum/base.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/base.v) | [Base](DimSum/Base.lean) | `SplitAssumeInj` through `big_sepS_dom` |
| [dimsum/axioms.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/axioms.v) | [Axioms](DimSum/Axioms.lean) | `Ax.eq_rect_eq` through `AxChoice2` |
| [dimsum/universes.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/universes.v) | [Universes](DimSum/Universes.lean) | `TypeBelowState` through `TypeOfe` |
| [dimsum/ordinal.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/ordinal.v) | [Ordinal](DimSum/Ordinal.lean) | `ordinal` through `o_lt_ind` |
| [dimsum/module.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/module.v) | [Module](DimSum/Module.lean) | `mod_trans` through `opponent` |
| [dimsum/trefines.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/trefines.v) | [TRefines](DimSum/TRefines.lean) | `trace` through `steps_impl_submodule` |
| [dimsum/proof_techniques.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/proof_techniques.v) | [ProofTechniques](DimSum/ProofTechniques.lean) | `mod_to_trace` through `trefines1_implies_trefines2` |
| [dimsum/srefines.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/srefines.v) | [SRefines](DimSum/SRefines.lean) | `event` through `srefines_preorder` |
| [dimsum/filter.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/filter.v) | [Filter](DimSum/Filter.lean) | `filter_step` through `mod_filter_trefines'` |
| [dimsum/product.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/product.v) | [Product](DimSum/Product.lean) | `product_step` through `map_trans_ub_s` |
| [dimsum/state_transform.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/state_transform.v) | [StateTransform](DimSum/StateTransform.lean) | `StateTransformWf` through `state_transform_tstep_s` |
| [dimsum/seq_product.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/seq_product.v) | [SeqProduct](DimSum/SeqProduct.lean) | `seq_product_side` through `seq_map_trans_step_prog_recv_s` |
| [dimsum/io_mod.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/io_mod.v) | [IOMod](DimSum/IOMod.lean) | `io_case` through `io_proof_recv` |
| [dimsum/link.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/link.v) | [Link](DimSum/Link.lean) | `link_case` through `link_mod_respectfulIO` |
| [dimsum/lrefines.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/lrefines.v) | [LRefines](DimSum/LRefines.lean) | `lhas_trace` through `lrefines_preorder` |
| [dimsum/dem_module.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/dem_module.v) | [DemModule](DimSum/DemModule.lean) | `dem_event` through `dem_refines_preorder` |
| [dimsum/refinement_examples.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/refinement_examples.v) | [RefinementExamples](DimSum/RefinementExamples.lean) | `mod1_step` through `mod_ang_comm_not_trefines` |
| [dimsum/refines_meta.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/refines_meta.v) | [RefinesMeta](DimSum/RefinesMeta.lean) | `thas_trace_rel` through `lrefines_not_trefines` |
| [dimsum/satisfiable.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/satisfiable.v) | [Satisfiable](DimSum/Satisfiable.lean) | `satisfiable` through `tac_sat_start_proof` |
| [dimsum/iris/weak_embed.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/iris/weak_embed.v) | [Iris.WeakEmbed](DimSum/Iris/WeakEmbed.lean) | `WeakEmbed` through `weak_embed_embed` |
| [dimsum/iris/sat.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/iris/sat.v) | [Iris.Sat](DimSum/Iris/Sat.lean) | `view_updateP` through `sat_close` |
| [dimsum/prepost.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/prepost.v) | [Prepost](DimSum/Prepost.lean) | `prepost` through `prepost_mod_respectfulIO` |
| [dimsum/nb_mod.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/nb_mod.v) | [NBMod](DimSum/NBMod.lean) | `nb_step` through `nb_trans_has_trace` |
| [dimsum/iris/mono_ord.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/iris/mono_ord.v) | [Iris.MonoOrd](DimSum/Iris/MonoOrd.lean) | `ordinal_max` through `mono_ord_update` |
| [dimsum/iris/ord_later.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/iris/ord_later.v) | [Iris.OrdLater](DimSum/Iris/OrdLater.lean) | `ord_laterPreG` through `from_modal_ord_later` |
| [dimsum/iris/sim.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/iris/sim.v) | [Iris.Sim](DimSum/Iris/Sim.lean) | `curly_lambda1` through `sim_io_adequacy` |
| [dimsum/iris/expr.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/iris/expr.v) | [Iris.Expr](DimSum/Iris/Expr.lean) | `mod_lang` through `elim_modal_switch_mod_all_None_sim_gen_expr` |
| [dimsum/iris/combinators.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/iris/combinators.v) | [Iris.Combinators](DimSum/Iris/Combinators.lean) | `sim_mapP` through `simple_link_right_to_env` |
| [dimsum/filter_srefines.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/filter_srefines.v) | [FilterSRefines](DimSum/FilterSRefines.lean) | `filter_example.test_filter` through `mod_filter_srefines` |
| [dimsum/product_srefines.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/product_srefines.v) | [ProductSRefines](DimSum/ProductSRefines.lean) | `product_example.prod_mod1_step` through `failed_product_proof_attempts.mod_product_rel2` |
| [dimsum/iris/biown.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/iris/biown.v) | [Iris.BiOwn](DimSum/Iris/BiOwn.lean) | `BiOwn` through `bi_own_own` |
| [dimsum/iris/iris.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/iris/iris.v) | [Iris.Iris](DimSum/Iris/Iris.lean) | Imports only |
| [dimsum_examples/asm.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/asm.v) | [Examples.Asm](DimSum/Examples/Asm.lean) | `syscall_arg_regs` through `deep_to_asm_instrs_lookup_nat` |
| [dimsum_examples/rec.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/rec.v) | [Examples.Rec](DimSum/Examples/Rec.lean) | `block_id` through `label_state_alloc_zip_with_fmap` |
| [dimsum_examples/heapUR.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/heapUR.v) | [Examples.HeapUR](DimSum/Examples/HeapUR.lean) | `valO` through `heapUR_broker_elim` |
| [dimsum_examples/memUR.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/memUR.v) | [Examples.MemUR](DimSum/Examples/MemUR.lean) | `memUR` through `memUR_trader_switch` |
| [dimsum_examples/rec_to_asm2.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/rec_to_asm2.v) | [Examples.RecToAsm2](DimSum/Examples/RecToAsm2.lean) | `args_registers` through `rec_to_asm_proof` |
| [dimsum_examples/rec_to_asm_examples.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/rec_to_asm_examples.v) | [Examples.RecToAsmExamples](DimSum/Examples/RecToAsmExamples.lean) | `asm_add` through `full_add_stack` |
| [dimsum_examples/rec_heap_bij2.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/rec_heap_bij2.v) | [Examples.RecHeapBij2](DimSum/Examples/RecHeapBij2.lean) | `heap_bijUR` through `rec_heap_bij_example.bij_alloc_ctx_refines` |
| [dimsum_examples/rec_heap_bij_vertical2.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/rec_heap_bij_vertical2.v) | [Examples.RecHeapBijVertical2](DimSum/Examples/RecHeapBijVertical2.lean) | `rhbv_combine` through `rec_heap_bij_vertical` |
| [dimsum_examples/r2a_bij_vertical2.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/r2a_bij_vertical2.v) | [Examples.R2ABijVertical2](DimSum/Examples/R2ABijVertical2.lean) | `r2av_combine` through `r2a_bij_vertical_N` |
| [dimsum_examples/compiler/monad.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/compiler/monad.v) | [Examples.Compiler.Monad](DimSum/Examples/Compiler/Monad.lean) | `compiler_monoid` through `compiler_test.test_fn2` |
| [dimsum_examples/compiler/linear_rec.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/compiler/linear_rec.v) | [Examples.Compiler.LinearRec](DimSum/Examples/Compiler/LinearRec.lean) | `var_val` through `linear_rec_mod` |
| [dimsum_examples/compiler/ssa.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/compiler/ssa.v) | [Examples.Compiler.SSA](DimSum/Examples/Compiler/SSA.lean) | `ssa_var` through `cr2a_ssa.pass_fn_correct` |
| [dimsum_examples/compiler/linearize.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/compiler/linearize.v) | [Examples.Compiler.Linearize](DimSum/Examples/Compiler/Linearize.lean) | `tmp_var` through `cr2a_linearize.pass_fn_correct` |
| [dimsum_examples/compiler/mem2reg.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/compiler/mem2reg.v) | [Examples.Compiler.Mem2Reg](DimSum/Examples/Compiler/Mem2Reg.lean) | `cr2a_mem2reg.error` through `cr2a_mem2reg.pass_fn_correct` |
| [dimsum_examples/compiler/codegen.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/compiler/codegen.v) | [Examples.Compiler.Codegen](DimSum/Examples/Compiler/Codegen.lean) | `cr2a_codegen.error` through `cr2a_codegen.pass_fn_correct` |
| [dimsum_examples/compiler/compiler.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/compiler/compiler.v) | [Examples.Compiler.Compiler](DimSum/Examples/Compiler/Compiler.lean) | `tmp_var_ne_ssa_var` through `cr2a_test.test_sum` |
| [dimsum_examples/iris/rec_basic.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/iris/rec_basic.v) | [Examples.Iris.RecBasic](DimSum/Examples/Iris/RecBasic.lean) | `fnsUR` through `recgs_alloc` |
| [dimsum/itree/upstream.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/itree/upstream.v) | [ITree.Upstream](DimSum/ITree/Upstream.lean) | `ITree.flat_map` through `ITreeToTranslate_Ret` |
| [dimsum/spec.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/spec.v) | [Spec](DimSum/Spec.lean) | `void` through `bind_ret_l` |
| [dimsum/spec_mod.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/spec_mod.v) | [SpecMod](DimSum/SpecMod.lean) | `spec_step` through `spec_test.test_spec` |
| [dimsum/iris/spec.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/iris/spec.v) | [Iris.Spec](DimSum/Iris/Spec.lean) | `spec_inhabited` through `sim_src_TAssertOpt` |
| [dimsum_examples/iris/rec.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/iris/rec.v) | [Examples.Iris.Rec](DimSum/Examples/Iris/Rec.lean) | `rec_mod_lang` through `rec_link_right_handler_Return_external` |
| [dimsum_examples/iris/asm.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/iris/asm.v) | [Examples.Iris.Asm](DimSum/Examples/Iris/Asm.lean) | `instrsUR` through `asm_link_right_handler_Syscall` |
| [dimsum_examples/iris/rec_to_asm.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/iris/rec_to_asm.v) | [Examples.Iris.RecToAsm](DimSum/Examples/Iris/RecToAsm.lean) | `r2a_exchange_rem` through `asm_mem_stack_store_below_sp` |
| [dimsum/itree/events.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/itree/events.v) | [ITree.Events](DimSum/ITree/Events.lean) | `stateE` through `step` |
| [dimsum/itree/small_itree.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/itree/small_itree.v) | [ITree.SmallITree](DimSum/ITree/SmallITree.lean) | `SmallITree.itreeF` through `SmallITree.SmallITree_supseteq_preorder` |
| [dimsum/itree_mod.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/itree_mod.v) | [ITreeMod](DimSum/ITreeMod.lean) | `itree_step` through `itree_test.test_itree` |
| [dimsum/iris/itree.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/iris/itree.v) | [Iris.ITree](DimSum/Iris/ITree.lean) | `itreeGS` through `sim_gen_assert` |
| [dimsum/pseudo.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/pseudo.v) | [Pseudo](DimSum/Pseudo.lean) | `sel_check` through `sim_gen_pcall_int` |
| [dimsum_examples/iris/pseudo.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/iris/pseudo.v) | [Examples.Iris.Pseudo](DimSum/Examples/Iris/Pseudo.lean) | `pseudo_rec_fn` through `echo_pseudo_refines_echo_pseudo` |
| [dimsum_examples/iris/echo/echo_progs.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/iris/echo/echo_progs.v) | [Examples.Iris.Echo.EchoProgs](DimSum/Examples/Iris/Echo/EchoProgs.lean) | `echo_rec` through `sim_putc_pseudo` |
| [dimsum_examples/iris/echo/echo_rec_speclang.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/iris/echo/echo_rec_speclang.v) | [Examples.Iris.Echo.EchoRecSpeclang](DimSum/Examples/Iris/Echo/EchoRecSpeclang.lean) | `linked_prog` through `full_rec_trefines_echo_rw_buf` |
| [dimsum_examples/iris/echo/echo_rec_pseudo.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/iris/echo/echo_rec_pseudo.v) | [Examples.Iris.Echo.EchoRecPseudo](DimSum/Examples/Iris/Echo/EchoRecPseudo.lean) | `linked_prog` through `naive_putc_trefines_naive_spec` |
| [dimsum_examples/iris/echo/echo_asm_speclang.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/iris/echo/echo_asm_speclang.v) | [Examples.Iris.Echo.EchoAsmSpeclang](DimSum/Examples/Iris/Echo/EchoAsmSpeclang.lean) | `echo_f2i` through `echo_getc_linked_read_putc_trefines_echo_syscall` |
| [dimsum_examples/iris/rec_src_linking_example.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/iris/rec_src_linking_example.v) | [Examples.Iris.RecSrcLinkingExample](DimSum/Examples/Iris/RecSrcLinkingExample.lean) | `TCallRetSel` through `src_linking_test_refinement` |
| [dimsum_examples/iris/wrapper_test.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/iris/wrapper_test.v) | [Examples.Iris.WrapperTest](DimSum/Examples/Iris/WrapperTest.lean) | `test_rec` through `test_refines_spec` |
| [dimsum_examples/iris/buffer.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/iris/buffer.v) | [Examples.Iris.Buffer](DimSum/Examples/Iris/Buffer.lean) | `buffer_base_addr` through `buffer_example_compiled_trefines_spec` |
| [dimsum_examples/coroutine.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/coroutine.v) | [Examples.Coroutine](DimSum/Examples/Coroutine.lean) | `yield_addr` through `coro_spec` |
| [dimsum_examples/print.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/print.v) | [Examples.Print](DimSum/Examples/Print.lean) | `__NR_PRINT` through `print_asm_refines_spec` |
| [dimsum_examples/coroutine_example.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/coroutine_example.v) | [Examples.CoroutineExample](DimSum/Examples/CoroutineExample.lean) | `stream_addr` through `complete_refinement` |
| [dimsum_examples/int_ptr_cast.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/int_ptr_cast.v) | [Examples.IntPtrCast](DimSum/Examples/IntPtrCast.lean) | `int_to_ptr_asm` through `complete_refinement` |
| [dimsum_examples/memmove.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/memmove.v) | [Examples.Memmove](DimSum/Examples/Memmove.lean) | `locle_addr` through `complete_refinement` |
| [dimsum_examples/rec_heap_bij.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/rec_heap_bij.v) | [Examples.RecHeapBij](DimSum/Examples/RecHeapBij.lean) | `heap_bij_elem` through `rec_heap_bij_example.bij_alloc_ctx_refines` |
| [dimsum/irefines.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/irefines.v) | [IRefines](DimSum/IRefines.lean) | Imports only |
| [dimsum/itree/program_logic/language.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/itree/program_logic/language.v) | [ITree.ProgramLogic.Language](DimSum/ITree/ProgramLogic/Language.lean) | `LanguageMixin` through `rtc_pure_step_val` |
| [dimsum/itree/asm.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/itree/asm.v) | [ITree.Asm](DimSum/ITree/Asm.lean) | `set_asm_run_state` through `asm_refines_asm_itree` |
| [dimsum/itree/rec.v](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/itree/rec.v) | [ITree.Rec](DimSum/ITree/Rec.lean) | `get_rec_heap` through `rec_refines_rec_itree` |

## Reading Rocq names

The name after `rocq_alias` is relative to `Rocq`. Use the Lean name
next to the attribute in new code. For instance, to trace the compiler
theorem, search for `rocq_alias dimsum.examples.compiler.compiler.compile_correct`
in [Compiler.lean](DimSum/Examples/Compiler/Compiler.lean). The Lean
name is `DimSum.Examples.compile_correct`. Constructors and projections
also have aliases, sometimes on an `attribute` command directly after
their parent.

For a name and order check, compile the pinned `_CoqProject`, then
read the `prf`, `def`, `ind`, `rec`, `inst`, `ax`, `abbrev`, `constr`
and `proj` records in each `.glob` in source offset order. Qualify the
name by the `F` header and optional module path, keeping the first
occurrence of a repeated name. Compare to the `dimsum.` aliases in
the matching Lean module. The 4,176 distinct names common to the two
lists have the same per-file order. This includes all 2,019 completed
`prf` records. The other 32 `prf` records, five anonymous `def` records
and three `inst` records end in `Abort`.

The remaining seven source entries are `sqsupseteq_rewrite`,
`o_le_rewrite`, `subtrace_rewrite`, `eta_state` and the local
specializations `map_img`, `kmap` and `M`. See the encoding notes for
`base.v`, `ordinal.v`, `trefines.v`, `compiler/codegen.v` and
`compiler/monad.v`. The 4,274 aliases include 98 names outside
these record kinds. In particular, the compiler assigns 41 record
constructors names starting with `Build_`. These name the corresponding
Lean `.mk` constructors, including `Build_fndef` and `Build_TStepI`.
Other names include explicit record constructors, `wp_ind`, all
seven results exported by `UIPM`, the tactic `r2a_compile` and five
instances assigned names by Rocq. The [compiled comparison](review/README.md)
checks both directions, including all inductive types and constructors.

Seven other compiled names are registrations for Rocq automation (2).
The three `Params_instance_0` constants set the arity for setoid
rewriting of `sqsupseteq` (`base.v` 263), `CoreCancelable`
(`iris/sat.v` 68) and `weak_embed` (`iris/weak_embed.v` 16).
The three `RewriteRelation` registrations and `eta_state` are listed
above. Lean uses relation-specific congruence lemmas and record updates.
There are no Lean registration objects for those two Rocq facilities.

### Imports and visibility

Compare the `Require` commands at the top of each active source with
the Lean module header. Counting each pair of active files once gives
297 direct dependencies. All 115 `Require Export` edges have direct
`public import` counterparts. Another 72 imports are public because
Lean checks that the types and exposed bodies of public declarations
only use publicly available constants (2). For example, `Product`
exposes `Filter` through `map_trans`. `RecToAsmExamples` exposes
`RecToAsm2`, which already makes the Rec and Asm types available
via `HeapUR` and `MemUR`. Some proof files share extra support
modules outside this count.

For a proof-only dependency a Lean `module` client may need a
separate import where a qualified name works in Rocq (2). Compare
`From dimsum.examples.compiler Require Import compiler.` and
`Check @r2a_bij_vertical2.r2a_bij_vertical_N.` with a Lean module
importing only `DimSum.Examples.Compiler.Compiler`. The Lean proof
of `compile_correct` uses `DimSum.Examples.r2a_bij_vertical_N`
internally. To use the latter directly, also import
`DimSum.Examples.R2ABijVertical2`. The root `DimSum` reexports all
79 counterparts. Each [test client](DimSumTest.lean) starts with
`module`, so it can only access the public declarations of its
imports. The [pipeline client](DimSumTest/Examples/Compiler/Compiler.lean)
checks this distinction for those two names.

Qualified names matter for `Local Definition`, `Local Fixpoint` and
`Local Lemma`. For example, after `From dimsum.core.iris Require
Import sat.`, `Locate satI_unseal.` reports `sat.satI_unseal`.
Lean uses `protected` so `open DimSum` leaves the short name out of
scope and `DimSum.satI_unseal` still works. This also covers the
ownership seals (`iris/rec_basic.v` 142–146 and `iris/asm.v` 50–54,
68–72), `sim_gen_unseal` (`iris/sim.v` 680–681), `heapN_bufN_ne`
(`iris/echo/echo_rec_pseudo.v` 442), the expression invariant
(`itree/rec.v` 143–193) and the programs inside `spec_test` and
`itree_test`. `Local Instance` scopes the registration. A name like
`default_rec_label_params` remains available to opt in locally.

Rocq `Qed` instances with data, such as `player_eq_dec`, the Rec
decisions, `Shrink`, `ShrinkEvents` and signature inclusions, use
`@[instance] opaque`. The `satG` construction and the laws supplied
to the ordinal algebra keep their opaque proofs separate from the
operations. For proofs in `Prop` the Lean form is `theorem`,
including the projected seal equations, rewrite witnesses,
`min_ord_op_min` and the generated `wp_ind`. Lean identifies proofs
of the same proposition definitionally. Unfolding a proof body is
unavailable, while its full statement can be used for rewriting.

### Scoped notation

Use `open DimSum` for the names and symbols, or `open scoped DimSum`
for notation and scoped instances. [Notation.v](review/Notation.v)
and [Notation.lean](review/Notation.lean) check the parsed terms
by reflexivity. The Lean precedence numbers run in the opposite
direction to Rocq's. These are the important relative precedences (2).

* `ordinal.v` 63–64, `itree/upstream.v` 30–31, `iris/ord_later.v` 124
  and `iris/sim.v` 92–97, 263, 704–705 and 1250–1257 use level 20.
  In Lean `oS?`, `Tau?`, `▷ₒ`, `▷ₒ?`, `⤳`, `⤇` and `⤆` bind at 72.
  Application fits in the operand and equality stays outside it.
* `trefines.v` 277–278, 291–292, 311–312, 652 and 777, `lrefines.v`
  56–57, `srefines.v` 32 and `dem_module.v` 32 use level 40. Lean
  uses 70 for these steps and trace judgments. The simulations in
  `proof_techniques.v` 286–289 and `iris/sim.v` 697–698, 1008–1009
  and 1690–1691 have comparison precedence. Handler lifting at
  730–737 binds one level more tightly.
* `iris/sim.v` 303–311. All four side-dependent connectives associate
  to the right at the precedence of `∗` and `∧`, above `∨`. E.g.
  `P ∗ Q ∗/-∗{ts} R` contains `ts_star_wand ts Q R`.
* `itree/small_itree.v` 162–163. The conversion functions are available
  as prefixes and as `(↓ᵢ)` and `(↑ᵢ)`, for example in `List.map`.

## dimsum/base.v

* Lines 14–109 and 123–258 define Ltac scripts. The Lean proofs
  use `cases` to invert steps, `obtain` to unpack conjunctions,
  `refine` with explicit witnesses, and Iris-Lean's `iintro`,
  `isplit` and `iframe`. The map proofs use the lookup and
  register-list laws below. See `asm_step_Jump_i`,
  `rec_heap_bij_combine` and `asm_add_client_refines_rec_add_client`.
* Lines 111–121. `SplitAssumeInj`, `SplitAssumeInj2` and
  `SplitAssumeInj3` are marker classes. Their fields prove `True`.
  The Rec event updates have the corresponding instances. A marker
  alone implies no injectivity.
* Lines 261–277. `SqSupsetEq` supplies `⊒` for the relation in
  `itree/small_itree.v`.
* In the std++ dependency, `base.v` 417–421, 493–496 and 815–816,
  `inj2_inj_1` and `inj2_inj_2` derive unary injectivity from `Inj2`.
  Its two argument relations are `semiOutParam` so the binary
  instance can determine the relation on the fixed argument.
  `pair_inj` supplies the instance for `Prod.mk`. See the rekeyed
  blocks in `heapUR.v` and `iris/rec.v`. The [SSA test](DimSumTest/Examples/Compiler/SSA.lean)
  also checks both partial applications of `ssa_var`.
* Lines 280–355. `map_union_weak` updates only the second map's keys.
  The insertion proof splits on the key and then on the second lookup.
  See the heap update in `dimsum_examples/heapUR.v` and both uses
  of `map_union_weak_insert` in `dimsum_examples/memmove.v`. `fresh_map`
  zips the enumeration with a fresh list of the same length. The
  no-duplicates proof on the fresh values gives injectivity by swapping the
  pairs. `rec.v` lines 51–65 also inspect how the fresh values were chosen.
  `Infinite` therefore carries the selector as well as its laws.
  The order in `Stdpp.elements` decides which key receives each
  fresh name. `codom` at 355–356 also uses `Stdpp.map_to_list`.
* Lines 358–462. `lookup_gmap_curry_Some` uses nonempty rows and
  `lookup_map_curry` in both directions. The latter is proved by the
  right fold over the entries. `lookup_kmap_Some_strong` assumes injectivity
  only at keys present in the map, as in `r2a_bij_vertical2.v` lines 88–102.
  Its induction restricts that hypothesis to the tail.
* Lines 464–630. The difference rules use lookup extensionality.
  `map_subseteq_exists_L` constructs a filtered submap. Agreement implies
  commutativity, which gives `map_union_subseteq_agree_r`. In
  `rec_to_asm2.v` line 310 that inclusion closes a transitivity step.
  Line 893 uses `map_difference_eq_dom_L` before the union decomposition.
* Lines 632–714. `list_to_map_list_find` tracks the first matching
  index. `list_to_map_lookup_Some` expands that search to exclude
  earlier keys, as used by `compiler/ssa.v` line 257. The agreement
  variant and `NoDup_fst_imp_list_ag` give the weaker index test for
  `rec.v` line 1471. `map_to_list_union` proves a permutation by peeling
  off fresh keys. [Base tests](DimSumTest/Base.lean) check conflicting
  duplicate keys, updates at absent keys and a relabelling injective
  only on the support.
* Lines 716–930. The set and list rules keep the first-index condition,
  the multiplicities in `Submseteq`, and the length premise in the zip
  and join laws. `submseteq_app_difference` proves a permutation by
  no-duplicates and membership after `submseteq_NoDup`. The register
  collection proof in `dimsum_examples/iris/asm.v` lines 385, 400 and
  417 splits the resulting list with `big_sepL_app`.
* Lines 931–1006. `set_equalize_ind` inducts on the two ordered set
  differences in turn. `map_equalize_ind` invokes `set_equalize_ind_L`
  on domains before inducting on the left operand of a union for value
  replacement. The three cases are used twice, on blocks and on
  offsets, in `heapUR.v` lines 754 and 768. See also `memUR.v` line 258.
* Lines 1009–1105. An absent option is a prefix of either alternative.
  `seqZ` truncates negative lengths to zero. The formatter prepends
  one decimal byte and recurses on the quotient. In `compiler/ssa.v`
  lines 16–21, `pretty_N_digits` excludes the delimiter after the last
  split by `app_inj_middle`. `compiler/compiler.v` line 17 instead uses
  `pretty_N_last` to distinguish temporary names.
* Lines 1107–1191. `prop_least_fixpoint` quantifies over closed predicates.
  Unfolding in the second direction uses the first introduction rule.
  `prop_least_fixpoint_ind_wf` uses ordinary induction on the strengthened
  predicate with local instance `wf_pred_mono`. `trefines.v` lines 650–705
  and 774–881 use the unary and paired eliminators for the two kinds of
  steps. `itree_mod.v` lines 107 and 130–131 use the strengthened pair
  rule and unfold it again.
* Lines 1194–1419. `map_scramble` compares total lookups outside a
  register list and `map_preserved` compares inside it. Insertion removes
  all occurrences from the latter obligation. The left rules use symmetry
  and the right rules. `memmove.v` lines 111–115 uses both kinds.
  [Base tests](DimSumTest/Base.lean) include an absent key and an explicit
  default value, repeated registers and a delimiter before a decimal suffix.
* Lines 1421–1482. `bi_mono1` stores the witness predicate and a linear
  wand to the requested predicate. Duplication uses elimination and
  monotonicity. The introduction rule composes `bi_mono1_intro0` and
  `bi_mono1_mono`. See `itree/wp_itree.v` lines 140–141 and 302.
* Lines 1484–1713. The list and map frame proofs carry the resource
  through the head before invoking induction. The basic update versions
  pass the updated witness to the tail, then specialize at the unit type.
  `iris/weak_embed.v` line 425 uses `big_sepM_impl_bupd_frame`. For
  `big_sepM_impl_rel`, delete the matched source entry and use uniqueness
  of the target key to justify the induction hypothesis. Both directions
  of a correspondence in `r2a_bij_vertical2.v` lines 484 and 500 need this
  rule. Map sequence and key relabelling preserve the insertion inductions.
* Lines 1715–1768. `big_sepM2_list_to_map_2` permits duplicate keys under
  affinity. `big_sepM2_union` extracts domain equality and calls the
  overlapping insertion rule under the affine or absorbing alternative.
  `compiler/mem2reg.v` line 742 applies it repeatedly. Deletion rewrites
  the paired product with `bigSepM2_alt` and `zipWith_delete` before using
  `big_sepM_delete_2`. The tests exercise overlap and deletion with only a
  local affinity premise.
* Lines 1770–1840. `big_sepS_exist` constructs the witnessing map by
  insertion. `big_sepS_map_img_1` needs injective values to pull resources
  back to the map, as in `r2a_bij_vertical2.v` line 454. The other
  direction allows repeated values under the local discard condition.
  `big_sepS_map` and `big_sepS_dom` split the fresh singleton from the union.

### Encoding differences

* **Lean idiom (2), lines 1–277.** Lean record updates, pattern matching,
  `cases`, rewriting and typeclass inference take the place of RecordSet,
  Ltac, ssreflect syntax, hint databases and the `sqsupseteq_rewrite`
  registration for Rocq setoid rewriting. `SqSupsetEq.sqsupseteq`
  has scoped infix, function and section notation, including
  `(⊒@{A})` and `x ⊒@{A} y`. See the preorder and congruence
  proofs in `ITree.SmallITree` and the [Base client](DimSumTest/Base.lean).
  The marker classes wrap a proof of `True` in a
  Lean structure. Rocq's single-field classes reduce to the field type.
  `About split_assume_inj3_inj3.` after importing `dimsum.core.base` shows
  that Rocq generalizes the identifier `Inj3` itself. The Lean theorem
  keeps that parameter. Lean cannot infer the arbitrary family from the
  conclusion, so only the first two rules participate in instance search.
* **Lean idiom (2), lines 281–714.** Iris-Lean splits `FinMap` into
  `PartialMap`, `FiniteMap` and their laws. Concrete `gmap` and `gset`
  statements here work for lawful finite maps and sets. `bindAlter`
  implements `map_imap` by lookup. `dom` is the predicate of defined
  keys, `dom_set` its finite enumeration. `mem_dom_set` relates them.
  Extensional set equality uses `LawfulSet.ext`. Lookup success uses
  `Option.isSome` or the equivalent existence of a value. Total lookup
  on a missing row defaults to the empty map.
* **Iris-Lean interface (4), lines 312–356.** Using the storage tree's
  `toList` for `elements` changed `fresh_map`. For blocks 0, 1 and −1,
  the pin assigns the first fresh name to −1. See the paired reductions
  in [Rocq](review/Order.v) and [Lean](review/Order.lean).
  [FoldOrder](DimSum/Stdpp/FoldOrder.lean) implements the positive-key
  tree traversal from std++ `gmap.v` 261–277. A fold visits the root,
  even subtree and odd subtree, so prepending entries gives the reverse
  order. `FoldCode` takes the injection from `Pos.Countable` or, for
  larger keys, directly. The original keys are stored with the values.
  `elements_eq_of_get` and `map_to_list_eq_of_get` prove equality to
  the traversal of **any** such tree with the specified lookups. This
  covers compression of empty nodes. `fresh_list_succ_elements` uses
  the selector's permutation law to justify enumerating the exclusion
  set in storage order. The sequence assigned to keys therefore
  depends on their codes and the selector, independently of storage.
* **Iris-Lean interface (4), lines 424–450 and 702–713.** The first-key
  induction in std++ rewrites the remaining enumeration by equality.
  `Iris.Std.LawfulFiniteMap.toList_insert` promises only a permutation.
  `DimSum.map_list_ind_of_perm` carries the actual list tail and its
  `ofList` map together, using `toList_noDupKeys`, `mem_ofList` and
  `toList_get`. `map_list_ind` takes the identity permutation.
  `kmap` and `map_to_list_union` work with arbitrary finite maps and
  their own enumeration. Neither requires a positive encoding.
* **Lean idiom (2), lines 716–1006.** Iris-Lean supplies `LawfulSet`
  and `LawfulFiniteSet` with extensional equality. The three semiset rules
  take this interface. The general induction rule still takes a transport
  premise on pointwise membership, which the `_L` rule discharges by
  extensionality. The map rule takes the domain type as `D`. Lean infers
  the remaining map and set operations from their law classes.
  `Submseteq.iff_subperm` proves equivalence to Batteries' relation.
  `list_difference` removes all members of the right operand.
  Uniform list predicates are expressed as `∀ x ∈ l, P x`.
* **Lean idiom (2), lines 1031–1105.** `Ident` is a list of bytes, the
  inductive data of a Rocq string. `string_to_list` is the identity, so
  equality and append correspondence are definitional. `Ident.ofString`
  is an optional UTF-8 input adapter. `Nat` represents binary natural
  values. `pretty_N_go` decreases on division by ten and satisfies
  `pretty_N_go_step`. Rocq's guard on the accessibility proof is specific
  to its reduction machinery.
* **Lean idiom (2), lines 1114–1117 and 1194–1419.** The least fixed
  point has no simplifier attribute. The three map predicates become
  irreducible after their rules. `map_list_included_iff` proves the
  source finite-set characterization for any domain instance.
  Apply `map_list_included_insert` and `map_list_included_is_Some`
  directly. Use `simp (disch := decide) only` with the relevant
  insertion lemmas for closed register lists, as in the
  [Base tests](DimSumTest/Base.lean) and the
  [addition proofs](DimSum/Examples/RecToAsmExamples.lean).
* **Lean idiom (2), lines 376, 429 and 1421–1840.** The section-local
  specializations of `map_img` and `kmap` use implicit type arguments on
  `DimSum.map_img` and `Iris.Std.FiniteMap.kmap`. The big operators follow
  Iris-Lean's scoped notation. Rocq's validity coercion on wands becomes
  an explicit `⊢`. Proof-mode tactics are imported privately as upstream.
  The frame rules use `BIUpdate` and the paired-map insertion rule is
  named `bigSepM2_insert_elim` in the pin. These results quantify over
  `BI PROP`. No choice of ghost functors is needed here.

## dimsum/axioms.v

* Lines 4–20. `Ax.eq_rect_eq` is reflexivity by proof irrelevance.
  `Print Module UIPM.` shows the seven fields exported by the
  application of `EqdepTheory`. `UIPM.eq_dep_eq` derives equality
  in the same fiber from transport and `UIPM.eq_rect_eq`. It feeds
  both `UIP` (then `UIP_refl` and `Streicher_K`) and `inj_pair2`.
  The latter converts equality of dependent pairs to `EqDep` by
  transporting its reflexivity proof. These proofs have no axioms.
* Lines 22–52. `AxChoice` uses `Classical.axiomOfChoice`. `AxChoice1`
  applies it on a subtype. `AxChoice2` applies the first variant to a
  product, as required by `product.v` line 148. `AxClassic` uses
  `Classical.em`, `AxProofIrrelevance` is reflexivity, and
  `AxFunctionalExtensionality` is `funext` over two independent
  sorts. This also supports the result of `cmap` with an arbitrary
  error sort (`compiler/monad.v` lines 156–166). The last two are used in
  `prepost.v` line 180 and `trefines.v` lines 139–140 respectively.
  [Axiom reports](DimSumTest/Axioms.lean) check each declaration.

### Encoding differences

* **Lean idiom (2), lines 4–32.** The five Rocq assumptions follow
  from Lean foundations. A namespace provides the instantiated
  interface of the standard library functor. `UIPM.EqDep` has the
  single constructor of `Stdlib.Logic.EqdepFacts.eq_dep`.
  The family for `eq_dep_eq` and `eq_rect_eq` takes values in `Sort`
  so `UIP` can specialize the family to `x = ·` as in Rocq.
  `UIPM.mk_eq` rewrites a `Sigma.mk` equality by `UIPM.inj_pair2`.
  In `mstate_var_merge` and `mstate_var_agree` at `iris/sim.v`
  111 and 122, `MStateVarType.mk.inj` gives a heterogeneous equality
  of the states. Their common type allows `eq_of_heq`. The
  [test](DimSumTest/Axioms.lean) checks an equality chain and a
  pair with different first projections. Lean's dependent `cases`
  already resolves the equalities that force the extra inversion
  step at `ordinal.v` lines 33–38.

## dimsum/universes.v

* Lines 4–23. With lower level `b`, `TypeBelowState`, `TypeState` and
  `TypeOrdinal` are `Type b`, `Type (b+1)` and `Type (b+2)`. `TypeEvent`
  is independent. At joint uses the OFE level must be at least `b+2`.
  [Ordinal tests](DimSumTest/Ordinal.lean) branch over the whole smaller
  universe and put the ordinal at the least compatible OFE level.
  [Module tests](DimSumTest/Module.lean) also store types as states.

### Encoding differences

* **Lean idiom (2), lines 15–23, ordinal.v lines 8–15 and module.v
  lines 18–33.** Lean has no global universe inequality declarations or
  implicit cumulativity. The abbreviations use successors for strict
  inequalities and `TypeOfe` takes an explicit level. Use
  `max (b+2) r` at an OFE use shared with ordinals. The bare module and
  ordinal operations generalize over the state level `s`, specializing
  to `s = b+1` when the level below is needed. This also admits `s = 0`
  for modules with natural-number states, as in `refinement_examples.v`.
  The state-sized choice and the next higher ordinal level remain
  coupled for every `s`. This does not resolve the level-zero limits on
  ghost variables and fancy-update soundness in the pinned Iris library.

## dimsum/ordinal.v

* Lines 8–69. The order has zero, successor, universal choice on the
  left and selection on the right. Transitivity inducts on the first
  derivation and then on the last tree where needed. Equivalence means
  mutual ordering. `oS_maybe` and `nat_to_ord` use the raw constructors.
* Lines 71–135. `o_min` nests two recursors, examining the left choice
  first. The right choice laws use induction and `oChoice_mono`.
  `o_min_mono` inducts on order derivations. The two monotonicity rules
  and the equivalence rule retain their separate statements.
* Lines 137–224. Commutativity and associativity start with their own
  structural inductions. `o_min_assoc_2` reverses the first direction
  by commuting the factors and applying `o_min_assoc_1`.
  `o_min_l_2` uses induction on the order derivation. `iris/mono_ord.v`
  lines 54–93 lift these laws to bounds with a maximum.
* Lines 226–281. `o_le_S` precedes the Boolean laws used in
  `proof_techniques.v` lines 513–514. `o_not_le_S` rules out a choice
  containing its own successor bound. `o_lt_ind` first proves the
  assertion for every strictly smaller argument by structural
  induction. See `proof_techniques.v` lines 148 and 340 and
  `iris/mono_ord.v` line 108. [Tests](DimSumTest/Ordinal.lean) show that
  choice over all natural bounds has no finite upper bound and inspect
  the order of recursion by definitional equality.

### Encoding differences

* **Lean idiom (2), lines 11–47, 71–80 and 127–135.** Constructor
  indices recoverable from the goal are implicit. `⊆` and `≤` denote
  the same order. `≈` denotes mutual ordering. The rewrite registration
  `o_le_rewrite` and Rocq Proper search are replaced by explicit
  congruence lemmas, reflexivity and transitivity instances. The two
  recursors for `o_min` reduce in the kernel. There is one difference
  when the right argument is a variable (lines 71–87, 171–173).
  A left choice unfolds immediately in Lean. The inner fixpoint in
  Rocq waits for the right constructor. Compare `left_choice` in
  [Clients.v](review/Clients.v) and [Clients.lean](review/Clients.lean).
  The two choice inequalities still have the same statements.
  The definition is marked
  `noncomputable` because Lean's code generator does not compile direct
  inductive recursors. Its equations are transparent.

## dimsum/module.v

* Lines 18–41. `ModTrans` packages a state type and a step relation
  taking an optional event and a whole predicate of successors. `Module`
  adds an initial state of that type. There is no coercion. `VisNoAng`
  requires a singleton predicate only on a visible step.
  `seq_product.v` lines 139 and 153 use this property on the selected
  component. [Tests](DimSumTest/Module.lean) allow both empty and
  branching silent choices and rule out the corresponding unrestricted
  visible transition.
* Lines 43–63. `IOType` and `io_event` preserve polarity. `¡` means
  outgoing and `¿` incoming. Both expand directly to `some` of
  the pair. Even an extra lambda application here blocks instance
  search for `elim_modal_switch_recv_src` at the `TVis` step of
  `src_linking_test_refinement`. The [simulation client](DimSumTest/Iris/Sim.lean)
  uses explicit pairs on both the target and source. `Player` has decidable equality and
  `opponent` exchanges its two cases. The final three-player proposal
  is a comment.

### Encoding differences

* **Lean idiom (2), lines 18–41.** Lean constructors are `ModTrans.mk`
  and `Module.mk`. The former infers the state type from the step.
  `VisNoAng.vis_no_all` is a class projection in place of a class
  definition reducible to the property.

## dimsum/trefines.v

* Lines 11–196. `Trace` has four constructors. Append recurses over
  the first argument, distributing over both kinds of choice. The
  six subtrace rules give the preorder by induction on the derivation
  and case analysis or induction on the right tree. `tub` is empty
  existential choice and `tnb` is empty universal choice.
* Lines 200–343. `under_tall` preserves the surrounding universal
  branches. `thas_trace_simple` omits the universal rule. In
  `tnhas_trace` the bound on a step is a successor of a choice over
  **all** successors satisfying the step predicate. The universal rule
  needs the choice alone.
* Lines 344–540. `thas_trace_inv` and `thas_trace_trans` induct on
  derivations. The nil, cons, existential and universal inversion
  families lead to `thas_trace_app_inv` by induction on the prefix.
  See `proof_techniques.v` line 153. `thas_trace_post` splits
  classically on whether every branch admits the false postcondition.
* Lines 542–634. `tnhas_trace_inv` retains a bound for each successor.
  `thas_trace_n_1` chooses those bounds with `AxChoice1` and the
  universal family's bounds with `AxChoice`. `thas_trace_n_2` erases
  them by induction. `trefines.tref_subset` sends every implementation
  trace to a specification trace. `proof_techniques.v` lines 125 and
  294 use the existential bound in that direction.
* Lines 636–758. `steps_spec` uses the impredicative least fixed point.
  The first implication of `steps_spec_has_trace` uses its induction
  principle. The reverse uses simple trace induction via
  `thas_trace_nil_inv` and `steps_spec_has_trace_elim`. See
  `state_transform.v` lines 83–84.
* Lines 760–887. `steps_impl` takes the fixed point on pairs with a
  Boolean progress flag in the continuation. Composition, weakening,
  `steps_impl_elim_n` and `steps_impl_submodule` all use
  `prop_least_fixpoint_pair_ind`. The indexed elimination follows
  `tnhas_trace_inv` under universal choice and bounds a selected silent
  successor by the original choice. See `proof_techniques.v` lines
  509 and 522, `product.v` line 356 and `io_mod.v` lines 90 and 104.
  [Tests](DimSumTest/TRefines.lean) check delayed emission, strict
  inclusion, empty choices and a choice indexed by small types.

### Encoding differences

* **Lean idiom (2), lines 35–161, 231–233, 344–359, 542–557 and
  629–634.** As for ordinals, `subtrace_rewrite` and Proper search
  become named congruences and Lean order instances. Constructor
  indices inferred from the premises or goal are implicit. The
  implementation-step functional has no automatic simplification
  attribute, corresponding to `simpl never` at line 775.
* **Lean idiom (2), lines 326–342 and 889–913.** The trace
  constructors and `TTraceStepNone` and `TTraceStepSome` apply
  directly. Use `thas_trace_inv` or `tnhas_trace_inv` on the
  chosen hypothesis and eliminate `under_tall` with the
  lemma for the target relation. See `mod1_trefines_mod2`
  and [the stopped module](DimSumTest/TRefines.lean).

## dimsum/proof_techniques.v

* Lines 8–86. `mod_to_trace` branches universally over steps and
  existentially over their successors. `thas_trace_mod_to_trace`
  inducts on the bound. `mod_to_trace_mono` reverses its order by
  induction on the order derivation. Both invariant rules compose
  traces by induction on the implementation derivation. The second
  rule also transports the invariant through universal choice.
* Lines 88–160. `wp` matches every allowed step at every strictly
  smaller bound. `wp_implies_refines` extracts a witness by
  `thas_trace_n`, inducts on the indexed derivation and uses `wp_mono`
  to descend to individual branches. `wp_complete` sends the
  characteristic trace through `tref_subset` and uses `o_lt_ind`.
  After `mod_to_trace_mono` it inverts the universal, appended and
  existential traces in that order. See `product.v` lines 256–268
  and `state_transform.v` lines 48–64 for consumers of both directions
  and of `Wp_step`.
* Lines 163–277. `simF` is the premise of `sim_step` with the recursive
  relation abstracted. `sim_wp` inducts on the ordinal and uses
  `o_le_choice_inv` on a choice. For the converse, `existential_property`
  uses `AxChoice` to choose a counterexample bound for each candidate,
  combines them by `oChoice` and contradicts downward closure.
  `wp_sim_inner` uses this argument once to select the specification
  predicate and again, after `forall_forall`, to select an implementation
  state. `wp_sim` coinducts with the relation holding at all bounds.
  `sim_trefines` uses `sim_wp_iff`, `wp_implies_refines` and `wp_complete`.
* Lines 279–463. `tsim` quantifies over bounded implementation
  traces and prepends the pending specification trace. `tsim_remember'`
  uses `o_lt_ind`. `tsim_remember` supplies a downward-closed invariant.
  `tsim_remember_call` remembers a depth, a private transition and
  `tsim_remember_call_stack`. Stay uses both stack weakening lemmas,
  call pushes a frame and return uses its continuation.
* Lines 465–616. The left and right rules use indexed inversion and
  trace composition respectively. Both `TStepI` simulation rules use
  `steps_impl_elim_n`, `oS_maybe_orb` and `oS_maybe_mono`. The
  `TStepS` rules match a visible event or preserve the pending trace
  on silence. See `product.v` lines 350–373 for the two classes and
  `dimsum_examples/rec.v` lines 2073–2109 for specialized instances.
* Lines 618–681. `tsim_mirror` remembers a pair of images of the same
  state. `tsim_mirror_s` handles a silent transition. See
  `dimsum_examples/coroutine.v` lines 601, 668 and 728.
  [Tests](DimSumTest/ProofTechniques.lean) exercise coinduction, strict
  refinement, progress at zero, specialized and fallback instances,
  and `tsim_mirror` on a wrapped component.
* Lines 684–797. `trefines_implies_trefines` constructs the intermediate
  trace with `forall_to_ex1` and both choice lemmas. Its generalization
  `trefines1_implies_trefines2` transports silent prefixes by simple
  trace induction, then uses `forall_to_ex2` and the corresponding
  choice construction. The common suffix proof in the silent and
  visible cases is local to the step case. See `filter.v` line 119.
  `About forall_to_ex1` and `About forall_to_ex2` show that Rocq
  infers `Type` for the range of `P2` at lines 686 and 723 and
  `R` at 723. The trace proofs instantiate each with predicates.
  Independent `Sort` parameters also admit data as in the paired
  [Rocq](review/Clients.v) and [Lean](review/Clients.lean) clients.

### Encoding differences

* **Lean idiom (2), lines 9–40, 142–158 and 270–275.** The type
  indexing `tall` contains `Option EV × (m.m_state → Prop)`. Its
  level forces the event universe to fit in the state universe. Lean
  expresses this by `max s e` for the state level at the characteristic
  trace and its consumers. The equality case may need explicit levels,
  as in the `sim_trefines.{1,1}` test. The other rules do not require
  this extra constraint.
* **Lean idiom (2), lines 89–103.** A literal nested `Exists` over
  the constructor's local variables fails Lean's nested-inductive
  parameter check. `wp.Response` and `wp.Next` in the mutual definition
  are the two existential conjunctions. `Wp_step'` packages the exact
  premise and `wp.unfold` proves equivalence with it by unpacking
  both witnesses. `wp_ind` matches `Check wp_ind.` after importing
  `dimsum.core.proof_techniques` in Rocq. It has no nested induction
  hypotheses. The generated Lean recursor additionally traverses the
  two auxiliaries. No ordinal or matching obligation changes.
* **Lean idiom (2), lines 165–170 and 257–264.** Lean's
  `coinductive` elaborator generates the greatest fixed point,
  the `sim_step` constructor, cases and a monotonicity proof.
  `sim.unfold` identifies the generated body with `simF`. `sim.coinduct` supplies the post-fixed relation principle
  used for the guarded Rocq proof.
* **Lean idiom (2), lines 395–405, 497–616 and 647–681.** `Trans`
  carries the transitivity hypotheses. `TStepI` and `TStepS`
  infer a postcondition with `outParam`. Each shorthand applies one
  theorem and reduces the instantiated postcondition with `dsimp only`.
  An already reduced postcondition is valid too. The
  [client](DimSumTest/ProofTechniques.lean) uses abstract steps
  and checks that a trace and a simulation take distinct rules.
  `tstep_i`, `tstep_s` and `tstep_both` apply the corresponding
  `tsim_tstep_*` lemma. `tstep_trace` applies `thas_trace_tstep_s`.
  The one-sided step judgments use `steps_impl_tstep_i` and
  `steps_spec_tstep_s` directly. For a different postcondition,
  supply the rule by name. [Steps.lean](review/Steps.lean)
  uses local steps and both generic rules on the same state.
  In `tsim_mirror` applications the two state maps are explicit,
  including which component of a nested link changes. `tstep_both`
  applies the two-sided simulation rule and `tsim_mirror_s` supplies
  the silent step. The visible step remains a separate case.

## dimsum/srefines.v

* Lines 7–32. `Event` keeps `Nb`, `Ub` and visible events distinct.
  `STraceEnd` requires both the empty list and `[Nb]`. `STraceStep`
  checks the empty list and the optional visible prefix, then
  prepends the prefix to every successor list. The alternative in
  the comment on lines 27–28 is inactive.
* Lines 34–64. Derivation induction gives `shas_trace_proper`.
  `shas_trace_mono` supplies the existential, disjunction and universal
  rules. See `filter_srefines.v` line 169 and `product_srefines.v`
  lines 258–264.
* Lines 66–93. `srefines_equiv_equiv` proves mutual inclusion from
  pointwise equivalence, used by `refinement_examples.v` line 483.
  `srefines_preserves_safe` applies the specification property after
  inclusion. [Tests](DimSumTest/SRefines.lean) distinguish a stopped
  module from a silent step with no successors at empty event type.

### Encoding differences

* **Lean idiom (2), lines 26–40 and 88–93.** `Option.toList` realizes
  std++'s `option_list`. The named Proper lemma and explicit preorder,
  reflexivity and transitivity instances follow the tree trace port.

## dimsum/filter.v

* Lines 7–24. `FilterStep` requires silence on a silent input. A
  visible input can map to any optional output admitted by the
  relation. `filter_vis_no_all` uses `cases` on the filter step
  and reduces a visible result to the input
  module's visible singleton rule.
* Lines 27–105. `trace_bind_mono` inducts on the subtrace derivation.
  `filtered_trace` branches universally over all admitted outputs.
  `tmod_filter_to_mod` chooses traces for the successors and uses the
  actual filtered step to select one branch. `tmod_to_mod_filter`
  constructs every branch instead. Both inductions keep the final
  state predicate. See `product.v` line 346 for the silent case.
* Lines 106–131. `filter_mod_trefines` composes the two translations
  around the original inclusion, as used by `map_mod_trefines` at
  `product.v` line 336. `mod_filter_trefines'` separately instantiates
  `trefines1_implies_trefines2` with two equality invariants.
  [Tests](DimSumTest/Filter.lean) cover erasure, relabelling, a blocked
  event and both refinement proofs.

### Encoding differences

* **Lean idiom (2), lines 48–112.** The output subtype can live
  below the choice universe. `filtered_trace` indexes `tall` by an
  explicit `ULift`, with the same branches via `up` and `down`.
  `tall_ulift_equiv` proves both inclusions where the unlifted
  expression is also well typed. As in `mod_to_trace` the state level
  is `max s e₂` here. The alternative proof at lines 115–131 needs
  no such bound and is tested with type-valued output events.
* **Lean idiom (2), lines 16–24.** `filter_trans` is reducible in
  instance search and `filter_mod` is an abbreviation. See the
  projection and fallback tests for `product.v` below.

## dimsum/product.v

* Lines 5–45. The product allows either component to step alone
  and both to emit together. The simultaneous step conjoins the
  two successor predicates. `product_vis_no_all` needs visible
  singleton witnesses from each component.
* Lines 48–174. The nine cases of `mod_product_rel` control which
  side chooses branches. `tmod_product_to_mods` uses `AxChoice1` for
  either unilateral step. On simultaneous emission it uses `AxChoice2`
  and places a universal choice over the other side's successors
  inside each existential. The universal derivation case uses
  `AxChoice` and projects the family to both sides.
* Lines 176–254. `mod_product_nil_l` and `mod_product_nil_r` induct
  on the silent derivation and select a branch by `subtrace_all_nil_inv`.
  `tmods_to_mod_product` inducts on the relation and composes silent
  prefixes with the corresponding step. `product_mod_trefines` uses
  both translations around the component inclusions.
* Lines 256–306. `product_mod_trefines'` instead applies `wp_complete`
  twice and `wp_implies_refines` once. Ordinal induction inverts each
  active component's `wp` premise. `wp_mono` weakens the inactive one.
  For a joint event both the preceding and following silent prefixes
  are lifted one component at a time.
* Lines 308–389. `map_trans` filters the product with a stateful
  mapper. `map_mod_trefines` uses `filter_mod_trefines` and the
  first product theorem. The implementation rule uses
  `steps_impl_submodule`. The specification rule uses
  `steps_spec_has_trace_1`, `map_trans_nil` and an actual joint step.
  A false flag enables a silent step with no successors. See
  `seq_product.v` lines 358–391 and `link.v` lines 116–151.
  [Tests](DimSumTest/Product.lean) cover joint emission, both
  refinement proofs, erasure, failure and step-rule resolution.

### Encoding differences

* **Lean idiom (2), lines 1–3 and 325–329.** Lean requires a public
  import of `DimSum.Filter` to expose the reducing body of `map_trans`.
  This also makes the filter names available to clients.
  `Option.map` is universe-polymorphic in its input and output. The
  functor notation forces the two levels to coincide here.
* **Lean idiom (2), lines 29–45, 318–329 and 350–389.** Concrete
  state arguments must unify with `m.m_state` during class search.
  Without instance reducibility even `TStepI (product_trans m m) (x,x) _`
  and `TStepS (filter_trans m R) x _` fail for generic modules.
  Transition constructors expose the state for instance search.
  Module packages, `map_mod_fn` and `map_trans` are abbreviations so
  projections and inherited `VisNoAng` instances are visible. In
  `seq_map_vis_no_all` a regular definition of `map_mod_fn` prevented
  matching the mapper instance against the inductive `seq_map_filter`. The client tests
  exercise fallback and specialized rules separately. Kernel equations
  are unchanged.
* **Lean idiom (2), lines 257–264 and 331–379.** The second product
  proof requires both event types to fit the state universe, as in
  `wp_complete`. The first has no such bound. The mapped refinement
  uses a common state level for the mapper and the module that
  accommodates the output events, as required by `filtered_trace`.
  A smaller state carrier may need an explicit universe lift at a
  composition site. `map_trans_nil` and `map_trans_step_s` require
  just the mapper state to accommodate the output events. Both silent
  prefix lemmas `mod_product_nil_l` and `mod_product_nil_r` work with
  separate state levels. These generalizations allow `link_comm` to
  match the component rules with different linker state types.

## dimsum/state_transform.v

* Lines 4–32. `StateTransformWf` requires functionality into the old
  state and existence of a representative for every reachable
  successor. `mod_state_transform_vis_no_all` separately requires
  uniqueness in the reverse direction for visible successors.
* Lines 34–77. `mod_state_transform_nil` uses `thas_trace_nil_inv`
  and induction on the simple derivation. `state_transform_mod_trefines`
  uses `wp_complete` and `o_lt_ind` under `wp_implies_refines`.
  Functionality identifies the implementation state and existence
  supplies its successor. Only the implementation relation has a
  well-formedness premise. [Tests](DimSumTest/StateTransform.lean)
  instantiate the specification with a relation violating that premise.
* Lines 79–89. `state_transform_tstep_s` lifts a functional state
  projection through `steps_spec_has_trace_1` and
  `steps_spec_has_trace_elim`. See the state transform used in
  `seq_product.v` lines 358–391 and `link.v` lines 116–150.

### Encoding differences

* **Lean idiom (2), lines 9–19, 31–32 and 79–89.** The class inputs
  are ordinary Lean input parameters. The step rule uses priority
  800 below ordinary specialized rules and above the generic fallback.
  As in `product.v`, the transition structure reduces during instance
  search and packaging the initial state is an abbreviation.

## dimsum/seq_product.v

* Lines 6–117. `seq_product_step` retains the idle side, transfer
  events and the requirement to stay on the same side on silent
  steps. `seq_product_rel` has the nine source constructors including
  both projection choices. `seq_product_rel_mono` weakens the combined
  trace by induction on this relation.
* Lines 119–240. `seq_product_to_mods` uses `vis_no_all` at visible
  events. For silent steps `AxChoice1` selects projection pairs for
  each possible successor, with `tex` on the stepping side and `tall`
  on the other. `mods_to_seq_product` inducts on the relation, using
  `seq_product_nil_l` and `seq_product_nil_r` to transport the silent
  prefixes from trace inversion. `seq_product_mod_trefines` decomposes,
  refines and recombines. See `link.v` lines 144–153.
* Lines 242–315. The six rules cover idle transitions and lifting
  component steps on each side. The implementation chooses universally
  over destinations. The specification chooses existentially.
* Lines 318–393. `seq_map_filter` controls the program and filter,
  including both reception states. `seq_map_trans_transform_wf` and
  `seq_map_vis_no_all` invert the nested steps. `seq_map_mod_trefines`
  uses `state_transform_mod_trefines`, `map_mod_trefines` and
  `seq_product_mod_trefines`. See `prepost.v` lines 242–256.
  Lines 395–417 are commented out.
* Lines 420–560. All four implementation rules use
  `steps_impl_submodule`. `map_seq_left_inv` and `map_seq_right_inv`
  factor the repeated inversion of the mapped product steps. They
  follow directly from the filter, product and sequential step
  constructors. The four specification rules compose the state
  transformation, mapper and sequential step rules. The
  [client](DimSumTest/SeqProduct.lean) checks hidden transfers,
  external emission and the refinement theorem at state level 1.

### Encoding differences

* **Lean idiom (2), lines 1–3, 47–60 and 348–385.** Public Lean
  signatures and transparent bodies refer to `Product` and
  `StateTransform`, so Lean reexports them. Rocq imports both
  privately. As in `product.v`, the transition structures reduce for
  instance search. `seq_map_state_trans` is an abbreviation following
  the source reduction directive.
* **Lean idiom (2), lines 318–393 and 497–560.** `SeqMapCase` can live
  at the joint level of both event and both state types. The mapper
  needs a state at the level of the sequential product for the mapped
  refinement law. That law uses a common level containing both event
  types. The step rules allow each component its own level. Requiring
  a shared `max s e₁ e₂` for these rules left `s` undetermined in the
  `prepost.v` specification steps on lines 297–331. The control state
  includes the output event level so that `map_trans_step_s` still
  applies. The mixed-level client emits `Type` from a filter in
  `Type 1` with a program state in `Type`.
* **Lean idiom (2), lines 420–560.** Priority 960 puts the eight
  specialized instances above the generic rules. In the specification
  proofs, search on a projection of `seq_map_state_trans` selects the
  generic rule for the mapper. Passing `state_transform_tstep_s` and
  `map_trans_step_s` explicitly with the reduced tuple exposes the
  component to the same rule search as upstream.

## dimsum/io_mod.v

* Lines 9–70. `IOCase` infers the event type. Use `@IOCase EV`
  when providing it explicitly, as in `iris/sim.v` 1108.
  `io_mod_step` makes an unobservable choice of the
  incoming event outside the module. In the receiving and inside
  phases a silent step retains the phase. `io_mod_nil_recv` and
  `io_mod_nil_inside` induct on traces, using `subtrace_all_nil_inv`.
* Lines 75–157. The two outside rules quantify over the event with
  opposite polarities. `io_trans_step_Outside_i` (79–81) uses
  `steps_impl_tstep_i` with `tstep_i_generic` before
  `steps_impl_step_end` inverts the outside transition.
  Receive and inside rules lift implementation
  steps using `steps_impl_submodule` and specification steps using
  the silent prefix lemmas and `steps_spec_has_trace_elim`.
* Lines 160–261. `RespectfulIO` asks for refinement by the wrapped
  module. `io_proof_multi` uses `tsim_remember` with outside/inside
  invariants, `tstep_both` and the specification rules. `io_proof`
  discharges the multi-step premise with a single step. Both
  receive-only variants specialize the send predicate to the
  complement. See `link.v` line 744, `prepost.v` lines 952–977 and
  `sim_io_adequacy` in `iris/sim.v` line 1723. The
  [client](DimSumTest/IOMod.lean) checks an alternating module,
  a mismatched input and an input during the inside phase.

### Encoding differences

* **Lean idiom (2), lines 1–36 and 150–160.** Public signatures need
  `ProofTechniques`. The duplicate source instance name is qualified
  as `IOMod.seq_product_vis_no_all`. The transition and packaging
  conventions and priority 960 are as in `seq_product.v`.
  `RespectfulIO` and the four simulation theorems require the event
  type to fit the state level because the wrapper stores an event and
  the two modules share a trace universe. The step rules are independent
  of that constraint.

## dimsum/link.v

* Lines 75–118. The active definition follows the commented-out
  definition on lines 12–73. `link_filter` routes an outgoing event
  externally only for a successful transfer to `none`. Internal
  delivery uses a hidden send and a hidden receive. `MLFNoneS` exposes
  the **result** event of the routing relation on an incoming step,
  including when `ok` is false. `link_state_trans` keeps the side of
  an undefined state and disables its mapper.
* Lines 119–153. `link_trans_transform_wf` and `link_vis_no_all`
  share `link_mapped_step`, which inverts the actual filter, product,
  mapper and sequential steps. The first proof starts from a represented
  state. In the second a visible step suffices to represent its successor.
  `link_mod_trefines` applies `state_transform_mod_trefines`,
  `map_mod_trefines` and `seq_product_mod_trefines`, with `VisNoAng`
  for both implementation components. `rec_link_trefines` in
  `dimsum_examples/rec.v` lines 2743–2753 specializes the theorem
  with the empty stack. `asm_link_trefines` in
  `dimsum_examples/asm.v` lines 382–392 starts at `none`.
* Lines 155–338. The running and receiving implementation rules on
  each side use `steps_impl_submodule` and the mapped-product
  inversions. The environment rule inverts the idle step directly.
  The specification rules compose the state, map and sequential
  instances as in `seq_product.v`. Both `link_trans_step_ub_s` and
  the negative decision in `link_trans_step_link_to_case_s` reach
  `state_transform_tstep_s` and `map_trans_ub_s` through `steps_spec_tstep_s`.
  A positive decision uses `steps_spec_end`.
* Lines 340–409. `LinkingFunctional` gives the partial routing function
  and its graph condition. See `asm_linking_det` in `asm.v` and
  `rec_linking_det` in `rec.v`. `link_comm` remembers the exchanged
  states and the side invariant. It mirrors both running and receiving
  components via `tsim_mirror` and handles incoming steps and failed
  routes separately. See `asm_link_comm` at `asm.v` line 539.
* Lines 411–740. The four linkers and three component sides determine
  both traversals. `la_wrap_R` leaves a linker untouched if its side
  stays the same. The four reverse-selection lemmas precede
  `link_assoc1`. Its remembered predicate `linkAssocInv` records all
  four control states, the three corresponding module states and the
  supplied invariant. The four `linkAssocFrom…` proofs cover lines
  601–639, 640–676, 677–715 and 716–739. Their repeated receiving
  subproofs are `linkAssocRecvLeft`, `linkAssocRecvMiddle` and
  `linkAssocRecvRight`, each using `tsim_mirror` and `o_lt_impl_le`.
  The left-to-right case uses `vis_no_all` on the first module to
  identify the successor across a hidden step. The theorem keeps all
  three visible-choice premises. See `asm_link_assoc1` at `asm.v`
  lines 558–565.
* Lines 743–771. `link_mod_respectfulIO` applies `io_proof_recv`
  under `tsim_implies_trefines`. `link_io_step` inverts both cases
  with `MLFRun none` as the waiting condition. The
  [client](DimSumTest/Link.lean) checks a request whose payload changes
  in routing, hidden delivery to the other module, an external reply,
  a rejected transfer, arbitrary traces at undefined behavior, a
  conditional destination and mixed state levels.

### Encoding differences

* **Lean idiom (2), lines 1–2, 75–153 and 320–345.** The signatures
  and reducing bodies require the public imports. `LinkRel` abbreviates
  the section's relation type. `LinkCase` has a state universe parameter,
  as for `SeqMapCase`. The control type can therefore bring the mapper
  to the component state universe even for the small routing states
  used by Rec and Asm. `link_trans` and `link_state_trans` follow the
  reducibility conventions of `seq_product.v`. `linkFunctionalRel`
  exposes the relation argument explicitly as directed by `Arguments`.
* **Lean idiom (2), lines 144–153, 234–338 and 348–740.** Refinement
  uses a common state level containing the event and linker types,
  including both linker types for `link_comm`. The operational rules
  allow separate levels. Previously a common level of the form
  `max s e t` left a universe constraint unsolved in `link_comm` when
  the second linker's state contributed another level. The silent
  product and sequential lemmas can lift `tnil` at the destination
  level directly by their original induction. The link rules become
  instances after both undefined-behavior proofs, with priorities
  980 and 970 as ordered at 323–338. If the first rule is registered
  immediately, the second proof uses it before the upstream hint
  exists. Both proofs give search the reduced pair for `map_trans_ub_s`
  locally. Otherwise search at `link_state_trans` selects the generic
  fallback with an existential event.
* **Lean idiom (2), lines 744–771.** `link_init_respectfulIO` registers
  the same proof on the expanded initial state at lower priority.
  Otherwise `inferInstance` succeeds on variable modules but reports
  no instances after reducing the projections of `alternating` in
  the client. No premise on the components is needed.

## dimsum/lrefines.v

* Lines 45–70. `lhas_trace` appends zero or one events before a common
  suffix at every successor. `LTraceStep` retains the equality with the
  resulting list as a premise. `lrefines` compares finite words from
  the initial states. See `mod12_ang_lrefines_mod3'` in
  `refinement_examples.v` line 346 and the projections in
  `refines_meta.v` lines 325–391. The [client](DimSumTest/LRefines.lean)
  checks a silent delay followed by a visible step and inclusion from
  a stopped implementation. The Lean helper `lhas_trace_cons_iff`
  inverts a nonempty trace without committing to the first event
  being visible. The [assembly client](DimSumTest/Examples/Compiler/Behavior.lean)
  uses it to identify the only possible return.

### Encoding differences

* **Lean idiom (2), lines 1 and 45–70.** Public signatures require
  `Module`. `Option.toList` is the zero-or-one-element list.
  `lrefines_preorder` uses the relation-specific preorder and the
  `Std.Refl` and `Trans` conventions of `srefines.v`.

## dimsum/dem_module.v

* Lines 6–71. `DemModTrans` has individual successors and a distinct
  undefined-state predicate. `DTraceUb` accepts every suffix. The
  monotonicity proof inducts over the trace, followed by the end and
  step rules.
* Lines 73–148. `dem_has_trace_trans` inducts on the first trace.
  `dem_has_trace_inv` yields a final state satisfying the postcondition
  or undefined behavior. `dem_has_trace_app_inv` inducts on the prefix
  and uses the separate `DUb` and `DVis` inversions. The trailing
  undefined-event lemma uses this split, composition and elimination
  of the empty suffix. See `dem_has_trace_shas_trace` in
  `refines_meta.v` lines 297–306.
* Lines 150–199. `dem_ub_step` embeds each ordinary step as a singleton
  and undefined behavior as a silent step with no successors.
  `dem_refines` is inclusion from the initial states and preserves
  `dem_safe`. See the two directions relating the embedded modules to
  `srefines` in `refines_meta.v` lines 308–321. The
  [client](DimSumTest/DemModule.lean) checks both coercions, arbitrary
  suffixes and recovery of an empty postcondition.

### Encoding differences

* **Lean idiom (2), lines 34–48 and 158–199.** The `Proper` proof
  exposes both equalities and pointwise implication. Lean `Coe`
  instances use transparent abbreviations so the embedded states
  retain their original types. `DimSum.Stdpp` supplies `SqSubsetEq`
  and `⊑` from std++ `base.v` lines 1499–1509. The source preorder
  has the same encoding as `lrefines_preorder`.

## dimsum/refinement_examples.v

* Lines 7–243. The eight small modules retain the original natural
  states, labels and successor predicates, including the empty predicate
  for undefined behavior. Set characterizations invert `shas_trace` and
  construct the finite derivations. Inverting the step and applying
  the continuation to the singleton successor give the first four
  characterizations with a visible step. The witness carries the
  module's `m_state` type into the indexed elimination even when
  it is definitionally a natural number. `mod1_ttraces` selects the two
  branches of `tall Bool` using tree inversion and reconstructs them
  with `thas_trace_all`.
* Lines 245–362. The positive inclusions replay steps by inversion.
  `mod12_ang_not_srefines_mod3'` uses the five-list predicate with
  the two set characterizations. `mod12_ang_lrefines_mod3'` inverts
  both successors to rule out a common nonempty word. No theorem
  comes from `mod2_srefines_mod1`, aborted on line 319. A separate
  [test](DimSumTest/RefinementExamples.lean) refutes that inclusion.
* Lines 364–515. `mod_ang_comm1` makes its angelic choice after the
  first visible event and `mod_ang_comm2` before it. Both set
  characterizations feed `srefines_equiv_equiv`. The tree witness
  against refinement from the second module to the first is
  `tex Bool` choosing between 1 followed by 2 and 1 followed by 3.
  The second module makes the choice silently and picks a matching
  branch for each successor. The first must pick the branch before
  event 1. `thas_trace_ex_inv`, `thas_trace_nil_inv` and two uses
  of `thas_trace_cons_inv` leave one incompatible successor in each
  case. The local `pre` proof shares the prefix inversions.
  See `refines_meta.v` lines 181–186 and 350–355.

### Encoding differences

* **Lean idiom (2), lines 1–3 and the transition packages at 15–16
  through 397–398.** Public signatures mention `SRefines`, `TRefines`
  and `LRefines`. Transition packages use abbreviations because
  instance search cannot synthesize `OfNat mod1_trans.m_state 0` on
  the unreduced projection, even with instance reducibility alone.

## dimsum/refines_meta.v

* Lines 7–186. `thas_trace_rel` has the three source constructors.
  Monotonicity and the nil, cons and universal inversions feed
  `shas_trace_thas_trace`. The forward proof selects a tree for
  each successor by `AxChoice1` and combines them by `tex`. The
  converse inducts over tree derivations. `trefines_srefines`
  transfers the witness. `trace_to_set` is included, the attempted
  equivalence aborted on line 179 is excluded. `srefines_not_trefines`
  applies both commuting-choice results.
* Lines 188–321. `shas_trace_dem_has_trace` uses `dem_trace_to_set`
  and inverts the two possible embedded steps. `events_to_set`
  yields a canonical predicate. `dem_trace_to_set_inj` recovers
  equality or a prefix followed by `DUb`. In the visible case
  against the empty trace (283), `[Nb] = Vis a :: zs` is already
  impossible by constructor disjointness. The additional fact
  `events_to_set_nil` introduced before `naive_solver` is unnecessary
  there. `lhas_trace_shas_trace` uses it at 332. In the prefix case
  `dem_has_trace_shas_trace` uses `dem_has_trace_app_inv`,
  `dem_has_trace_ub_app_inv` and `dem_has_trace_trans`. The two
  characterizations give the two directions between `dem_refines`
  and `srefines`.
* Lines 323–391. `lhas_trace_shas_trace` uses a predicate included
  in `events_to_set` of the visible word. `lhas_trace_thas_trace`
  uses a tree below `list_to_trace`. Both prove the backwards
  direction by induction on the richer derivation. The two projections
  transfer witnesses independently. `lrefines_not_trefines` uses
  `lrefines_not_srefines` and `trefines_srefines`. The
  [client](DimSumTest/RefinesMeta.lean) checks a concrete failed
  converse and instantiates the comparisons at higher levels.

### Encoding differences

* **Lean idiom (2), lines 1–3, 181–186, 274–305 and 350–391.**
  Lean reexports modules needed in signatures. `List.IsPrefix`
  (`<+:`) stores the append equality with the extended prefix on the
  left. In each negated universal implication the event and state
  levels are 0, the levels of the actual natural-number witnesses.
  Lean has no cumulative promotion of these modules. The positive
  projections retain independent state and event universe parameters.

### Additional silent-loop client

[Silent.lean](DimSumTest/Silent.lean) checks a module whose only step is
a silent self-loop. `spin_refines` uses
`inv_implies_trefines` with the true invariant and an empty trace.
`spin_traces` inducts on the linear derivation. `spin_strict` uses
`trefines_lrefines` and the upstream `T1S0` step. The singleton
`PUnit` can live at the specification's state level. At level 0 it is
`Unit`. This client counts toward neither the upstream inventory nor
the correspondence claims for `refines_meta.v`.

## dimsum/satisfiable.v

* Lines 19–103. `satisfiable` asks for a valid resource at step zero.
  `satisfiable_proper` uses `uPred_holds_ne` and `satisfiable_valid`
  uses downward closure of validity. The pure, existential and binary
  rules use entailment or unpack the resource. Basic updates take the
  unit frame at zero. `satisfiable_init` feeds ownership to
  `satisfiable_bmono`. The two commented conjectures are omitted.
  In `prepost.v` lines 223–229 the filter tests a three-way split.
  Line 360 constructs its initial witness with `satisfiable_emp_valid`.
* Lines 139–261. Both entry rules use monotonicity, existential and
  separating elimination, and pure elimination. The update rule first
  uses `satisfiable_bupd_2`. `iSatStop` chooses the existential in
  `iSat_end`, splits, uses `iSatAccu`, then introduces the continuation
  hypothesis. See `rec_to_asm2.v` lines 1394–1407 and 1642–1655 for
  stopping, changing the predicate and clearing. The
  [client](DimSumTest/Satisfiable.lean) selects a premise when several
  are in scope, rejects a fact of the wrong type or resource algebra
  and checks update entry. Both spatial and intuitionistic hypotheses
  retain their names across a restart.

### Encoding differences

* (2) Lines 19–31. Iris-Lean bundles step validity into `ValidAt`.
  `satisfiable_iff_holds` proves both directions with the validity
  proof explicit. UPred OFE equivalence is Lean equality and rewriting
  by it uses congruence in place of a `Proper` dictionary. UCMRA order
  is inclusion. The signature uses natural indices as confirmed by
  `Check @satisfiable.` at the pin.
* (4) Lines 19–103 and 139–168. `prepost.v` lines 772–779 require
  `satisfiable` over `IResUR GF`. The pin's `Algebra/IProp.lean` lines
  76–88 give `UORA` and `IncOrd`. The wrapper client checks the failed
  synthesis of `UCMRA` and applies `satisfiable_sep_2` to `IProp`.
  `satisfiable` and its laws now take `UORA`, adding `IncOrd` for the
  two separating projections and the entry rules that use them.
  The original unital CMRAs supply these instances. The definition and
  proofs on those algebras are unchanged.
* (2) Lines 169–261. Rocq stores named environments as data and prints
  them with four display-only notations. Lean's `ProofMode.Hyps` stores
  the annotated separating tree in the entailment itself
  (`ProofMode/Expr.lean` lines 130–161 and 600–627). `sat_of_envs` wraps
  that tree, `tac_sat_accu` saves it and `tac_sat_start_proof` restores
  it under the standard proof-mode marker. This keeps names and both
  contexts. Ordinary `iaccu` would discard the intuitionistic context.
  Display uses the Iris-Lean printer. Entry and monotonicity take an
  explicit hypothesis. A bare `iSatStop` drops the saved proposition
  after extracting pure facts. `iSatStop h` binds it for reuse. Where
  a continuation needs to discard a saved premise, `clear h` identifies
  it directly.

## dimsum/iris/weak_embed.v

* Lines 8–102. `WeakEmbed` contains a map and a token.
  `BiWeakEmbedMixin` contains exactly the eight active laws and
  `BiWeakEmbed` packages both. In particular, neither validity reflection
  nor the converse of the persistence law is required. The token must
  be returned under a basic update. `BiWeakEmbedBUpd` supplies the law
  relating the source update to that operation. See `iris/sat.v`
  lines 334–350 and 487–530 for the intended instance.
* Lines 104–191. Monotonicity yields universal elimination and the
  reverse existential implication. The Boolean-indexed quantifier
  encodings of and and or use these laws. A pure fact is an existential
  over its proofs. `weak_embed_sep` gives the wand implication.
  The three homomorphisms preserve both operation and unit. Each
  big-operator proof applies the generic homomorphism law for its
  collection. The `pp_star` case of `prepost.v` lines 83–106 needs
  separation under an arbitrary weak embedding.
* Lines 195–341. The make classes simplify pure facts and `emp` and
  otherwise retain the embedding. Backtracking on the projection lets
  `frame_weak_embed` use the default on an arbitrary residual predicate.
  In the persistent case the source resource must be affine and
  persistent. `IntoWeakEmbed` transforms both contexts on modality
  introduction. `rec_to_asm2.v` lines 374–398 uses two embeddings
  simultaneously, destructing and framing embedded hypotheses.
* Lines 343–432. The two modal eliminations thread the token through
  an update or use `weak_embed_bupd_bupd` to enter one. The list and
  map proofs use `weak_embed_bupd_intro`, carry the token alongside the
  ordinary frame in `big_sepL_impl_bupd_frame` or `big_sepM_impl_bupd_frame`
  and apply `weak_embed_bupd_elim` at each element. See `iris/sat.v`
  lines 507–529 and 590–596, and `rec_to_asm2.v` lines 755–784.
* Lines 434–490. Identity uses `emp`. Composition pairs the outer image
  of the inner token with the outer token. The aborted composite update
  law is absent. [Clients](DimSumTest/Iris/WeakEmbed.lean) exercise
  the contexts, framing, higher-universe existentials, embedded lemmas,
  updates, identity and composition.

### Encoding differences

* (2) Lines 8–101. `⌈P @ᵂ W⌉` uses a distinct separator because Lean
  parses `P @ W` as application with an explicit argument. Named
  projections use `W.weak_embed` and `W.weak_embed_tok` when the carrier
  types are unknown. The projections retain the underlying record.
  Class search uses Lean transparency and `weak_embed_bupd` becomes
  irreducible at the end. Entailment rewriting uses `rw_mono_rule`.
  The higher-order existential law uses `sExists` elimination as in
  Iris-Lean's `BI/Embedding.lean`. `weak_embed_exist_1` derives the
  witness formulation for any sort via the range predicate, and
  `BiWeakEmbedMixin.exist_of_witness` proves the converse by indexing
  over a subtype. Composition uses the converse.
* (2) Lines 195–389. The pinned proof mode uses `CombineSepAs` without
  a progress flag (`ProofMode/Classes.lean` lines 345–352), obtains
  existential names from the pattern, and records input/output modes.
  As in Iris-Lean's `MakeEmbed`, the conclusion is an `outParam`.
  Use `make_weak_embed_default W P` to preserve the embedding
  even if the proof mode can simplify it. See
  [Modalities.v](review/Modalities.v) and [Modalities.lean](review/Modalities.lean).
  The `as_emp_valid_weak_embed` instance alone disables Lean's ordinary
  `synthInstance.checkSynthOrder`, as in `ProofMode/InstancesEmbedding.lean`
  lines 25–33. Otherwise Lean rejects the destination BI as an
  undetermined semi-output. Iris supplies it in `.in` mode. The client
  applies a source entailment to an embedded hypothesis with `iapply`.
  The proof-mode classes are public because they occur in the exported
  instance signatures. The proof-only import of `DimSum.Base` stays private.
* (4) Lines 22–490. `Iris/BI/BI.lean` fixes `Nat` for the step index.
  `Check @sat_mixin.` and `Check @sat_bupd.` in the pinned `iris/sat.v`
  show `natSI`. Arbitrary other indices cannot instantiate these BI
  laws. The embedding, mixin and transformation proofs allow independent
  carrier universes. The proof-mode adapter `modality_weak_embed` and
  its `FromModal` instance require a common level because
  `ProofMode.Modality.{u}` takes two `Type u` arguments. The client
  checks `imodintro` at a common level and its failure from `Type` to
  `Type 1`. The mismatch occurs in the translation of
  `dimsum_examples/iris/rec_to_asm.v` lines 53, 90, 124, 203 and 557.
  Here `sat γ` embeds `UPred rec_to_asmUR` in `IProp GF`, whose level
  is a parameter and reaches two in the linking proofs.
  `imodintro @ᵂ` applies the same `modality_weak_embed_mixin` across
  levels. Its `weakEmbedAction` traverses the pinned proof mode's
  `Hyps` tree and uses `IntoWeakEmbed` with the original persistent
  or spatial flag at each hypothesis. It fails if a hypothesis cannot
  be transformed. This is just the transformation action from
  `ProofMode/Tactics/ModIntro.lean`, lines 113–166. It adds no
  cross-level instance of Iris-Lean's single-level `FromModal`.
  The [client](DimSumTest/Iris/WeakEmbed.lean) also tests the opposite
  universe order, empty contexts and rejection of unrelated goals.
  Matching the goal and searching for `IntoWeakEmbed` each run at a
  fresh metavariable depth. This keeps a witness left by `iexists _`
  available to the client. Only new obligations from instance search
  become additional goals.

## dimsum/iris/sat.v

* Lines 11–51. `view_updateP` specializes the postcondition of
  `View.auth_one_op_frag_updateP` to the recombined view. The proof of
  that rule (`Algebra/View.lean` lines 868–890) eliminates the extra
  authority using exclusivity and retains the fragment frame. Both
  fragment projection lemmas are used by `sat_and_2`.
* Lines 53–140. `CoreCancelable` keeps the optional right operand and
  the partial core on both sides of the conclusion. The total and
  discrete laws recover the corresponding formulations. The two
  special cases are cancellability of `some x` and core identity.
  `core_cancelable_op` factors the cores, uses their inclusion in
  the core of the product and cancels twice.
* Lines 142–304. The product proof needs both cores present. The sum
  proof excludes invalid cases and the option proof handles a missing
  frame. `gmap_core_cancelable` applies the option rule pointwise via
  `Heap.get?_op` and `Heap.get?_core`. After the fractional agreement
  case, `view_core_cancelable` uses `View.ValidN.pair` for validity of
  both projections and applies total cancellation to each. The three
  aborted option and map-view instances are absent.
* Lines 306–474. `SatG` contains membership of the authoritative algebra.
  The token owns its full authority. A satisfiable predicate at a name
  has a witness at index zero, below the unit or owned as a fragment.
  `sat_ne` and `sat_mono` eliminate invalid witnesses using
  `sat_resource_valid`. `sat_and_2` splits both disjunctions and uses
  `iOwn_and_total` for two fragments. `sat_sep` splits the resource in
  one direction and combines permissions in the other.
  `sat_persistently_1` passes to the core.
* Lines 475–557. The reverse persistence law is aborted.
  `sat_mixin` assembles the preceding laws. `sat_bupd` obtains a unit
  fragment under the update when needed. Its `sat_update` uses
  `view_updateP` and `AuthViewRel.iff_inc` to extract the residual frame,
  runs the source update with both frames and reassembles the authority.
  Open allocation starts from the satisfying witness. Closed allocation
  starts from the unit and performs `Auth.auth_update_alloc` on opening.
* Lines 569–642. The switching rules move an entailment, a separated
  pair or an update across the embedding. `sat_close` uses the token
  and fragment to recover a frame `f`, returns the predicate owning
  `core m • f` and reopens via `core_cancelable_total` and
  `Auth.auth_update`. See `prepost.v` lines 773–838 for three closed
  allocations, reopening and closing, and `iris/combinators.v` lines
  486 and 551. [Clients](DimSumTest/Iris/Sat.lean) check both values of
  the Boolean in `sat_closed`, including closing and reopening at
  `Type 1`, and signature composition as in
  `dimsum_examples/r2a_bij_vertical2.v` line 643.

### Encoding differences

* (2) Lines 258–292. `GMap K A` in `DimSum.Stdpp` places the value
  argument last so Lean can infer the finite map constructor. The raw
  `Std.ExtTreeMap` ends in a comparator. This abbreviation leaves the
  algebra and lookups definitionally unchanged.
* (2) Lines 306–338. `DimSum.Iris.Adapter` represents the finite family
  in Rocq Iris `base_logic/lib/iprop.v` lines 43–48 and 88–89 by a list.
  The pin's `Algebra/IProp.lean` lines 23–49 uses a family over all
  natural numbers. `toBundled_get` proves lookup on every source index.
  Unused indices carry the trivial function algebra. `SubG` supplies
  the target indices and equalities of functors, including for either
  side of an append. `SatG.ofSubG` applies `ConstantG.direct`
  to the supplied `ElemG`, so at equal levels the representation
  uses ordinary ownership by reflexivity. The instance `«subG_satΣ»`
  is opaque, as in line 317. [Tests](DimSumTest/Iris/Sat.lean) check
  this distinction under full transparency.
  The opaque local seal `satI_aux` is a protected subtype value carrying
  the function and its equation. `satI` projects the function and
  `satI_unseal` projects the equation before specialization, as in
  lines 324–330. `DimSumTest.Iris.Sat` rejects definitional unfolding
  even with full transparency and uses `DimSum.satI_unseal` by name.
  `sat_closed` is transparent so that
  `imod` can specialize it directly.
* (2) Lines 324–474. `UPred` requires validity. `satI_def_of_extension`
  proves independence from any choice of raw truth values on invalid
  resources. The resource condition already entails validity at zero.
  `uPred_sep_holds` proves the exact split formulation at every index
  for a unital CMRA. It uses `OrdIncN.ordN_incN` and monotonicity to
  assign any extra frame to the right conjunct.
* (4) Lines 307–315. `constOF` in `Algebra/OFE.lean` line 2120 takes
  a carrier in `Type`. The test checks the failure with `Auth X` for
  `X : Type 1`. `IrisAdapter.constantRF` uses the same constant action
  and identity maps at the common resource and `IProp` level.
  `constantRF_small` proves equality of the bundled functors at level
  zero by reflexivity. The invariant and fancy-update soundness
  requirements are treated separately under `iris/sim.v`.
* (4) Lines 307–338, 340–474 and 539–641. A common level is too
  restrictive for the prepost handler in `iris/combinators.v` lines
  453–562. See `dimsum_examples/rec_to_asm2.v` lines 37–47 for the
  product of small resource algebras and
  `dimsum_examples/iris/echo/echo_asm_speclang.v` line 594 for its
  joint signature with `dimsumΣ`. The [stock test](DimSumTest/Iris/Stock.lean)
  rejects a direct constant functor for `Auth M` with `M : Type`
  at signature level two, then closes and reopens that resource
  using `satLiftΣ` alongside `dimsumΣ`. The Echo proof itself is
  a separate client.
* (4) [ConstantG](DimSum/Iris/Adapter/Constant.lean) packages an
  isomorphism of unital algebras with `ElemG` for the stored carrier.
  This is now the type of `SatG.sat_inG`. `satΣ` uses identity
  storage. `satLiftΣ` stores a constant function from a singleton
  to `Auth M`. [Tests](DimSumTest/Iris/Sat.lean) check both ownership
  equations by reflexivity. `store_updateP` and `store_update`
  transport arbitrary frames back and forth. The conjunction rule
  reads the common upper bound obtained by `iOwn_and_total` and
  reflects both inclusions at every index. The `constantOwn` laws
  apply the corresponding Iris-Lean `iOwn` lemmas. The original
  predicate type, authoritative and fragment elements, allocation,
  closing updates and the pinned dependency are unchanged.

## dimsum/prepost.v

* Lines 10–107. `pp_to_ex` uses conjunction and an existential.
  `pp_to_all` uses implication and a universal. Both prepend the
  permission at `pp_star`. Induction with the continuation generalized
  gives the two characterizations. The universal proof uses
  `pp_to_ex_exists` in the star case. The monotonicity rules and
  `pp_to_all_ex` use those characterizations. `pp_to_ex_bi_to_ex`
  extracts witnesses under an arbitrary weak embedding, with the
  opposite orientation of the two equalities. It uses `iinduction`
  on the prepost. The star case uses `pp_to_ex_mono` and frames
  through `weak_embed_sep` by `frame_weak_embed`.
* Lines 111–197. `Shrink` contains a carrier and both inverse laws.
  The product witness acts componentwise. `Shrink.refl` gives
  the identity witness explicitly at equal levels. It is outside
  global instance search. See `dimsum_examples/heapUR.v` lines 22–28
  and `rec_to_asm2.v` lines 43–44. `uPred_eq` gives extensionality.
  `uPred_expand_shrink` uses the inverse on resources and yields
  `uPred_shrink_inj`.
* Lines 199–257. Both event types of `PPCase` are implicit.
  `PPRecv1` carries an event of the second type, `PPRecv2` of
  the first. The [client](DimSumTest/Prepost.lean) checks this
  with `@PPCase` at different event types. The six constructors
  of `pp_filter_step` retain
  the asymmetry of the silent steps. Reception puts the existential
  choice inside the successor predicate. Sending takes witnesses
  and premises before choosing that predicate. The old resource is
  on the left of the receiving split and on the right of the sending
  split. `prepost_trans` is the sequential mapper.
  `prepost_mod_trefines` applies `seq_map_mod_trefines` with the
  filter starting outside. See `asm.v` line 525, `rec_to_asm2.v`
  line 1318 and `rec_heap_bij2.v` line 793.
* Lines 259–341. Six step instances compose the filter and mapper
  steps. `Recv1` on the implementation and `Inside` on the specification
  use `pp_to_ex_exists`. The dual cases apply `pp_to_all_ex`.
  `uPred_expand_shrink` recovers the old permission at the split.
* Lines 343–389. `prepost_id_l` first crosses both filters, then
  remembers the two equal program states, equal stored permissions
  with a witness, and the two alternatives for receiving or running.
  `tstep_both` handles the program steps. A visible output leads back
  through the filters. This proof does not require `VisNoAng`.
* Lines 393–624. `prepost_link` keeps the no-self-route condition,
  initial invariant and six directional obligations. In the two entry
  cases the input to `R₂` is existential and the output of `R₁`
  determines the incoming event. A failed `R₂` transfer to a component
  uses the undefined-state rule. Both outward routes require success
  on both sides. `prepostLinkInv` is the predicate on lines 487–509
  passed to `tsim_remember`. It remembers all three resource witnesses
  and separates idle, left and right control. The left reception case
  uses `tsim_mirror`, the right one uses `tstep_both`. Visible program
  steps use `vis_no_all` to reidentify the chosen successor. The
  routing arguments use `pp_to_all_forall_2` and both monotonicity laws.
  `rec_to_asm_combine` in `rec_to_asm2.v` lines 1355–1397 instantiates
  this with `rec_to_asm_combine_stacks`, two persistent function-table
  inclusions and register scrambling on the active side. It uses the
  permission equivalence at idle and equalities for the active resource.
* Lines 626–721. `mod_prepost_combine` remembers three permission
  witnesses and a common program state. At environment control the
  invariant accepts an initial replacement resource after the input
  split. The program case nests the two output conditions before the
  specification choice. Both running and pending reception are covered.
* Lines 724–841. `mod_prepost_combine_bi` allocates three closed names
  under `satisfiable_bmono` and instantiates `mod_prepost_combine` with
  satisfiability of the Iris invariant and the appropriate open and
  closed resources. Each of the four calls to `sat_close` follows
  `icombine` through `maybe_combine_sep_as_weak_embed`. The initial
  update opens all three and closes the combined one. The environment proof uses `pp_to_ex_bi_to_ex` twice
  and `sat_close` twice, saving and restoring the remaining context.
  The program proof reopens the two resources, extracts one prepost
  and closes the combined resource. See `r2a_bij_vertical2.v` lines
  642–660 and `rec_heap_bij_vertical2.v` line 629.
* Lines 843–947. `mod_prepost_impl` uses a shared control state and two
  shrinking witnesses. `mod_prepost_impl_prop` specializes its invariant
  to allow the initial resource change on entry. `iSatMonoBupd` applies
  the supplied wand to that split. See `rec_to_asm2.v` line 1560,
  `rec_heap_bij.v` line 1586 and `rec_heap_bij2.v` line 871.
* Lines 949–979. `prepost_mod_respectfulIO` uses `io_proof_recv`.
  `prepost_io_step` inverts the state transform, mapped product,
  sequential product and filter. In particular `pp_to_ex_exists`
  excludes a return to the outside state on the silent receive step.
  [Clients](DimSumTest/Prepost.lean) check both interpretations, a
  resource strictly above its small carrier, concrete and abstract
  initial states, a three-route link and composition through the Iris
  rule with three names.

### Encoding differences

* (2) Lines 1–4, 16–38, 199–257. Public signatures and exposed
  definitions need the link and Iris imports. `Link` already
  reexports `IOMod`. `Prepost` has an
  independent universe for `pp_quant`. As in the source each tree
  chooses one level for its quantifier domains. `PPCase` can occupy
  the ambient state level. Wrapper comparisons instantiate a common
  state level containing the participating event, state and witness
  levels. This implements the Rocq universe constraints with Lean
  maxima. Products in the states are explicitly left-associated.
* (2) Lines 148–197. The small predicate retains a raw function and
  the indexed inclusion law. Iris-Lean's `UPred` is defined just on
  valid resources. `uPred_holds` extends it to a raw resource at `n`
  by checking each valid index at most `n`. Checking validity only at
  `n` would leave the drop from an invalid to a valid index unjustified.
  `uPred_holds_valid` proves correspondence at every valid index.
  The client applies `satI_def_of_extension` to this function. A
  shrink after expansion can normalize values at invalid indices.
  The required expansion after shrinking is equality. `UPred.ext`
  uses proof irrelevance for monotonicity and the outer function
  uses dependent `funext` because `ValidAt` depends on the index.
* (2) Lines 259–388 and 950–979. `prepost_trans` is an abbreviation
  and `io_event` reduces during instance search. Without both,
  `prepost_id_l` at the nested `SMProgRecv (Incoming, _)` selected
  `tstep_i_generic` instead of `seq_map_trans_step_prog_recv_i`.
  The six wrapper instances have priority 980, ahead of the mapper.
  `prepost_init_respectfulIO` reuses the same instance proof when
  projections already reduced the input module to a pair.
* (4) Lines 724–841. All three algebras use the common level of the
  ghost signature as in `iris/sat.v`. The generic combination and
  implementation laws allow independent carrier levels. See the
  `satisfiable.v` entry for `IResUR` and the actual class requirements.

## dimsum/nb_mod.v

* Lines 3–16. `nb_trans_has_trace` uses `thas_trace_cons_inv` and
  `thas_trace_nil_inv`. A step contradicts `nb_step`, so the option
  must be empty and the sole state must satisfy the postcondition.
  See `iris/expr.v` line 5 for the import. The direct use in
  `iris/language.v` lines 30–42 is outside the active inventory.
  [Checks](DimSumTest/NBMod.lean) cover both options.

### Encoding differences

* (2) Lines 3–5. `PUnit` gives a one-element type at the state
  universe, including `Unit` at the lowest level. The test of the
  nonempty option uses a state one level higher.

## dimsum/iris/mono_ord.v

* Lines 10–109. `OrdinalMax` adds a fresh greatest element. The
  minimum order, congruence and semilattice laws reduce to the
  corresponding laws on `Ordinal`. `ord_max_lt_mono` transports
  strict decrease across both bounds. `ord_max_lt_ind` first
  eliminates the maximum, then applies `o_lt_ind` to a tree.
  See `iris/ord_later.v` lines 197–258 for both uses.
* Lines 111–186. `min_ord_included` takes the frame apart and
  uses `ord_max_min_le_l` in one direction. The other uses the
  smaller ordinal itself as frame and `ord_max_min_r`. The corollary
  `min_ord_included_mk` transports this through `min_ord_car_MinOrd`.
  `min_ord_local_update` uses `LocalUpdate.discrete` and splits on
  the optional frame. With a frame, the old equality and
  `ord_max_min_le_r` put the new bound below that frame. Then
  `ord_max_min_l` and `ord_max_min_le_l` give both inclusions.
  Both zero absorption instances and idempotence use `min_ord_op_min`
  and the respective minimum law on representatives.
  `min_ord_left_absorb`, `min_ord_right_absorb` and `min_ord_idemp`
  carry the generated names `LeftAbsorb_instance_0`,
  `RightAbsorb_instance_0` and `IdemP_instance_0`.
* Lines 188–285. `mono_ord_auth` includes its own fragment.
  `mono_ord_auth_frac_op_valid` groups the authorities, projects their
  validity and obtains agreement, then recombines the fractions using
  idempotence. `mono_ord_both_frac_valid` uses discrete validity on
  the combined fragments. `mono_ord_update` applies `auth_update`
  to the local update. See `iris/ord_later.v` lines 171–194 and
  267–282 for allocation, projection, update and elimination.
  [Checks](DimSumTest/Iris/MonoOrd.lean) cover different trees with
  the same bound, fractional agreement, full exclusivity, update
  from the maximum and both proof-mode directions.

### Encoding differences

* (2, 4) Lines 111–132. Rocq's discrete OFE uses setoid equivalence.
  Iris-Lean's `OFE.eq_dist'` requires equality at all distances.
  A singleton choice of zero and the zero constructor are distinct
  trees but mutually included. The carrier `min_ord` is the quotient
  by mutual inclusion.
  `MinOrd_eq_iff` proves exactly the identification and `MinOrd_car`
  the section law. `min_ord_car_MinOrd` gives equivalence on raw trees
  where the Rocq projection computes to its argument. The operation
  descends by congruence, with `min_ord_op_min` still by reflexivity.
  No downstream source projects the carrier. The tree type, order and
  strict induction remain unquotiented.
* (2) Lines 121–157. The five local instances provide the unit,
  validity, indexed validity, partial core and operation. Iris-Lean's
  `HasOp` requires associativity and commutativity already at the
  operation. `MonoOrd.minOrdAssoc` and `MonoOrd.minOrdComm`
  supply them both there and in `min_ord_ra_mixin`. `TotalRAMixin`
  collects exactly the six proof arguments of `CMRA.ofDiscreteTotal`,
  the pinned `ra_total_mixin` (`Algebra/CMRA.lean` 4018–4033).
  This keeps the proof opaque as in Rocq. An opaque `CMRA` would
  also hide the operations and block `min_ord_cmra_discrete`.
  `min_ordR` and `min_ordUR` name the carrier. The associated
  `CMRA` and `UCMRA` instances supply the structures. The former
  takes the fields of `min_ord_ra_mixin` with the identity core.
  `min_ord_ucmra_mixin` proves
  the three `Unital` laws separately. `UORA.ofUCMRAData` pairs these
  with `min_ord_unit_instance`. [Tests](DimSumTest/Iris/MonoOrd.lean)
  recover all five local operations by reflexivity for any `SIdx SI`.
* (4) Lines 159–186 and 191–285. The pinned `Algebra/LocalUpdates.lean`
  and `Algebra/Auth.lean` set `local stepindex Nat`. The local update,
  the authority and its laws therefore use that index. All uses in
  `ord_later.v` have this index. Choices remain state-sized.
  `min_ord_is_op` scopes `synthInstance.checkSynthOrder false` to
  one declaration as in `Iris/Algebra/Numbers.lean`. Lean otherwise
  rejects its semi-output parameters before IPM selects a direction.
  `mono_ord_auth` and `mono_ord_ub` are ordinary definitions with
  explicit unfolding for instance search.

## dimsum/iris/ord_later.v

* Lines 79–133. `OrdLaterPreG` supplies the resource, `OrdLaterGS`
  adds its name. Four opaque witnesses pair the sealed operations
  with their unsealing equations. `▷ₒ P` asks for the top fragment,
  gives an upper bound and consumes a new fragment under a strictly
  smaller bound. In place of `unseal` at 126–131 each proof names
  the equations needed to expose its resources. In particular,
  `ord_later_proper` at 151–153 uses congruence for equality.
  Lines 8–77 are a comment on possible alternatives.
* Lines 135–195. The ownership instances give timelessness and
  persistence. `ord_later_alloc` allocates a valid authority and
  packages the name. `ord_later_ctx_alloc` projects its fragment
  and weakens the bound, `ord_later_ctx_intro` uses the unit and
  `ord_later_update` applies the decreasing update. See `iris/sim.v`
  lines 828, 912 and 1081.
* Lines 196–265. Both `ord_later_sep` and `ord_later_and` use the
  minimum, fragment composition and strict-order transport. The
  latter first applies `and_parallel`, distributes the existentials
  and saves both persistent bounds. Both combine their two ownership
  assertions with `icombine` and rewrite `mono_ord_ub_op`.
  `ord_loeb` packages the top fragment existentially, then applies
  `iinduction` with `ord_max_lt_ind`, generalizing the bound.
  See `bi_loop_coind` at `iris/sim.v` line 232. Only the persistent variant splits a later of a conjunction
  of separate resources here.
* Lines 267–283. `ord_later_elim` keeps the authority, establishes
  the context, obtains the bound by validity and passes ownership to
  the supplied update. Rewriting `mono_ord_auth_ub_op` in just the
  new authority and splitting it by `iOwn_op` unlocks the continuation.
  See the target elimination in `iris/sim.v` line 911.
* Lines 285–330. `elim_modal_ord_later` and `from_modal_ord_later`
  support elimination and introduction in IPM. The transformation
  strips one ordinal later when present and otherwise introduces it.
  [Checks](DimSumTest/Iris/OrdLater.lean) exercise both environments,
  elimination, signature inclusion in universe two and an allocation
  followed by a strict decrease from a successor with arbitrary tree.

### Encoding differences

* (4) Lines 79–100. The guard in the test rejects `constOF mono_ordR`
  at the level of a state in `Type 1`. The same `constantRF` adapter as
  in `iris/sat.v` supports it without changing the pinned package.
  With states in `Type s` the signature is at `s+1`, independent of
  the natural Iris step index. See the [ordinal later client](DimSumTest/Iris/OrdLater.lean).
* (2) Lines 135–150 and 285–330. Nonexpansiveness quantifies over
  the index in the instance. The equivalence law uses equality.
  As in `iris/weak_embed.v` the mixin also proves the conjunction
  law even though Iris-Lean's `Modality` omits that field.
  The paired modalities clients select the default `MaybeIntoOrdLater`
  rule explicitly at `▷ₒ P` and the simplifying instance producing `P`.

## dimsum/iris/sim.v

* Lines 10–47. `curly_lambda1` through `curly_lambda5` are transparent
  dependent identities. The scoped `({{ x y, v }})` binder syntax
  selects by arity. See the two-argument uses at lines 791 and 800,
  the seven `bi_loop` bodies in `iris/echo/echo_progs.v` at 333,
  605, 647, 717, 775, 868 and 934, and `iris/buffer.v` at 158
  and 353. The buffered Echo proof reduces `curly_lambda2` after
  separating the read and write lists.
* Lines 60–135. `MStateVarType` stores a type **and** a value. A
  single `MStateG` supplies the ghost algebra. Half ownership fixes
  the state, full ownership existentially hides it. Agreement applies
  dependent constructor injectivity followed by `eq_of_heq`. Merging
  uses agreement and fraction addition. Splitting requires a full
  update before getting the new halves. See lines 1123–1126 for
  the four allocations, 1190 for splitting and 1224 for merging.
  `accessible` includes the update back to the original predicate
  for any new state.
* Lines 137–237. `bi_loop_pre` existentially selects a predicate below
  the candidate and applies the body to it. This supplies monotonicity
  with **no** monotonicity requirement on the body. `bi_loop_eq` uses
  `least_fixpoint_unfold`. `bi_loop_strong_ind` uses `least_fixpoint_ind`,
  `bi_loop_ind` drops the recursive fact and `bi_loop_ind_fixed`
  quantifies over bodies with a persistent implication to the chosen
  one. `bi_loop_coind` uses `ord_loeb`, `bi_loop_eq` and `bi_loop_unfold`.
* Lines 239–276. `DimsumPreG` and `DimsumGS` combine the three
  signatures. `dimsumΣ` puts ordinal ownership first, then the four
  invariant resources, then the shared state variable. `▷ₒ? ts` adds
  ordinal later only on the target. See `sim_gen_raw_pre` at line 542
  and `sim_adequacy` at lines 1069–1103.
* [The combined client](DimSumTest/Iris/Sim.lean) instantiates
  `fupd_finally_soundness` with credits enabled, zero credits and
  the top mask. It frames one half of a state, spends a choice
  ordinal branching over the state type and proves that updating
  the other half under ordinal later is possible exactly when the
  values agree. Instantiating states with `Type` rules out replacing
  `Empty` by `Unit`. This exercises all six slots. The simulation
  adequacy proof has its own trace and handler obligations.

### Encoding differences

* (2) Lines 10–47, 140–180. The scoped binders use Lean function
  binders and reducible definitions. Rocq argument printing flags
  have no counterpart here. The fixed point uses `OFE.ofDiscrete`
  locally on the domain. Its public definition needs a public
  import of `Iris.BI.Lib.Fixpoint`. `bi_loop_pre_mono` uses BI
  implication, as checked with `Set Printing All` in Rocq.
* (4) Lines 60–128, 239–258 and 1069–1081. [Stock tests](DimSumTest/Iris/Stock.lean)
  reject the actual `MStateVarType` argument of `GhostVarF` and
  independently the signature argument of `InvGpreS` and
  `fupd_finally_soundness`. With states in `Type s`, both the
  state package and the ordinals inhabit `Type (s+1)`. The Iris
  step index is still `Nat`. Small `GhostVarF` bundles coincide
  by reflexivity. There is no per-module ghost algebra.
* (4) The adapters in [Iris/Adapter](DimSum/Iris/Adapter) isolate
  the Iris work from the translation. They adapt the corresponding
  `Instances/Lib` modules at `dd3afcc7`. `GhostVar` uses `constantRF`
  for fractional agreement.
  `WSat` and `LaterCredits` keep the invariant map and lift the
  two masks and authoritative credits pointwise over a singleton.
  `Singleton` proves reconstruction for all frames and preservation
  of distance, unit, core, operation, validity, order, inclusion and
  predicate updates. `disabled_alloc` uses the update equivalence.
  Both invariant allocation rules use `allocEntry` to obtain a fresh
  index and update the map with its freshness proof. The
  [client](DimSumTest/Iris/Sim.lean) `allocate_two` uses both rules
  in one namespace and keeps the second invariant open.
  `FUpd` reuses the world-satisfaction and credit proof, including
  the same final soundness argument. These modules use the separate
  `DimSum.IrisAdapter` namespace and scoped syntax. The three
  singleton slots also apply at level zero in this adapter. Explicit
  stock signatures for those slots are therefore different. The
  dependency and its existing clients are untouched.
* (2) Lines 65–75 and 239–258. `SubG.left` and `SubG.right` restrict
  arbitrary signature inclusions to either part of a concatenation.
  `SubG.get` provides a chosen `ElemG`. The projections determining
  ownership and fancy updates are instance-reducible as required by
  Iris-Lean. The Rocq opacity of `dimsum_invGS` is absent.

### Unary and binary simulation

* Lines 278–473. The paired connectives choose the left operator
  for `Tgt` and the right operator for `Src`. Their wand, choice
  and modality laws are used by `ts_step` and the expression rules.
* Lines 474–527. A target must handle every enabled step and can
  select a successor after the empty-mask update. A source chooses
  a step and must then handle every successor. `ts_step_wand_strong`
  passes through this update. The deterministic and demonic rules
  retain their step and successor hypotheses.
* Lines 530–649. `sim_gen_raw_pre` first updates at the empty mask.
  It can stop immediately or take a step under the side-dependent
  ordinal later, update again, and pass visible events to the
  continuation. Only a silent step recurs. The order of choices
  is unchanged, including the limitation noted at line 534.
  `sim_gen_raw_pre_mono` uses `ts_step_wand`. The least fixed point
  is over a state and a pointwise continuation. The induction rule
  drops the extra recursive fact using monotonicity. Both bind and
  strong wand generalize the continuation and eliminate the two
  modalities in the inductive step.
* Lines 651–739. `DSHandler` includes the module-state name, the
  function and, for a continuing handler, the obligation at `none`.
  The relation at distance `n` also requires equality of names.
  `DsHandler` translates the obligation on the lifted handler back
  to the raw judgment. `sim_gen_aux` seals the judgment with a
  protected unsealing equality, available as `DimSum.sim_gen_unseal`.
* Lines 740–871. `sim_gen_ind_weak` flips the predicate and applies
  raw induction. Bind and wand pass through the seal. `sim_gen_step`
  uses the raw stop law for a silent step that finishes immediately.
  `sim_gen_include` generalizes over handlers and inducts on the
  raw judgment to change the module along a state function. See the
  uses at `map_trans` and `seq_product_trans` in `iris/combinators.v`.
* Lines 874–964. `sim_tgt_elim` uses raw induction, `tnhas_trace_inv`
  and `thas_trace_under_tall`. It bounds the selected successor by
  `oChoice`, then spends the strict decrease using `ord_later_elim`
  and `ord_later_update`. Silent steps weaken the tail and recurse.
  Visible steps invoke the continuation and weaken the result.
  `sim_src_elim` builds the trace by raw induction. Silent steps
  handle all successors. The visible case uses `vis_no_all`.
* Lines 965–1067. `sim_pre` runs the target then the source and
  separates event equality from the next binary predicate. Its
  monotonicity applies the unary wand twice. `Hotpot.sim` is its
  least fixed point. `sim_ind` uses strong induction and monotonicity.
* Lines 1069–1102. `sim_adequacy` obtains an indexed target trace
  from `thas_trace_n`. It applies `fupd_finally_soundness` with
  credits enabled and zero credits, allocates the ordinal with
  `ord_later_alloc` and opens the simulation at the chosen mask.
  `sim_ind` passes each target trace and authoritative bound to
  `sim_tgt_elim`. `sim_src_elim` uses `VisNoAng` on the specification.
  Event equality lets the induction hypothesis supply the rest
  of that trace. The [one-step client](DimSumTest/Iris/Sim.lean)
  constructs the two simulations and uses this theorem at different
  state and event levels.

### Encoding differences

* (1) Lines 296–301. In `∀/∃{ts} (ts : tgt_src) y, F ts y`, Rocq
  captures the side argument of the second quantifier. It becomes
  `ts_all_ex ts (fun x => ts_all_ex x (fun y => F x y))`. Renaming
  the bound variable changes the proposition. The same issue affects
  `∃/∀`. See `inner_side`, `inner_ex_side` and the rejected
  `fixed_side` in [Notation.v](review/Notation.v). Lean's
  `withChoiceSide` binds the given side once outside the list, so
  both quantifiers use that side. The body still sees the bound
  variable. [The Lean client](review/Notation.lean) rejects the
  captured reading. The two binders of `ts_step` at 473–475 do
  not collide with the side.
* (2) Lines 278–649 and 965–1067. Scoped Lean syntax selects the
  indexed BI operations. `SimGenRaw.functional` and `Hotpot.functional`
  name the uncurried predicates for Iris-Lean's fixed point library.
  States have local discrete OFEs. Custom relatedness assumptions
  from Rocq `Proper` are explicit in `sim_gen_raw_pre_ne` and
  `sim_gen_ne`. The ordinary `NonExpansive` instances remain available.
  `Hotpot.sim` avoids a collision with the trace-level `sim`.
* (2) Lines 651–871 and 874–1102. `DSHandler` has an implicit
  signature. A bare handler binder needs `(GF := GF)` because
  `DimsumGS ?GF` cannot start instance search. Marking `GF` as
  an `outParam` loses the first of two local signatures on lookup.
  `DimSumTest.Iris.Sim` checks both lookups and both judgments in
  the same context. Distinct transitions can have the same state
  type, so `⇑{ts,m}` supplies the module when `⇑{ts}` cannot infer
  it. The final update uses the pinned Iris-Lean syntax `|={E|}=>`.

### I/O handlers and switching

* Lines 1104–1160. `sim_gen_sim_alloc_state` allocates four full
  variables in one signature. `sim_src_handler` uses `sim_srcP`,
  including the alternative to keep running after a silent step.
  Its continuation proof uses `sim_gen_bind` and the raw strong
  wand. Its eliminator threads target state and phase through the
  unary wand.
* Lines 1161–1242. `sim_tgtP` checks the direction or exact input
  against the current phase. `sim_tgtP_elim_weak` uses weak unary
  induction and unfolds the binary simulation. It excludes
  `IOOutside`, splits the event variable on stopping or observing
  an event, and recurses on silent steps of `IORecvS` and `IOInsideS`.
  The common `sim_srcP_match` uses bind and wand to spend the
  other event half. The target continuation merges event halves
  before applying the weak eliminator. `sim_tgt_handler_elim`
  uses that eliminator after a change of handler by wand.
* Lines 1244–1406. A suspension needs half a state and its resumption
  condition. The placeholder suspends the obligation itself.
  `switch_mod` takes one state half and a suspension for the other
  handler. Its modal elimination reverses the condition implication
  through `sim_suspended_mono`. Redirection supplies a third
  suspension. `switch_mod_elim` accepts the expanded obligation,
  used at `iris/expr.v` line 261.
* Lines 1408–1563. Same-handler silent switches use
  `ds_handler_continue`. Flattening a nested silent switch uses
  both switch and suspension elimination. The disabled rule at
  lines 1456–1463 is absent. `switch_recv` universally quantifies
  target events and separates equality, but fixes the source event.
  `switch_end` supplies the conclusion of the two wand instances.
* Lines 1565–1684. The four `Γ` predicates describe the phase and
  event halves. Target switches merge and split the phase or pass
  it through unchanged. Source switches merge event halves and
  use the phase to re-enter the target handler. The output case
  first unfolds the binary simulation and handles `IOOutsideS`,
  giving the environment its choice of the next input.
  `sim_tgt_switch_in_continue` constructs a switch back to the
  source using both handler eliminators.
* Lines 1686–1735. `sim_io_intro` allocates all four names and
  consumes the initial outside step. Splitting the source state and
  phase supplies the first target obligation and the initial source
  suspension. `sim_io_adequacy'` applies `sim_adequacy` to the I/O
  wrapper. `sim_io_adequacy` composes the implementation's
  `RespectfulIO` proof with this result. Both require `VisNoAng`
  on the specification.
* The [input client](DimSumTest/Iris/Sim.lean) proves `RespectfulIO`
  by `io_proof_recv`, then uses `sim_io_intro`, both input switches
  and `sim_io_adequacy`. Its target admits **both** Boolean inputs.
  Equality from `sim_tgt_switch_in` selects the source step. In
  `dimsum_examples/iris/echo/echo_rec_speclang.v` see lines
  24, 39, 45, 66, 69, 146 and 505 for the corresponding initialization,
  switches, continuation pattern and adequacy with a larger signature.

### Encoding differences

* (2) Lines 1104–1126 and 1569–1579. Lean universes are
  noncumulative. The state variable stores values at one level,
  while the event and `IOCase` can be smaller. `SimMNames` uses
  `ULift` on those two payloads. Local `⤳↑` inserts `ULift.up`.
  The projections are inverse by constructor reduction and eta.
  Agreement uses `ULift.up.inj`, including in the switches above.
  The input client has states in `Type 1` and events in `Type`.
  The two module state types share a universe containing the event
  level. The package exposes `IOMod` since `IOCase` and `io_trans`
  occur in public types and exposed definitions.
* (2) Lines 1693–1707. Rocq solves `Inhabited` on the state
  projections from the components. For example, `Print test_refines_spec.`
  in `dimsum.examples.iris.wrapper_test` shows `link_case_inhabited`,
  `seq_map_case_inhabited`, `pp_case_inhabited`, `uPred_small_inhabited`
  and the Rec, wrapper, Asm and Spec state instances at the call on
  line 281. In Lean the instance index misses even
  `Inhabited rec_trans.m_state` with `rec_state_inhabited` in scope.
  Plain abbreviations would interfere with step search (see `asm.v`).
  Opening `DimSum.Hotpot` enables seven scoped projection instances,
  `rec_trans_inhabited`, `asm_trans_inhabited`, `spec_trans_inhabited`,
  `itree_trans_inhabited`, `link_trans_inhabited`,
  `seq_map_trans_inhabited` and `prepost_filter_trans_inhabited`.
  Each delegates to the original state or product instances.
  `iapply sim_io_intro` needs the module arguments before synthesis.
  In `dimsum_examples/iris/pseudo.v` line 770, a local `HeapState`
  instance applies stdpp's `empty_inhabited` convention to `heap_empty`.
  The [wrapper client](DimSumTest/Examples/Iris/WrapperTest.lean)
  checks the resulting projections by reduction, including `MLFUb`,
  `SMProg` and `TUb`. The actual simulation starts at `m_init`.
* (2) Lines 1246–1563 and 1734–1735. Handler relatedness is an
  explicit premise to `sim_suspended_ne` and `switch_mod_ne`.
  The modality and wand instances include the input/output modes
  of Iris-Lean's proof mode. Switch syntax parenthesizes compound
  events, e.g. `|~[(¿e) @ π ⤳ ψ]~> P`, since Lean parses `@` as
  explicit application. The five final opacity directives use
  `irreducible`. Explicit unfolding remains possible.

## dimsum/iris/expr.v

* Lines 10–27. `ModLang` has expressions, contexts, filling,
  composition, a transition system, the expression relation and
  state interpretation. `mfill_comp` is a two-way law about the
  relation. The transition projection is a coercion.
* Lines 29–117. `sim_gen_expr_pre` quantifies over related states
  and contexts. The first alternative returns a new expression
  silently with interpretation and postcondition. The second hands
  a half-state to a switch and requires a related expression, state
  interpretation, returned half and recursive judgment on resumption.
  Nonexpansiveness uses `sim_gen_ne` and `switch_mod_ne`. Monotonicity
  uses the unary wand and switch elimination. `sim_gen_expr` takes
  the least fixed point over the expression and postcondition.
* Lines 119–234. The rule section puts `ts` before the language,
  whereas the definition at 79–81 takes it after the language and
  `DimsumGS`. Strong induction keeps both the hypothesis and
  the original judgment. Ordinary induction drops the latter by
  monotonicity. Strong wand induction generalizes over the desired
  postcondition and uses `sim_gen_wand_strong`. Bind composes contexts
  in one direction before the unary bind and recovers the outer
  relation in the other direction on return or switching.
  `sim_gen_expr_bind0` has its own proof without an empty-context
  assumption. See `dimsum_examples/iris/rec.v` line 490,
  `wrapper_test.v` lines 233–252 and `buffer.v` line 448.
* Lines 236–265. `sim_gen_expr_elim` threads full state ownership.
  A silent return applies `sim_post`. The switch case splits the
  variable, applies `switch_mod_elim`, merges the returned halves
  and resumes at the agreed state. See `rec.v` lines 375 and 523.
* Lines 267–374. The ordinal context and update rules unfold into
  unary rules. Silent steps bind the next expression. General
  steps select the switch alternative. `sim_gen_expr_None` uses
  the stronger state-passing version and gives a proof mode rule
  for eliminating silent switches in expression goals. See
  `rec.v` lines 208–289 and `wrapper_test.v` lines 112–129.
* The [Lean clients](DimSumTest/Iris/Expr.lean) exercise that modal
  elimination and combine binding, stopping and elimination for
  noncommuting list-prefix contexts.

### Encoding differences

* (2) Lines 10–27, 45–54, 68–87 and 374. `CoeOut` determines the
  transition system from the language. Since several languages can
  share one system, concrete uses may supply `Λ` explicitly. The
  underlying expression OFE is locally discrete. The custom
  relatedness condition in `sim_gen_expr_pre_ne` is explicit.
  `SimGenExpr.functional` names the uncurried functional. Ordinary
  definitions are opaque to instance search by default. The final
  opacity directive uses `irreducible`.
* (2) Lines 89–117. `TGT` and `SRC` are scoped to `DimSum`. Use
  `open scoped DimSum.Hotpot` for `WP` to avoid taking over
  Iris-Lean's weakest precondition syntax. The two readings are
  distinguished by a handler versus a mask. Parenthesize compound
  expressions and handlers as in the pinned Iris-Lean notation.

## dimsum/iris/combinators.v

* Lines 48–110. `sim_mapP` relates a visible event through the
  mapper and preserves mapper state on silence. `sim_tgt_map` and
  `sim_src_map` use `sim_gen_include`. The former inverts filter and
  product steps. The latter chooses a joint visible step using
  `vis_no_all` and handles all successors of a silent step.
  `sim_src_map_ub` uses `ProductStepR` and `MapUbS`. Lines 6–19 and
  26–46 are comments.
* Lines 115–244. The left and right rules retain the inactive state
  through `sim_gen_include`. Visible steps choose the next side.
  Silent steps stay on the current side. The source requires
  `VisNoAng` of the active module. `sim_gen_seq_product_None` handles
  `SPNoneS` directly and retains the first visibility hypothesis.
* Lines 246–319. Both state transformation proofs generalize over
  the original handler, induct using `sim_gen_ind_weak` and quantify
  over related states. The target needs functionality to identify
  the initial state and existence to select a transformed successor.
  The source obtains a related state by inverting the successor
  predicate. Its separate lemma has no well-formedness premise.
* Lines 321–423. The filter, filter-receive, run and program-receive
  rules each use `sim_gen_state_transform`, `sim_gen_map`, the
  corresponding sequential product rule and `sim_gen_wand`.
  Inversion of `seq_map_filter` checks the routing on target steps.
  Source steps construct witnesses for the same relation. See the
  prepost filter at lines 462–562 and the link rules at 884–997.
  The [Lean test](DimSumTest/Iris/Combinators.lean) stops a filter
  through this chain.
* Lines 425–562. A separate state name stores the wrapped program.
  `sim_gen_prepost_Outside` handles the incoming communication.
  The target receive and source send rules pick witnesses through
  `pp_to_ex` and `sat_close`. The other two rules open the resource
  with `sat_closed`, including the flag that controls whether the
  original predicate is available. `prepost_reopen_split` packages
  the repeated separation and reordering under `weak_embed`.
* Lines 565–653. `prepost_runP` and `prepost_recvP` distinguish
  a running program from one about to receive. `prepost_handler`
  proves its silent continuation by the two sequential map rules.
  `prepost_runP_elim` includes both `Inside` proofs and also serves
  `sim_gen_prepost_handler_run`. The two handler rules split
  wrapper ownership, leaving the inactive program slot at its
  default. `sim_prepost_init` consumes `prepost_waiting`.
* Lines 655–799. The two waiting introductions open a switch,
  recover the exact wrapper state by agreement, then use the
  receive rule and suspend the program. The outgoing rules and
  `sim_prepost_None` recover the saved small predicate by
  `uPred_shrink_inj`. See the uses of `prepost_waiting_tgt_intro`
  at `dimsum_examples/iris/rec_to_asm.v` lines 468 and 510 and
  `sim_tgt_prepost_out` at 546 and 584. These consume the switch
  and the embedded heap, register and call resources. The Lean
  client `sourceIdentity` checks the opposite direction on
  `prepost_id` with a small resource and a `Type 1` program state.
* Lines 801–997. Each component gets a state name. `Γ_link_in`
  forgets the active side, while `Γ_link_recv` retains the side and
  message. The environment uses the inactive sequential product
  rule. The four run and receive proofs bind a continuation, then
  use state transformation, mapping, left or right sequential
  product and `sim_gen_wand`. They invert `link_filter` on target
  steps and construct it on source steps. Only an accepted transfer
  to the environment emits an outgoing event.
* Lines 999–1132. Each handler uses both its component's run and
  receive proofs in its continuation. The surrounding rules split
  the composite state and use the other component's half. The four
  introduction rules recover the stored mode and routing state by
  agreement. Both handlers become opaque here.
* Lines 1134–1349. `simpleLinking_filter_ts` selects a unique
  successful route using `linkFunctionalRel`. `link_waiting_intro`
  passes through five `ts_all_ex_wand` applications, switches twice,
  then dispatches to the suspended receiver. The silent rules
  switch back to a running handler. Each of the four final rules
  uses the functional filter and `ts_wand_star_wand`. The internal
  routes resume the other program. The external ones re-establish
  `link_waiting`. See the jump and syscall proofs in
  `dimsum_examples/iris/asm.v` lines 803–889 and the call and
  return proofs in `dimsum_examples/iris/rec.v` lines 745–930.
  The extra Lean clients `request`, `handoff` and `reply` reuse
  the routing relation of `DimSumTest.Link.twoPulses`.

### Encoding differences

* (2) Lines 48–55, 118–126 and 341–423. The unused starting state
  stays as an argument of `sim_mapP`. As in `SeqProduct` the tuples
  are explicitly left-associated. `seq_map_resume` uses the
  injectivity of `seq_map_state_trans` to collect the repeated
  tuple-equality simplifications in the four rules. `Prepost` and
  `Iris.Sim` make the other required public names available.
* (2) Lines 425–799. As for `sim_io_adequacy` the module state
  universe covers the event types. Here it also covers the wrapper
  state and shrunk carrier. The original resource and `pp_quant`
  argument can have separate levels. Explicit universe arguments
  inside the generic proofs disambiguate Lean's `max` equations.
  The filter theorems and `sim_prepost_init` spell out class
  arguments retained by Rocq section generalization even where
  unused, checked with `About` at the pin.
* (2) Lines 801–1349. The early component rules allow unequal state
  levels. The named handlers use one state level covering messages
  and routing state, so all three halves use the same packaged
  state algebra. `link_resume` and `link_bind_resume` collect the
  tuple projections. `link_run_resume` shares the case split on
  destination and success, including `ds_handler_continue` for
  a rejected target transfer to the environment. `[irreducible]`
  enforces the handler unfolding convention during elaboration.

## dimsum/filter_srefines.v

* Lines 7–144. The two `filter_example` characterizations invert
  `STraceStep`, `FilterStep` and the respective angelic communication
  steps, then rebuild both branches. The second allows independent
  choices of the first label. Choosing 4 before 2 and 5 before 3
  separates the two filtered modules with the seven lists at
  lines 134–136. The [Lean test](DimSumTest/FilterSRefines.lean)
  also uses `mod_ang_comm_sequiv` to check the unfiltered direction.
* Lines 147–176. `filter_trace_rel` preserves termination, allows
  erasure and relates `[Ub]` to any list. `mod_filter_to_mod` uses
  `shas_trace_mono` after inverting each filter step.
* Lines 178–237. `mod_to_mod_filter` gets the image of a visible
  event from its singleton trace. Functionality forces the same
  image for all extensions. `mod_filter_srefines` transports the
  predicate on lists through these two lemmas and `sref_subset`.

### Encoding differences

* (2) Lines 13–125. The local `state` notation ascribes the filtered
  state type to a numeral through the identity function. Without
  it Lean's dependent inversion on `shas_trace` fails to recognize
  the state index. The three private equivalences give the
  reductions of `test_filter` used after inversion.

## dimsum/product_srefines.v

* Lines 101–207. Both products use the same `filterR`, hiding
  synchronization on 10 and 11. `prod_mod1_srefines_prod_mod`
  starts with `ProductStepR`, then matches the two branches by
  `PMAS11` or `PMAS12` between joint steps. The
  [Lean client](DimSumTest/ProductSRefines.lean) applies this
  completed positive result to the list predicate at 213–214.
* Lines 209–332. `prod_mod1_not_refines_prod_mod'`,
  `mod_product_to_mod_1` and `mod_product_to_mods` abort at
  235, 265 and 331 respectively. They contribute no theorem.
  The declarations in `failed_product_proof_attempts` do count.
  `mod_product_rel1` has the two base constructors, and
  `mod_product_rel2` is empty. The apparent constructors after
  line 268 are comments.

### Encoding differences

* (2) Lines 7–236 and 241–332. Lean namespaces preserve the two
  Rocq module paths inside the source file. The reduction of
  `filterR` uses explicit unfolding in each step.

## dimsum/iris/biown.v

* Lines 8–26. `BiOwn` packages an ownership predicate and its
  validity, splitting, update, core persistence and congruence laws.
  `bi_own_own` uses named ghost ownership and obtains pure validity
  by discreteness. See `dimsum_examples/iris/rec_basic.v` lines
  38–46 for the named heap. `memUR.v` lines 18–52 use the operation
  abstractly. `rec_to_asm2.v` lines 49–76 provide ownership in a
  product logic. The [Lean tests](DimSumTest/Iris/BiOwn.lean)
  instantiate the record in `UPred` and `IProp`, check persistence
  and use both operation and update laws.

### Encoding differences

* (2) Lines 13–14. `bi_own_core` is an instance. `bi_own_proper`
  uses equality congruence since the pin uses equality for OFE
  equivalence.
* (4) Lines 19–26. `bi_own_own` uses the `ConstantG` adapter
  checked for `SatG`. For `ConstantG.direct` the test recovers
  the stock `iOwn` application by reflexivity. A smaller algebra
  in a larger signature uses the same singleton-function
  isomorphism as the satisfiability resource.

## dimsum/iris/iris.v

* Lines 1–4. Public imports of `Module`, `TRefines`, `Iris.Sat`,
  `Iris.Sim` and `Iris.Combinators`, as required by
  `dimsum_examples/iris/rec_basic.v` line 3. The entry point
  [test](DimSumTest/Iris/Iris.lean) imports only this module.
  There are no further declarations or encoding differences.

## dimsum_examples/asm.v

* Lines 5–111. `AsmState` holds a control state, totalized register map,
  partial memory and code map. `asm_step` has eight constructors.
  A missing memory key gives an empty successor predicate. A cell
  holding `none` gives `AHalted`. Returning from a syscall changes
  `R0` and memory. Receiving a jump starts at `ARunning []`.
* Lines 113–293. Both sets of rules use the step constructors.
  `asm_step_Jump_i` distinguishes internal and external jumps
  and specializes the postcondition at the program counter before
  resolving the instruction
  lookup. `asm_step_AHalted_i` has no specification counterpart. The
  [Lean tests](DimSumTest/Examples/Asm.lean) use read and write
  rules at both kinds of invalid address.
* Lines 295–392. `asm_closed_mod` uses the Boolean protocol and
  the unit wrapper resource. `asm_syn_link` gives the left code
  precedence. `asm_linking_det` proves the executable guards match
  `asm_link_filter`. `asm_link_trefines` applies `link_mod_trefines`.
* Lines 394–536. Both directions use `tsim_remember` with `asm_link_inv`.
  The side proofs split at the empty instruction, transfer internal
  jumps through the other receiver and match both steps of a syscall.
  `asm_trefines_implies_ctx_refines` removes overlaps with
  `map_difference_union_r` before composing those two proofs around
  `asm_link_trefines` under `prepost_mod_trefines`. See also
  `memmove.v` lines 763–778 for the forward direction under nested links.
* Lines 538–617. `asm_link_comm` flips the saved caller in `link_comm`.
  `asm_link_assoc1` instantiates `link_assoc1` with all four projections
  of that caller. `asmRoute` factors the three event cases of the
  routing proof. `asmAssocPC` uses pairwise disjointness,
  `asmAssocWrap` handles unchanged projections and `asmAssocUnique`
  uses `linkFunctionalRel` to identify the second destination.
  `asm_mod_respectfulIO` uses `io_proof_recv` with both waiting states.
* Lines 619–760. The 13 instruction forms expand directly to lists
  of microinstructions. The range proof uses both endpoints of a
  nonempty interval. `compiler/codegen.v` lines 1639–1640 use this
  fact and the head inversion together. `coroutine.v` lines 275–384
  use the natural-index lookup with computed offsets.

### Encoding differences

* (2) Lines 37–60 and 107. `AsmState.{s}` supports the module
  universe independently of the small events. `asm_trans` uses
  `instance_reducible` like the other concrete transition systems.
  A plain abbreviation caused step search under `link_trans` to fall
  back to the generic rule.
* (2) Lines 113–293. The Asm rules match instruction constructors.
  [NamedSteps.lean](review/NamedSteps.lean) unfolds a named write
  before applying `steps_spec_tstep_s`. A Lean `abbrev` also works, as in
  [the Asm client](DimSumTest/Examples/Asm.lean).
* (4) Lines 330–335 and 705–760. The native tree-map union favors
  the right entry. The explicit `PartialMap.union` is left-biased,
  checked with a collision in the test. Iris has `FiniteMap.map_seqZ`
  via indexed lists but lacks its integer lookup and cons laws.
  `DimSum.Stdpp` derives the std++ equations on that implementation.
  The cons equation is propositional. The client checks address
  −2 at a starting address of −3.

## dimsum_examples/rec.v

### Provenance and syntax

* Lines 6–139. `Prov` separates dynamic blocks and statics indexed
  by function and offset. `prov_countable` encodes through a sum,
  `prov_infinite` uses `inj_infinite` with `prov_to_block`, and
  `fresh_map_is_Block` inverts a zip before induction on `fresh_list`.
  `prov_eq_dec` and `prov_inhabited` are opaque, like the two
  `Qed` instances at 18–22. The static provenance lookup equivalence is used in
  `rec_heap_bij2.v` lines 719–722 and `compiler/codegen.v` line 1540.
* Lines 141–267. `RecLabelParams` retains the separate countable
  value labels, state, allocation, free and call relations, and
  static labels. As at 172–173 and 1841–1842, `val_eq_dec`
  and `static_val_eqdec` are opaque decisions by constructor cases.
  `expr_ind` handles the nested list in `Call`.
  `assigned_vars` traverses it in order as required by
  `compiler/ssa.v` lines 89–100 and `compiler/linearize.v` lines 311–323.
* Lines 269–356. `subst_map_subst` removes a binding under `LetE`.
  `subst_map_subst_map` uses finite map induction, then the list
  result uses first-entry precedence. See `rec_heap_bij2.v` lines
  1166–1175. The [Lean client](DimSumTest/Examples/Rec.lean) checks
  shadowing, duplicate substitution names and fresh provenance.
* Lines 358–551. Inverting the prefix of values in `CallCtx` gives
  `expr_fill_item_no_val_inj`, used by `expr_fill_Waiting_inj` and
  at line 1797. The static expression and substitution results
  feed the link invariant at lines 2836–2877. The second induction
  principle is on expression depth, which substitution preserves.
  `FnDef` includes the static-body proof.

### Encoding differences

* (4) Lines 12–53. `prov_countable` uses the positive codes of
  std++ `countable.v` 142–249 and 296–300 and `strings.v` 36–95
  and 131–135. The stock Iris-Lean integer instance gives positive
  one code 3, where std++ gives it 2. The difference is observable
  in `encode (ProvBlock 1)`, whose code is 4 at the pin.
  [Countable](DimSum/Stdpp/Countable.lean) provides the scoped
  integer, Boolean, unit, sum and product instances. `prod_decode_encode_fst`
  and `prod_decode_encode_snd` recover the two interleaved components.
  `Prov` compares by code, locations use `lexOrd` and integer freshness
  uses the std++ maximum fold.
* (2) In [Strings](DimSum/Stdpp/Strings.lean), `readBits_writeBits`
  proves the low-bit-first round trip for arbitrary widths.
  `pos_to_string` reads eight bits at a time and drops an incomplete
  last byte, as in the match generated by Ltac at `strings.v` 53–82.
  `pos_to_string_string_to_pos` applies to every byte string.
  With `open DimSum` the `Ident` instance applies to `List UInt8`.
  For a Rocq list of individual characters use `Pos.instCountableList`
  explicitly. Compare the [Rocq](review/Keys.v) and [Lean](review/Keys.lean)
  clients for signed blocks, locations, static names including non-UTF-8
  bytes, register names and namespaces. The default
  [Rec tests](DimSumTest/Examples/Rec.lean) include the signed and byte
  examples.
* (2) Lines 222–305 and 450–519. The nested recursor proves
  the upstream expression induction principle with a membership
  hypothesis on all arguments. Direct recursion under `List.map`
  gives well-founded definitions with poor reduction. Structural
  list helpers give the same constructor reductions, with equations
  to `List.map` and `List.all` on open lists.
* (4) Lines 331–348. `∪ₘ` names `PartialMap.union` explicitly.
  `Stdpp.Union` includes lookup and insert laws that rewrite on
  this operation even for a concrete tree map.

### Heaps

* Lines 553–693. `HeapState` carries the heap, its allocated
  provenances and the same well-formedness obligation. `heap_state_eq`
  drops the proof by proof irrelevance. `h_block` curries the cell map
  and `h_blocks` indexes the result by allocated provenance. In
  particular an allocated empty block is present.
* Lines 696–868. `zero_block` uses a list of distinct integer offsets.
  The list-to-map separation result gives `big_sepM_zero_block`, used
  at `rec_to_asm2.v` lines 685 and 1007. Freshness excludes the heap's
  used blocks and the additional set. The small update alters an
  existing cell. The bulk update uses weak union.
* Lines 869–1132. Block replacement uses a rekeyed map and a filter.
  `heap_filter_lookup` invokes `map_lookup_filter_true` on the retained
  keys. `heap_alloc_h_is_Some` uses `elem_of_dom_zero_block` to
  describe the overlay. Freeing preserves the provenance,
  `heap_remove_prov` removes it and `heap_remove_loc` drops one cell.
  `h_blocks_lookup_Some` factors the block equations through insertion,
  replacement and alteration. See `heapUR.v` lines 299 and 330 and
  the separate free and removal cases in the Lean client.
* Lines 1133–1259. Merge takes the left map first. Disjointness
  follows first for the cell maps by `lookup_heap_Some_elem_of_h_provs`,
  then for the block maps by `h_blocks_dom`. Both merge proofs use
  `lookup_union_Some`. Restriction retains the provenances. `map_uncurry` and block lookup
  prove both inverse equations for `heap_from_blocks`. See `heapUR.v`
  lines 758–761 and 861 and `rec_to_asm2.v` line 1123.

### Encoding differences

* (4) Lines 612–666 and 1214–1259. `Stdpp.Finite` supplies the missing
  set option map, uncurrying and lookup laws, including the dependent
  key lookup for `FiniteMap.ofSetWith`. Uncurrying uses two right folds
  over enumerations as in std++. Iris-Lean's `mapFold` folds left.
  Two applications of `map_list_ind` prove lookup.
* (2) Lines 761–1259. `heap_fresh` and `heap_alloc_h` use Lean's
  `irreducible` attribute to mirror opacity at simplification sites.
  The identity and associativity instances use Lean's `Std` classes,
  with associativity stated in the orientation of `Std.Associative`.

### Allocation, events and primitive steps

* Lines 1261–1402. Induction over allocation returns both the block
  and zero-offset properties used at `iris/rec.v` lines 486 and 501.
  The allocation range proofs at 1316–1340 use `lookup_union_is_Some`,
  `lookup_kmap_is_Some` and `zero_block_lookup_is_Some` to isolate the
  new addresses. Alteration and filtering give the other range laws. `heap_range_dom_h_block1` passes the zero-offset proof
  into the domain equation at `heapUR.v` line 597.
* Lines 1405–1587. `heap_preserved` is cellwise agreement at every
  listed provenance. Static allocation zips function-indexed provenances
  with zero blocks. The insert proof uses commutation by disjointness
  for distinct functions. Lookup uses weak fold induction and the
  union and disjointness results use finite map induction.
  `fd_init_heap_snoc` applies `static_provs_snoc`, the last-element
  lookup rule and `static_provs_lookup_Some` to the two zipped lists.
  See `rec_heap_bij2.v` lines 734 and 1298–1300.
* Lines 1589–1678. The event setters preserve the call name or
  select the first return value with default zero. The values
  equation needs the length condition as at `rec_heap_bij2.v`
  lines 964–978. Both `SplitAssumeInj` instances are markers.
* Lines 1680–1837. `head_step` keeps all fourteen constructors.
  In particular allocation selects a heap and label state before
  checking positivity in the postcondition. `head_ctx_step_val`
  uses `list_expr_val_inv` on calls. Reverse context induction and
  `expr_fill_item_no_val_inj` give `step_by_val`. Its local `fill_val`
  inducts from the head of the context as at 1785–1786. The earlier
  global lemma inducts from the end. Both primitive
  inversion lemmas retain the postcondition, as required at
  `iris/rec.v` lines 140 and 215. `rec_vis_no_all` inverts the
  primitive and head steps and packages the unique filled successor.
  The Lean client inverts an external return under arbitrary contexts.

### Encoding differences

* (4) Lines 1479–1536. `Stdpp.Finite.map_fold` (in namespace
  `DimSum`) follows the std++ right fold. `map_fold_eq_of_get`
  proves equivalence with the positive-tree fold given the lookups,
  even for order-sensitive functions. The weak induction rule
  carries the actual enumeration tail. `map_fold_insert_L`
  uses `List.Perm.foldr_eq'` and uniqueness of lookup for equal keys.
* (2) Lines 1590–1837. `RecState.{s}` has an explicit state level,
  like `AsmState`. The expression, heap, label data and events are
  small. The positivity condition uses list membership. For the
  cases of line 1758, nine lemmas in `sub_redexes_are_values` apply
  `sub_redexes_are_values_item` and invert the context item.
  Both `rec_step_Load_i` and `sim_gen_rec_Load` use `.load`.
  Calls use `call_values` with the additional list inversion.

### Static language and step instances

* Lines 1839–1962. The second, static syntax has no locations,
  allocation, free, return or waiting constructors. Induction under
  `SCall` proves staticness of the embedding. Reverse conversion
  retains the source defaults on nonstatic inputs. The round trip
  uses `fd_static` and `fndef_eq`, as needed at `compiler/compiler.v`
  line 91 and in the singleton initial-state client.
* Lines 1964–2066. `AsVals` separates an already evaluated prefix.
  `RecExprFill` uses `expr_fill_app` to extend contexts, including
  `CallCtx` with a value prefix and residual arguments. See
  `rec_heap_bij2.v` lines 989–1028.
* Lines 2069–2395. All 25 step instances. Implementation steps
  use primitive inversion and specification steps construct an
  evaluation-context step. The call case applies `list_expr_val_inv`
  and cancels `List.map Val`. Addition and offset reuse the general
  binary operation instances via `steps_impl_tstep_i` and
  `steps_spec_tstep_s`. The
  allocation and free proofs preserve the different order of
  quantification on each side. Clients select the specialized
  arithmetic instance inside a call and the external-call instance
  once all arguments are values.

### Encoding differences

* (2) Lines 1966–2395. In `AsVals` the value prefix is an output,
  and in `RecExprFill` the context is an output. The residual
  argument list and redex are `semiOutParam` parameters. The
  step instances use these rules to find a decomposition. Clients can
  also choose one directly. In [Steps.lean](review/Steps.lean)
  `rec_expr_fill_StoreL` and `rec_expr_fill_StoreR` select different
  occurrences of the same value. `as_vals_expr_cons` and `as_vals_cons`
  give different valid call prefixes. See [Steps.v](review/Steps.v).
  Numeric priorities are reversed in Lean. In particular a known
  function beats the undefined-call rule, and arithmetic special
  cases beat general binary operations. The implicit expression
  parameters of `rec_step_If_i` and `rec_step_If_s` occur after
  the branches as in Rocq's `About` output.
* (2) Lines 1993–2066 and 2192–2252. Use `unfold` to expose
  a named operation for instance search, or `abbrev` for a
  transparent alias. The [Rocq](review/NamedSteps.v) and
  [Lean](review/NamedSteps.lean) clients check addition directly
  and inside the left branch of a link.

### Proof techniques for Rec

* Lines 2397–2509. `rec_proof` uses two nested applications of
  `tsim_remember`. The first carries the waiting contexts and
  conditional return continuation. The second carries the bodies,
  argument length and unconditional continuation. Calls within the
  module recur on the body invariant. External calls reenter the
  waiting invariant at a smaller index. See `compiler/ssa.v` line 241
  and `compiler/linearize.v` line 431.
* Lines 2511–2626. `rec_prepost_proof` uses `tsim_remember_call`
  with the depth, public and private transitions, and a separate
  return relation. `uPred_shrink_inj` identifies the middle resource.
  The two filter directions use `pp_to_all_mono` and `pp_to_ex_mono`
  with the resource factors in the source order. Resumption recovers
  the waiting context via `expr_fill_Waiting_inj`. The call and
  return hypotheses match the ones used at `rec_heap_bij2.v`
  lines 875–893.
* The Lean clients `fold_constants` and `fold_constants_wrapped`
  compare a single function adding two constants with one returning
  the result. The wrapper client uses `prepost_id` at state level
  one and assumes uniqueness of the label change at the call.
  Neither proof principle assumes this uniqueness.

### Encoding differences

* (2) Lines 2443–2486 and 2563–2592. Named private definitions
  `waitInv`, `bodyInv`, `recSuspended` and `recResumed` hold the
  inline invariants. `Trans` is a data class, so the proof of
  transitivity is a local instance in the wrapper theorem.
  `expr_fill_nil` and `expr_fill_cons` expose definitional equalities
  for normalizing contexts before step search.

### Closing, linking and the I/O discipline

* Lines 2628–2691. The nine filter states and steps retain the
  intermediate checks for numeric call arguments and a numeric
  result. The [client](DimSumTest/Examples/Rec.lean) checks the empty
  successor predicate for a boolean argument. `rec_closed` starts
  `seq_map_mod` with the filter in control.
* Lines 2693–2753. `rec_syn_link` uses left-biased union. The
  contextual relation quantifies over contexts with positive static
  sizes. The semantic linker pushes callers and pops return routes.
  `rec_linking_det` relates the executable version to `rec_link_filter`.
  `rec_link_trefines` instantiates `link_mod_trefines` with an empty
  stack.
* Lines 2755–2936. `rec_link_combine_ectx` has the initial case and
  all six transfers. `rec_syn_link_refines_link` remembers
  `rec_link_inv true`. `recSynValues` uses strong induction on stack
  depth for returns across components. `recSynRelax` then admits
  values in the continuation invariant. `recSynLeft` and
  `recSynRight` invert the primitive step below the active context.
  They split calls on lookup in the union and restore staticness
  after substitution. `recSynWait` handles both forms of input.
* Lines 2938–3056. `rec_link_refines_syn_link` remembers the flipped
  `rec_link_inv false`. `recSemValues` pops callers directly.
  `recSemLeft` and `recSemRight` use the same context decomposition,
  now inverting the component step. A failed internal lookup goes
  through the filter to the other side or to the environment.
  `recSemWait` recovers the function from domain membership.
  See the uses of both directions in `rec_heap_bij2.v` lines
  1295–1303 and of the reverse direction in `iris/buffer.v` line 873.
* Lines 3058–3088. `rec_trefines_implies_ctx_refines` removes
  shadowed functions from the context, rewrites the static heaps,
  and applies both directions under `seq_map_mod_trefines`.
  `fold_constants_contextual` uses the resulting domain and static
  layout premises. `rec_link_comm` uses `link_comm` with opposite
  sides mapped over the stack.
* [RecBehavior.lean](DimSumTest/Examples/RecBehavior.lean) checks
  `rec_closed` and `rec_ctx_refines` at 2628–2704 from a second
  direction. It exhibits a linear start/return trace and rules it
  out for any other integer constant. `const_contextual` then uses
  `trefines_lrefines` with the empty context and arbitrary label
  parameters. `bad_fold` combines this with the positive theorem
  for `10 + 11`. These are additional Lean tests.
* Lines 3090–3234. `io_proof` uses separate sending and receiving
  invariants. Primitive inversion under the waiting context gives
  the incoming cases. Outgoing calls and returns restore that
  context and substitutions preserve the absence of waiting.
  Default unit labels are local. The zipped-label lemma is needed
  at `iris/rec.v` lines 489 and 639. The associativity example
  starting at line 3236 is commented out.

### Encoding differences

* (2) Lines 2722–2741. `Check @rec_link_filterF` and
  `Check @rec_linking_det` show a second label parameter that
  does not index the event. Both Lean declarations retain it.
  Explicit constructor indices select the first parameter.
* (2) Lines 2811–3056. Private lemmas split the case trees at
  the same induction and component boundaries. `recActive`
  abbreviates the pair with one running and one suspended component.
  No extra well-formedness condition is imposed on the other heap.
* (2) Lines 3153–3234. The source uses `asm_mod_respectfulIO` in
  both the assembly and Rec modules. Lean uses `rec_mod_respectfulIO`
  with the qualified Rec alias. The labelled allocation predicate is
  left out of simplification by default. Clients opt into unit
  labels with `attribute [local instance] default_rec_label_params`.

## dimsum_examples/heapUR.v

* Lines 10–81. `Examples.HeapUR` uses the pinned `HeapView` twice.
  The first stores `Agree RecVal` by location. The second stores
  `Agree (GSet Int)` by provenance. Both have full authoritative
  fractions, and the point and domain fragments take a `DFrac`.
  The domain entry can describe an empty live block. `heapUR_inv`
  combines both authorities with the domain projected from each entry
  of `h_blocks`. The `Shrink` instances use the actual small carriers.
  At 22–28, `heapUR_cells_shrink` (`Shrink_instance_0`),
  `heapUR_domains_shrink` (`Shrink_instance_1`) and their product
  `heapUR_shrink` are opaque as in Rocq.
  [Heap tests](DimSumTest/Examples/HeapUR.lean) instantiate the exact
  product of two heaps and the shared location view in
  `rec_heap_bij2.v` lines 18–27. For this larger product the test gives
  `UCMRA.ofIsInc` explicitly. Plain `inferInstance` fails for that goal
  even though both components of the instance resolve.
* Lines 83–237. Projection of `bi_own_valid` followed by
  `HeapView.auth_op_frag_valid_total_discrete_iff` and
  `Agree.toAgree_included` gives exact lookup at any fraction.
  `Update.prod` lifts allocation, replacement and deletion on one side,
  leaving the other intact. Map induction consumes these single-cell
  rules. `heapUR_ptsto_auth_update_big` deletes the current key from
  the replacement map, preserves domain equality for the recursive
  call and uses the known old lookup to reconstruct `map_union_weak`.
* Lines 238–454. `heapUR_uninit_block_eq` chooses a map with the given
  domain by `big_sepS_exist`. The opposite direction hides each value.
  At 250–261 `heapUR_ptsto_uninit_block` rewrites `zero_block_list`
  and `dom_list_to_map_L` after the set map. `bigSepS_of_list` uses
  `NoDup_seqZ` to turn the set separation into the list separation.
  Full fragments are exclusive by validity of the corresponding view.
  Allocation uses fresh provenance for disjointness and updates the
  domain view by `h_blocks_heap_alloc` or `h_blocks_heap_merge_block`.
  Block lookup uses both point inclusion and domain equality, including
  absence at all other offsets. See `iris/rec.v` lines 230–252 and
  434–484 for loads, stores and list allocation.
* Lines 455–661. `heapUR_update` uses the old lookup to replace an
  alteration by insertion. The bulk case applies `h_block_dom_eq` and
  `map_union_weak_dom_eq`. `heapUR_update_in_block` opens and restores
  the map with `bigSepM_insert_acc`. Replacing the whole block instead
  frees the old entries and allocates the new ones, allowing its domain
  to change. `heapUR_free` checks the difference against the filter
  pointwise, using `lookup_kmap_None` and `h_block_lookup2` for the
  missing provenance. Replacement and removal instead reuse
  `h_heap_difference_block` at 518 and 612. `heapUR_free_list`
  produces a witness heap and
  `heapUR_free_heap_free_list` consumes the given heap transition,
  as required at `iris/rec.v` lines 500 and 648. The tests instantiate
  the interface at `UPred heapUR`, derive ownership from `heapUR_init`
  by product splitting and `heapUR_dom_auth_ext`,
  free a block and remove the resulting empty entry. Only removal drops
  the provenance.

### Encoding differences

* (2) Lines 14–28 and 59–66. `valO` and `locO` are discrete OFE
  instances on the original types. Set equality is Leibniz equality
  on the finite tree set. The four ownership notations accept an
  explicit `{dq}` or default to full ownership. At lines 658–661
  the three opaque predicates become irreducible after the proofs.
  The block definitions have no simplifier attributes.
* (2) Lines 443–453. Pinned `BI/DerivedLaws.lean` lines 859–873
  prove `pure_forall` for every BI, so `heapUR_lookup_block_big`
  uses that law with no separate class argument.

### Trader and broker

* Lines 663–745. Each domain and point can be held independently on
  either side. `heapUR_block_trader_or` and its `FromOr` instance
  distribute a whole block to these disjunctions. The three
  `_in_1` lemmas eliminate the second alternative by lookup against
  its authority. The block proof threads that authority through
  `big_sepM_impl_frame`.
* Lines 746–829. `heapUR_heap_trader_equalize` uses `map_equalize_ind`
  on provenances. A new block comes from `heapUR_alloc_block`, a
  missing one returns to the first owner before `heapUR_remove_prov`.
  On a shared provenance `equalizeCells` repeats the induction on
  offsets. A domain mismatch forces ownership on the first side.
  `equalizeAddCell` and `equalizeDeleteCell` update the domain and the
  set of points together. `equalizeReplaceCell` either updates the
  first heap or derives equality from the second heap and leaves the
  entry in place. `heap_state_blocks_eq` closes the outer induction.
* Lines 831–991. The trade rules equalize, open the appropriate map
  entry, exclude a second full fragment, swap sides and restore the
  entry. `heapUR_trade_block_big` uses `big_sepM_impl_weak_bupd_frame`.
  `heapUR_trader_switch` reverses both the embedding order and the
  protected heap. See the block exchanges and reversals at
  `r2a_bij_vertical2.v` lines 565, 629, 713, 762 and 809. Lines
  993–1154 are a commented alternative.
* Lines 1159–1308. `heapUR_broker` stores two invariants of the same
  heap and one point per outstanding location on side one. The two
  update proofs take and return both tokens, update side two then side
  one and restore the list. Redemption uses lookup agreement.
  `heapUR_broker_NoDup` deletes two distinct occurrences and derives
  a contradiction by exclusivity. The `update_redeem` client takes
  `weak_embed_id` on `IProp` and `sat` on an arbitrary discrete
  resource with heap ownership. It combines the same two rules as
  `iris/rec_to_asm.v` lines 118–119. In the actual wrapper,
  `r2a_exchange_mem_ptsto` specializes them to `rec_to_asmUR`.

### Encoding differences for the trader and broker

* (2) Lines 746–829. `equalizeGoal` and `equalizeBlock` name the
  generalized induction motives. The inner proof has one Lean helper
  per nonterminal case. They pass the outer induction hypothesis
  explicitly at the updated heap. The block allocation branch
  uses `h_blocks_heap_merge` and `h_blocks_heap_from_blocks` for
  both the induction hypothesis and the map of traders.
  `Stdpp.KMap` supplies deletion under an injective
  key map and the unchanged-insertion law.
* (2) Lines 1209–1247 and 1280–1292. Iris-Lean's `bigSepL_lookup_acc`
  allows the element to be replaced. `List.set_getElem_self` restores
  the original list when changing just the owned value.
  `bigSepL_lookup_acc_impl` quantifies over the new predicate
  inside the BI. Both accessors specialize the universal with
  `forall_elim` in `PROP₁`. The block update uses `imodintro @ᵂ`
  on the embedded restoration condition at 1246–1247.
  `List.nodup_iff_eq_of_getElem_eq` supplies the index
  characterization, with `pure_forall` as above. No equality
  between the universes of the two BIs is assumed.

## dimsum_examples/memUR.v

* Lines 10–145. `Examples.MemUR` uses one `HeapView` over integer
  addresses and agreement on optional integers. An unallocated address
  has lookup `none`. Owning an uninitialized cell gives `some none`,
  as tested in [MemUR](DimSumTest/Examples/MemUR.lean). Allocation,
  lookup, update and free use the pinned view rules. For a bulk update
  `memUR_auth_update_big` removes the head key from the replacement
  map, uses equality of domains in the induction, replaces the cell
  and restores the left-biased union with `insert_id`.
* Lines 146–221. The client rules use the authority lemmas, then
  `memUR_ptsto` and `memUR_inv` become irreducible. The Rec-to-Asm
  wrapper uses the single-cell rules at `rec_to_asm2.v` lines 613 and
  638 and frees and reallocates a whole map at lines 889–890.
  The test allocates, writes and frees the same cell.
* Lines 223–377. `memUR_mem_trader_equalize` inducts on the two maps
  with `map_equalize_ind`. In the replacement case it checks which
  embedding holds the point before deciding whether to update.
  `memUR_trade_ptsto` opens the equalized map and uses exclusivity.
  The map rule and `r2a_memUR_trade_uninit` use `iinduction`.
  They frame each transferred point under the weak update and
  enter the source BI by `imodintro @ᵂ` on the empty collection
  (also `heapUR.v` 906–921). Despite its name, the latter transfers a
  list of existentially quantified `some z` cells. `trade_switch`
  combines it with `memUR_trader_switch`, following
  `iris/rec_to_asm.v` lines 294–295 with `sat` and the identity
  embedding. The wrapper resource is a parameter of this client.

### Encoding differences

* (2) Lines 11–15 and 33–34. A discrete OFE instance on `Int` gives
  `Option Int` its standard lifted instance. The ownership notation
  has a full form and an explicit fraction, as for the heap. `∪ₘ`
  and `PartialMap.difference` select the Iris finite-map operations.
  All 39 source names have aliases, including the asymmetric name
  `memUR_ptsto_auth_free_big` at line 131.

## dimsum_examples/rec_to_asm2.v

* Lines 16–115. `Examples.RecToAsm2` keeps the exact register lists,
  including the gap at R18. Return values use the total register
  lookup. The right-associated product has four components, with
  `r2a_heap` and `r2a_mem` injecting ownership by filling all other
  components with units. The stored function table has one agreement
  value for the **whole** map. The shared address view is per key.
  `r2a_mem_uninit` requires an existing `some z` at each address.
* Lines 117–230. `r2a_shared_alloc_big_raw` inducts on the disjoint
  difference, using `r2a_shared_alloc` for each new key.
  `r2a_shared_lookup_big` proves inclusion by the reverse calculation
  from persistent fragments and the authority. `r2a_mem_map_union`
  separates disjoint address maps.
* Lines 231–368. Inclusion in the full table also requires its
  restriction to protected addresses to be present. Both cross-map
  hypotheses in `r2a_f2i_incl_union` are used. The right inclusion
  needs `map_union_subseteq_agree_r` from `base.v`. The reverse proof
  uses full agreement, `map_union_least` and `lookup_union_Some_agree`.
  [Submap](DimSum/Stdpp/Submap.lean) supplies the missing std++ laws.
* Lines 370–478. The trader keeps the same complete table in each
  embedding. `trade_lookup` in the [client](DimSumTest/Examples/RecToAsm2.lean)
  transfers an entry between two satisfiability embeddings before
  matching it against the second full table. The two membership
  implications use precision and agreement respectively. The first
  occurs in the link proof at lines 1395, 1417, 1433 and 1469.

### Encoding differences

* (2) Lines 37–47 and 79. `f2i_dist_eq` proves at every step index
  that the lifted map distance is Leibniz equality. The same client
  tests the small product camera with the large Hotpot signature,
  closing and reopening its satisfiability embedding. Lean instance
  synthesis stalls at `∀ x : heapUR × memUR, CoreCancelable x`.
  `wrapper_cancel` explicitly applies `prod_total_core_cancelable`
  three times using the existing component instances.
* (2) Lines 84–91, 96–99 and 412–413. Scoped notation covers full
  and arbitrary fractions. An explicit persistence instance unfolds
  `r2a_shared` and its injection, which instance search does not
  unfold by default. Ordinary definitions already have that
  transparency for the two table predicates. The trader becomes
  irreducible after the switch lemma.

### Shared blocks

* Lines 480–595. `r2a_val_rel` interprets functions by table inclusion
  and locations by a shared provenance plus an offset. The invariant
  allows removal by **membership** in a list and otherwise owns both
  blocks plus a paired map of related values. Both access directions
  use `bigSepM_lookup_acc_impl`. Return removes the requested index.
  `return_out_of_order` checks this with two simultaneous borrows.
  Splitting uses a disjoint difference. Combining uses the affine
  `big_sepM_union_2`, without a disjointness premise.
* Lines 597–692. Lookup and update borrow the block, use the Rec
  lookup and `bigSepM2_lookup_right`, then open the translated
  address. Update closes both insertions with `kmap_insert` and
  `bigSepM2_insert_elim`. Sharing rules out an existing key by block
  exclusivity. Free returns empty maps at the same provenance and
  converts the retained cells to a list using `big_sepM_zero_block`,
  `big_sepM_kmap_intro`, `big_sepM_impl_strong'` and the block range.
  The wrapper consumes these results at lines 1058 and 1087.

### Encoding differences

* (2) Lines 529–545 and 679–690. `List.mem_eraseIdx_iff_getElem?`
  replaces the take/drop calculation. `bigSepM2_dom` relates predicate
  domains, so `mem_dom_set` translates the finite-set membership in
  `heap_range_dom_h_block1` to a lookup.
* (4) Line 686. `BigSepM.bigSepM_map` at the pin accepts only
  `V → V`. The `some : Int → Option Int` reproducer is in
  [RecToAsm2](DimSumTest/Examples/RecToAsm2.lean).
  [IrisAdapter.bigSepM_fmap](DimSum/Iris/Adapter/BigOp.lean) uses the
  same `bigOpM_map_eq` proof at its existing two value types.
  The wrapper loses no case.

### Stack and guard page

* Lines 695–786. The stack has a guard of 4096 absent values below
  its available interval of initialized cells. `r2a_args` uses Rec
  values, while `r2a_args_pure` takes machine integers. Splitting
  uses `seqZ_app`. Conversion to a map and back uses the two
  inductions on the length and on the values. `r2a_mem_stack_trade`
  transfers the guard with `memUR_trade_ptsto_big` and the other
  interval with `r2a_mem_uninit_trade`. The latter frames the trader
  and memory authority via `big_sepL_impl_weak_bupd_frame`.
* Lines 788–947. Lookup distinguishes `some none` in the guard from
  `some (some v)` in the available stack. Allocation decreases the
  size after checking the boundary. The client exercises the bottom
  of the guard at size zero and allocation followed by deletion.
  Bulk update frees and allocates under equal domains. Bulk deletion
  derives `Nodup` by extracting two cells and applying exclusivity,
  then permutes to the sequence by `NoDup_submseteq` and
  `submseteq_length_Permutation`. The supplied address bounds alone
  already imply membership in that sequence, as in the source.
  The extra `r2a_mem_range` check is retained.

### Encoding differences

* (2) Lines 699–705 and 796. A match on a Lean `Unit` key reduces
  even when the key is opaque. With that translation the kernel
  exceeded its recursion depth in `r2a_mem_alloc` and `r2a_mem_delete`
  as it expanded the 4096 cells. [Locked](DimSum/Stdpp/Locked.lean)
  matches SSReflect using `Sum Unit Empty`. The right summand is
  impossible, so the only key is `.inl ()`. `lock` proves the
  identity and the client checks that reflexivity alone fails.
  The actual guard size and all default limits are unchanged.
* (4) Lines 758–769. `r2a_mem_uninit_trade` frames a cell under the
  existential via `frame_weak_embed`. In both proof modes
  `frame_here_absorbing` leaves `True`. In Rocq
  `iris/base_logic/bi.v` line 19 defines `uPred_emp` as pure truth.
  `Set Printing All.` followed by `Print r2a_mem_uninit_trade.` shows
  `make_weak_embed_emp`. Iris-Lean defines `UPred.emp` as `ownM unit`
  in `Instances/UPred/Instance.lean` line 183, so Lean selects
  `make_weak_embed_pure` instead. The [client](DimSumTest/Examples/RecToAsm2.lean)
  checks that equality here needs `true_emp`. Both instances are
  available and the same ownership and token are returned.
* (2) Lines 817–830. The Rocq guard case follows a premise that
  already excludes that case. Lean splits on the entire guard and
  stack interval first, then uses both `r2a_guard_page_lookup` and
  cell exclusivity for the same conclusion. Sizes in `N` use `Nat`
  with explicit integer coercions.

### Shared heap and initial conditions

* Lines 949–1089. Local heap operations frame the injection.
  `r2a_heap_alloc_shared` uses a constant-zero image of `zero_block`,
  the diagonal paired-map rule and `r2a_in_inj_share`. For
  `r2a_share` the candidate block instead comes from the memory at
  each translated offset. The mapping hypothesis proves both cell
  inclusion and preservation of domains. The paired free-list proof
  consumes `heap_free_list` in order and concatenates the resulting
  address ranges. The two free rules retain their `is_ProvBlock`
  premise even where the single-block proof does not need it.
* Lines 1091–1142. `r2a_res_init'` constructs the full product,
  proves validity of all four components and splits ownership by
  `Prod.mk_split` and `UPred.ownM_op`. `r2a_res_init` uses
  `satisfiable_bmono`, then `memUR_alloc_big`, `heapUR_alloc_blocks`
  and `heap_from_blocks_h_blocks`. `open_resources` exercises the
  result in the large signature. `r2a_mem_stack_init` proves the
  guard and initial stack disjoint before using the list conversion.
* Lines 1144–1208. The two monotonicity results retain their
  respective whole-list and suffix preservation premises. The
  introduction and elimination inductions use the head rules with
  and without a specified register. `args_roundtrip` checks both
  directions with arbitrary offsets.

### Encoding differences

* (2) Lines 1030–1045. [Imap](DimSum/Stdpp/Imap.lean) uses
  `FiniteMap.toList` and a right fold, as for `map_curry`.
  `map_lookup_imap` uses distinct keys to handle a dropped value.
  `map_imap_eq_bindAlter` proves equality with the Iris operation.
  Total lookups still require `lookup_total_correct` in `r2a_share`.
* (2) Lines 1061–1073. `List.zipWith` followed by `flatten` keeps
  the order of `mjoin`. Unary `Forall` uses the pointwise equivalent
  throughout, including the address bounds at line 916.

### Wrapper and horizontal composition

* Lines 1210–1319. `rec_to_asm_pre` leaves the call/return choice,
  heap, stack size, Rec values and integer values under the outer
  quantifiers. Both syscalls have the impossible premise followed
  by a quantified result. `rec_to_asm_post` checks scrambling on
  both paths and retains the last incoming registers. The table is
  an unused parameter of `rec_to_asm_trans` but occurs in the
  **initial permission** of `rec_to_asm`. The refinement proof
  directly invokes `prepost_mod_trefines`.
* Lines 1321–1385. `rec_to_asm_combine_stacks` records the global,
  left and right stacks and the sequence of callers. The client
  checks entry from outside followed by a cross-component call.
  `combineInv` is the literal relation passed to `prepost_link`.
  Its environment case uses BI equivalence and its component cases
  use equality of resources and scrambling from the global last
  registers. The initial case splits both disjoint maps and uses
  `r2a_f2i_incl_union` with both one-way precision checks.
* Lines 1386–1500. `enterLeft` and `enterRight` use
  `pp_to_all_forall` and `pp_to_all_forall_2` around the choice.
  `crossLeftRight` and `crossRightLeft` reconstruct the return value
  with `bigSepL2_cons_inv_left`. `leaveLeft` and `leaveRight` use
  both negative table-membership results. These six proofs use
  `iSatStart`, `iSatStop` and `iSatMono` to move resources, then
  `rec_to_asm_combine` applies them in the order of `prepost_link`.
  The concrete consumer in `rec_to_asm_examples.v` line 211 links
  the addition routine to a client that also names that routine.

### Encoding differences

* (2) Lines 1211–1339. Record constructors and projections are
  exported with their aliases. `RAC_cons` uses implicit indices
  in source order, as for the other indexed relations. The wrapper
  quantifies over small events and resources while the state level
  remains arbitrary. The total return-value lookup is
  `avs[0]?.getD default`.
* (2) Lines 1340–1353 and 1386–1500. The local Rocq destructuring
  hints become three private stack inversions (`popEnv`, `popLeft`,
  `popRight`). Each permits exactly the other two callers.
  `routedOutside` eliminates both positive PC tests.
  In `leaveLeft` and `leaveRight` the call case supplies the argument
  list and `r2a_args_pure`. The return case supplies the saved
  registers and `r2a_regs_ret`. Both and the two cross-component
  proofs compose the `map_scramble` hypotheses with `Trans.trans`.
  The `refine` tuples show the event, stack tail and resource witnesses.

### The Rec-to-Asm proof rule

* Lines 1504–1572. `rec_to_asm_proof` retains the initial update and
  the two continuations of the function obligation. The call
  continuation has its own return simulation and carries a resource
  chosen by the caller. The outer return continuation restores the
  resource from function entry. `mod_prepost_impl_prop` installs
  the invariant on the first call, ruling out the empty-stack return.
* Lines 1573–1654. `tsim_remember_call` relates the saved frame to
  the current one. An incoming call goes through table membership,
  `r2a_args_intro` and `tsim_remember`. Its return jumps outside
  and restores the suspended relation at the same depth. Lines
  1706–1712 use a nonempty stack before the other return rule.
* Lines 1655–1705. The function proof gets the singleton entry
  using `r2a_f2i_incl_in_ins`. An internal call re-enters the
  inner loop at the current ordinal. An external call uses
  `r2a_args_elim`, saves registers and crosses into the outer
  loop at increased depth. The return argument uses
  `uPred_shrink_inj` twice and `expr_fill_Waiting_inj` to recover
  the caller's context and resources. All 131 top-level names
  and nine constructors or projections have qualified aliases.

### Encoding differences

* (2) Lines 1573–1656. The three local Rocq predicates have private
  names `r2aSuspended`, `r2aResumed` and `r2aBody` to give explicit
  Lean types to the product projections. `r2aSuspendedTrans` is
  installed locally at `tsim_remember_call`. `r2aBodyMono` is
  the ordinal weakening proof via `tsim_mono`. The predicates are
  definitions and introduce no premises on users of the rule.

## Linked addition example

* `dimsum_examples/rec_to_asm_examples.v` lines 8–80. The eight
  definitions keep the two instruction maps and two Rec functions
  separate until syntactic linking. At lines 87–112
  `asm_add_refines_rec_add` uses `rec_to_asm_proof` and both
  `r2a_args_cons` rewrites, then steps the five machine transitions,
  the Rec allocation, addition and free, and takes the return rule.
* Lines 114–195. `asm_add_client_refines_rec_add_client` saves R30
  to a real stack cell at SP minus one. `r2a_mem_exists` covers the
  guard page, including the halted write. The normal path pairs
  `r2a_mem_alloc` and `r2a_mem_update` with `r2a_heap_alloc` and
  `r2a_heap_update` on the temporary. The call at 203 uses the
  singleton table rule. The continuation at 204 uses
  `r2a_mem_lookup`, restores SP, reconstructs the block and uses
  `r2a_mem_delete` and `r2a_heap_free` before returning.
  Both proofs use the insertion lemmas for preserved and
  scrambled register sets (110–111, 163, 174, 193–194).
* Lines 197–220. `full_add_stack` chains
  `asm_syn_link_refines_link`, `asm_link_trefines` with both
  component proofs, `rec_to_asm_combine` and finally
  `rec_to_asm_trefines` with `rec_link_refines_syn_link`.
  `DimSumTest/Examples/RecToAsmExamples.lean` checks the resulting
  statement again at state level one. Lines 222–245 are a comment.

### Encoding differences

* (2) Lines 1–4 and 82–85. Lean public definitions mention the
  imported Rec and Asm types. `RecToAsm2` makes those types public
  through `HeapUR` and `MemUR`. Local string notation uses `Ident.ofString`.
  The proofs use `tstep_i` and `tstep_s`. The lookup rules
  `lookup_total_insert_eq` and `lookup_total_insert_ne` simplify
  register updates. `isplit` separates the pure argument
  obligations at line 159. The explicit `Int.sub_add_cancel` rewrite at
  line 179 restores the stack pointer. `wfAdd` and `wfClient` name the computed table
  facts needed at lines 91, 119 and 211.
* (2) Lines 187–190 and 199–219. Extensionality proves equality of
  the one-cell domains via `zero_block_lookup_is_Some`. The eight
  addresses are a finite `LawfulSet.ofList`. Membership proves the
  union equality, independently of tree shape. The table equality
  reduces by left-biased union.

## Paired Rec heaps

* `dimsum_examples/rec_heap_bij2.v` lines 18–172 in
  `Examples.RecHeapBij2`. The view maps source provenance to
  implementation locations. The two `heapUR` factors are in source
  then implementation order. `heap_bij_shared_lookup_raw` uses
  validity of the authoritative element with the discarded
  fragment. Allocation of an extension inducts on the difference.
* Lines 175–338. `eval_binop_bij` eliminates scalar pairs or uses
  `offset_loc_assoc`. `heap_in_bij_inv` relates two **whole blocks**
  by `bigSepM2`, using the disjunct for borrowed provenances.
  The fractional injection at 218–229 is a comment. The indexed
  return uses `List.mem_eraseIdx_iff_getElem?` to preserve other
  outstanding borrows. The split and combine rules keep distinct
  subset and union hypotheses.
* Lines 341–662. `heap_in_bij_range` gets both authoritative blocks
  and the common domain. Lookup and update use right lookup in
  `bigSepM2` and the zero base offset. Sharing excludes previous
  ownership of the source block. Freeing puts empty blocks back.
  `heap_bij_inv_free_list` needs both allocation histories, obtains
  an implementation range via `heap_in_bij_range` and uses
  `heap_bij_inv_free` on each pair.
* Lines 667–764. `heap_bij_inv_share_init` uses `bigSepM_ofList`,
  `bigSepL_zip_with` and `static_provs_lookup_Some`. The map
  induction for `heap_bij_inv_share_inits` splits the initial
  permissions by disjoint union. `heap_bij_inv_init` starts from a
  valid view and two `heapUR_init` elements. The additional tests
  open this resource in a mixed signature and share the actual
  static blocks of an arbitrary function table.

### Encoding differences

* (2) Lines 18–86 and 341–359. As in `HeapUR`, `UCMRA.ofIsInc`
  exposes the camera to an Iris signature. The paired-map domain
  lemma gives equality of predicates. Extensionality with
  `mem_dom_set` recovers the concrete finite sets used by Rec.
  `bijScalar` factors the scalar cases of the value inversions.
  No condition on live blocks or on the two heaps is added.

## Rec heap wrapper and allocation example

* `dimsum_examples/rec_heap_bij2.v` lines 767–845 in
  `Examples.RecHeapBij2`. Both directions quantify a list and a
  heap in `Prepost`. Iteration starts with the input module.
  The call and return hypotheses retain both expression contexts,
  the ordinal bound and the framed resource.
* Lines 847–930. `rec_heap_bij_proof` uses `mod_prepost_impl_prop`
  to install the invariant, then `rec_prepost_proof`.
  `bijResource` remembers equality up to BI equivalence when
  required and the right to extract and restore the invariant.
  `tsim_remember'` carries `bijBody` across internal calls and
  calls to the environment. At each length check (881, 909, 917),
  `iSatStart` and `bigSepL2_length` recover an equality. `iSatStop`
  saves the resources and `iSatMono` reopens them in the next
  proof obligation.
* Lines 934–985. `rec_heap_bij_combine` invokes `prepost_link`.
  At both entries (955, 960) the proof supplies the values and
  heap to `event_set_vals_heap` and gives the resource split explicitly.
  Crossing the link uses `bigSepL2_length` and
  `vals_of_event_event_set_vals_heap`. The initial resources
  split by disjoint union.
* Lines 988–1154. `rec_heap_bij_sim_call_bind` inducts over the
  arguments with the evaluated prefix in `CallCtx`. It uses
  `rec_expr_fill_expr_fill` twice on each side as at lines 1027–1028.
  `rec_heap_bij_sim_refl_static` follows `expr_ind`, generalizing
  over both filled expressions and `RecExprFill` witnesses. Context
  search supplies the recursive premises. The proof uses
  `eval_binop_bij`, the block rules and both call continuations.
* Lines 1156–1205. `rec_heap_bij_refl` shares initialized statics,
  allocates locals, puts arguments, statics and locals into
  related substitution maps via `big_sepM2_list_to_map_2`, uses
  the static expression result under `rec_expr_fill_FreeA` on
  both sides and frees both lists on return.
* Lines 1209–1307. `bijClosed` is the relation passed to
  `tsim_remember`. Closure mirrors an arbitrary module step,
  checking numeric arguments and return values in the filter.
  `rec_heap_bij_trefines_implies_ctx_refines` trims shadowed names
  and uses both syntactic link directions, wrapper reflexivity,
  horizontal combination and closure.
* Lines 1310–1376. In `rec_heap_bij_example`, the proof retains
  ownership of the source block across the call to `ext`, obtains
  the loaded value with `heap_bij_inv_lookup_block_s` and frees
  that block. The two conclusions cover wrapped and contextual
  refinement.

### Encoding differences

* (2) Lines 767–804. `heap_bijUR_camera` exposes the product via
  `UCMRA.ofIsInc`. Instance search for the wrapper needs `UCMRA`
  in addition to the ordered product. The mixed-signature test
  now uses that same instance.
* (2) Lines 1156–1205. `Stdpp.AssocList` supplies the stdpp list
  concatenation and domain laws for the left-biased maps.
  `staticVal` and `localsVal` package the list lookups with their
  length bounds. No freshness assumption on function arguments
  or variable names was introduced.
* (2) Lines 1227–1278. The step rules need the state type of
  `rec_closed_filter_trans` during instance search. The default
  transparency selected the generic rule on the full sequential
  product. As with `rec_trans`, `instance_reducible` exposes that
  projection. The step relation and visible-choice assumptions
  are unchanged.

## Vertical composition of two Rec wrappers

* `dimsum_examples/rec_heap_bij_vertical2.v` lines 12–103 in
  `Examples.RecHeapBijVertical2`. `rhbv_combine` drops locations
  absent from the first map. Both cores filter the original maps.
  The projections keep old entries by left-biased union. The key
  map for `rhbv_proj_a` need only be injective on the difference.
  The two missing-key cases contradict `fresh_map_lookup_None`.
  `fresh_map_bij` handles two successful lookups. In the result
  equivalence `freshMiddleDefined` uses `fresh_map_lookup_is_Some`
  to recover the key chosen by total lookup.
* Lines 108–279. `rhbv_combine_proj` handles the old pair, rules out
  each mixed pair by freshness, and identifies the two new keys.
  `fresh_map_lookup_Some` recovers membership and
  nonmembership from a single successful lookup in each of the
  two vertical developments.
  `rhbv_recombine_a` and `rhbv_recombine_b` replace just the cores.
  `rhbv_core_b_proj_fresh` identifies new zero-offset entries.
* Lines 285–451. The single-value rules split by constructors,
  rewrite `weak_embed_pure` and eliminate incompatible pairs.
  The location case inverts the shared lookups, rewrites
  `weak_embed_exist` and adds offsets via `offset_loc_assoc`.
  `iinduction` generalizes the collections and
  the embedded resources. The proof recurses on the intermediate
  collection for composition and on the implementation
  collection for splitting. `rhbv_alloc_residual` allocates empty
  blocks on both sides of the intermediate heap and reindexes by
  `big_sepS_map_img_1`.
* Lines 457–623. `big_sepM_rhbv_core_a_b_1` proves key uniqueness
  from the two incompatible resources and uses `big_sepM_impl_rel`.
  The converse only needs the two lookup laws. `rhbv_shared_from_ab`
  uses `big_sepM_impl_weak_bupd_frame` and the two traders.
  `rhbv_shared_to_ab` uses `big_sepM_impl_bupd_ex_frame` with a
  varying middle heap and reestablishes both small invariants.
* Lines 625–784. `rec_heap_bij_vertical` installs one `satΣ` and
  three names in `mod_prepost_combine_bi`. `verticalInv` keeps
  inclusion at the environment and equality at the program.
  `verticalInit` allocates both pairs of initial heaps.
  `verticalPre` uses `verticalDisjoint` (684–693) and
  `growResidual` (714–724) before splitting. `verticalPost` extends
  the combined injection, trades the blocks and transfers both
  traders back. The discussion starting at 786 is a comment.
  The tests contract a nonempty iteration at state level one and
  combine block values in a signature containing Hotpot.

### Encoding differences

* (2) Lines 12–103. The local notation `F` expands to `fresh_map`
  with the map and set types specified. `PartialMap.filterMap` has
  the `omap` lookup law. `Stdpp.Difference` supplies total lookup,
  filter and difference lemmas in terms of `Option.isSome`.
* (2) Lines 327–418 and 457–509. The map arguments use
  `LawfulFiniteMap` as for the preceding heap proofs. The pinned
  `BI.pure_forall` is available for every `BI`, so the two
  reindexing rules need no separate pure-forall class.
* (2) Lines 511–623 and 629–677. `blockPairs` rewrites the invariant
  with an empty borrow list to the separating conjunction used in
  both folds. `verticalInit` shares one proof of satisfiability for
  the two identical initial allocations. The closure rule still
  quantifies the two states separately and requires each token.
  The product cancellation witness in `rec_heap_bij_vertical`
  applies `prod_total_core_cancelable` to both product layers.

## Vertical composition of Rec-to-Asm with a heap wrapper

* `dimsum_examples/r2a_bij_vertical2.v` lines 13–281 in
  `Examples.R2ABijVertical2`. The `r2av_` definitions and proofs
  follow the parallel `rhbv_` sequence. The combined injection
  returns integer addresses. The domain of the second injection
  contributes a zero-valued map in `r2av_proj_a`. The disjointness
  premise of `r2av_combine_proj` concerns domains.
* Lines 287–430. `r2av_combine_val` reverses the function-table
  trader before moving function inclusions. `r2av_split_val` uses
  the original orientation. For both operations the list interface
  puts Rec values first and the map interface puts integers first.
  The induction hypotheses retain the persistent trader and generalize
  both remaining collections or just the specification collection.
* Lines 431–636. `r2av_alloc_residual` allocates in the Rec-to-Asm
  heap and the implementation heap of the second wrapper.
  `big_sepM_r2av_core_a_b` again derives uniqueness from exclusivity.
  `r2av_shared_from_ab` trades the source block and the target
  memory cells. `r2av_shared_to_ab` splits the value relation,
  updates both views of the middle heap and trades both ways.
* Lines 638–817. `r2a_bij_vertical` supplies `mod_prepost_combine_bi`
  with both satisfiability signatures. `verticalInv` requires equal
  assembly-wrapper states and carries the function-table trader on
  both sides. `verticalInit` uses `r2a_res_init'` and `heap_bij_init`.
  `verticalPre` moves the stack before switching the memory trader.
  The return case applies `list_to_singleton` to the middle list
  using the length supplied by `bigSepL2_length`.
  `verticalPost` combines argument lists, trades the stack and
  reverses both traders, including the function inclusion on calls.
* Lines 819–822. `r2a_bij_vertical_N` inducts over the actual
  nesting depth. The test `after_passes` composes it with wrapper
  monotonicity. `split_args` uses both small cameras together with
  the larger module-state signature.

### Encoding differences

* (2) Lines 13–48 and 85–108. `PartialMap.filterMap` requires the
  input and output values to have the same type. `r2av_combine`
  uses the underlying `bindAlter` from locations to integers.
  `get?_bindAlter` proves the required lookup law. The zero map is
  `FiniteMap.ofSet`. Its absence test in `r2av_proj_a_lookup_Some`
  is equivalent to absence in the second injection.
* (2) Lines 333–429 and 468–635. The finite-map and pure-forall
  conventions are as in `Examples.RecHeapBijVertical2`.
  `memPairs` and `blockPairs` expose the two different block
  predicates at an empty borrow list. The private reindexing step
  in `r2av_alloc_residual` works with either camera.
* (2) Lines 642–817. The local cancellation witnesses project
  through the nested products. The player invariant and the three
  premises are named separately. `verticalDisjoint` uses the
  borrowed source permissions and `growResidual` uses
  `r2av_core_b_proj_fresh`, as at lines 706–715 and 737–746.
  Neither initial memory nor the table is specialized.

## Compiler monad and Linear Rec

* `compiler/monad.v` lines 9–139. `CompilerMonoid` packages the
  writer laws. Both list concatenation and composition preserve the
  order in `cbind`. A failure retains the current state and accumulated
  output. `cscope` keeps the state but resets output even on error.
* Lines 141–256. `run_cbind_cbind` uses the associativity field.
  `cmap_S` shifts the index by extensionality. The success lemmas
  expose intermediate states, output and results. The client `step`
  applies them around an arbitrary computation and checks all three
  components. A separate test rules out a successful run of `cerror`.
  The three computations at 259–299 end in `Abort`. Anonymous Lean tests
  check all three by reduction and exercise a failure inside a scope.
* `compiler/linear_rec.v` lines 6–113. Both forms of lookup feed
  substitution, including a `List.Forall₂` derivation for arguments.
  `var_val_is_static` feeds `lexpr_op_is_static` and `lexpr_is_static`
  discharges the function body obligation. `linear_rec_mod` uses
  `rec_trans` with mapped functions. The client checks this definition
  against `rec_mod` and substitutes an entire application.

### Encoding differences

* (2) `monad.v` lines 9–41, 63–108, 139–143. Lean supplies the
  identity and associativity classes. The error type `E : Sort e`
  covers both the empty proposition and data. For `R : Type r` the
  result `CompilerSuccess E R` lives in `Sort (max e (r + 1))`.
  Lean cannot solve `v + 1 = max e (r + 1)` for an arbitrary `e` in
  `Functor.{r,v} (CompilerSuccess E)`. The [three std++ classes](DimSum/Stdpp/Monad.lean)
  accept the actual sort of the result. The operations remain
  instances at a common return universe. Lean's `Functor`, `Bind` and
  `Pure` delegate to them at `E : Prop` and `E : Type e` separately.
  A result with a small data error still lives in `Type`. See the
  [generic and concrete tests](DimSumTest/Examples/Compiler/Monad.lean).
  `S`, the output monoid and `E` have independent levels.
  A `CoeSort` projects the carrier. The monoid is supplied by context
  in place of inference by canonical structure. `M` at 143 is local
  notation in the success lemmas. `cmap` takes the list element and
  result before the state, output and error parameters.
* (2) Lines 227–256. In place of Ltac, `open scoped CompilerRun`
  makes the primitive success lemmas available to `simp`. The list
  and function monoids are transparent abbreviations so that
  simplification can match the concrete output carriers. Proofs
  select the run by name and open a scope with `cscope_success`.
  The main pass in `Codegen` uses `cbind_success` once per stage.

## SSA renaming

* `compiler/ssa.v` lines 13–85. `ssa_var_inj` uses the middle
  separator lemma and the decimal digits theorem. `Stdpp.Pretty`
  supplies the missing decimal injectivity instance by the equal
  accumulator length induction from std++ `pretty.v` lines 13–102.
  The pass threads a counter through `state_bind` on call arguments.
  A let reserves its name before visiting either child.
* Lines 87–179. `pass_state` gives the exact number of assigned
  names. `pass_vars` uses it to shift the enumeration in later
  children. `pass_correct` uses `static_expr_ind`. Its cases propagate
  freshness with `pass_state`, use `subst_subst_map_delete` under
  a let and invoke `rec_proof_call` after traversing the arguments
  in `CallCtx`. Undefined variables still use `rec_step_Var_s`.
  `PassSim` quantifies over both filled expressions and the two
  `RecExprFill` witnesses. Instance search follows the corresponding
  left and right operands. The proof chooses the prefix of a call
  explicitly, as in the `instantiate` steps at lines 170–174.
* Lines 181–338. `pass_fn_vars` includes parameters, statics, locals
  and lets. `pass_fn_correct` applies `rec_proof`, synchronizes
  allocation, applies `pass_correct` and returns after both frees.
  `initialRenames` uses `list_to_map_lookup_Some` at the first
  occurrence and `pass_fn_args_NoDup` in the renamed map.
  The tests check both aborted computations with `cbv`, including
  repeated let names and the static that shadows a local.

### Encoding differences

* (2) Lines 29–66. As for `Rec`, the structurally recursive helper
  for the nested argument list is identified with ordinary mapping by
  `pass_mapArgs`. Lean's `List.mapIdx` uses zero-based natural indices.
* (2) Lines 118–179 and 237–334. Separate private case lemmas package
  the generalized induction hypotheses. The lookup proof shares the
  three cases by joining lists of equal length with `List.zip_append`,
  `list_to_map_app` and `map_union_assoc`. `initialBody` and
  `allSubst` prove these rewrites preserve lookup priority, even with
  duplicate original names. No source uniqueness condition is added.
* (2) Lines 1–3. Lean module mode requires a public import of Rec
  to expose its types in definitions. The Rocq file imports Rec and
  exports proof techniques. Type and constructor names remain under
  `DimSum.Examples`, pass names under `cr2a_ssa`.

## Linearization

* `compiler/linearize.v` lines 14–137. `tmp_var_inj` cancels the
  delimiter and uses decimal injectivity. `pass` emits endomorphisms
  with `cappend`. `cscope` captures branch bodies separately while
  the counter increases through both. The four expression tests and
  the function test at 392–404 end in `Abort`. The Lean client checks
  all five with `cbv` against independently written names and code.
* Lines 140–380. `pass_state_mono` uses the success lemmas and
  induction on the arguments of `cmap`. `linearIf` applies the
  monotonicity theorem to the branch skipped at execution. `pass_correct` uses `static_expr_ind`
  with the same source and destination substitutions. Loads, stores,
  binary operators and the two branch continuations use `tsim_mono_b`.
  The call case uses `tsim_mono_b_false`. `linearArgs`
  carries the already evaluated prefix, extending `List.Forall₂` via
  `lookup_var_val_mono`. `linearCall` uses `lookup_var_val_to_expr_fmap`
  and `rec_proof_call` before binding the returned value.
  `LinearSim` keeps the filled expressions in the induction motive.
  Each recursive step obtains its evaluation context by `RecExprFill`,
  apart from the explicit argument prefix at lines 354–357.
* Lines 382–455. `compiler_success_fmap_success` exposes a successful
  body and the unchanged function headers. The full proof invokes
  `rec_proof`, the allocation and label length lemmas, then
  `pass_correct` under the free context. The final lookup and both
  free rules connect the continuation.

### Encoding differences

* (2) Lines 26–28, 383–455. `Print cr2a_linearize.error` gives an
  empty inductive in `Prop`. `cr2a_linearize.Error` has the same
  sort. The [Rocq](review/Compiler.v) and [Lean](review/Compiler.lean)
  clients check its negation and the small result types of both
  error-producing passes and the full compiler. `erw` exposes the
  `FMap` operation under `Functor.map` in the four uses of
  `compiler_success_fmap_success`.
* (2) Lines 35–76 and 157–380. `pass_mapArgs` handles nested
  recursion as for SSA. Lean projects the two components of a scoped
  result. Private `Ready` and `Growth` group the four map and name
  premises and the continuation facts. Their lemmas supply the
  disjointness and bound deductions of the local tactics `prepare_goal`
  and `learn_state`. `pass_correct` exposes the individual premises
  and the filled context witness. The extra private case proofs
  generalize the recursive statements over that same context.

## Memory to register promotion

* `compiler/mem2reg.v` lines 13–236. The scoped output in `pass`
  records the value to bind after a store. The pass rejects an escaping
  address or capture of the stored variable. `pass_single_var` leaves
  the function unchanged in both cases. Tests check the four computations
  ending in `Abort` plus both errors, fallback and a function that
  promotes just one of two locals.
* Lines 239–521. `lexpr_tsim_var_val_call` threads the argument
  contexts and `opCall` invokes the heap bijection call hypothesis.
  `pass_lexpr_op_correct` distinguishes accesses to the removed block
  from those to shared blocks. In `pass_correct` a shadowing let uses
  `rec_heap_bij_sim_refl_static` for its body. The other lets and
  conditionals use `LLetM_sim` and the induction hypotheses.
  `lexpr_tsim_var_val` and `pass_lexpr_op_correct` use the same
  context instances as SSA. The argument induction nests two
  `rec_expr_fill_expr_fill` applications with a singleton `CallCtx`.
* Lines 523–768. `heap_bij_alloc_elim` splits the allocation at the
  selected index, sharing the prefix and suffix. `heap_bij_free_elim`
  consumes that private block on return. `pass_correct_refines` applies
  `rec_heap_bij_proof` with the static location invariant, binds zero
  and invokes `pass_correct` under both frees. `bindingDom` uses
  `delete_Permutation`. `envRel` distributes deletion over union and
  `localsRel` uses `iinduction` on stack variables, generalizing the
  selected index, both location lists, labels, lengths and lookup.
* Lines 772–906. A successful run uses `pass_correct_refines` and
  both other cases use `rec_heap_bij_refl`. `pass_body_correct`
  composes one `rec_heap_bij_trefines` per input local, including
  unchanged steps. The two `foldr_pass_single` lemmas preserve the
  subset and duplicate-free premises. `pass_fn_correct` retains the
  original wrapper count and static heap.

### Encoding differences

* (2) Lines 314–521 and 645–767. `OpSim` and `BodySim` express the
  local generalizations over contexts. The existing allocation length
  theorem applied to the fresh allocation supplies the length at 648.
  A private `import all` of `RecHeapBij2` shares its `staticVal`
  and `localsVal` big-separation proofs for the two matching subgoals.
  The exported types do not depend on these helpers. `Stdpp.Deletion`
  gives the list and map identities for Lean's `eraseIdx` and `delete`.

## Generating instructions

* `compiler/codegen.v` lines 15–85. `statics_offset` is the sum
  over a prefix. `s_stack_places` filters `Stdpp.map_to_list` in
  the order checked in [Order](review/Order.lean).
  `s_stack_places_insert` filters `Stdpp.map_to_list_insert`.
  The freeing proof transports the spatial conjunction along
  `Stdpp.map_to_list_perm` via `bigSepL_perm`. `Stdpp.Dedup`
  implements the last-occurrence rule of std++ `list_basics.v`
  lines 145–149 and the membership and uniqueness proofs from
  `list_relations.v` lines 155–164.
* Lines 88–295. `pass` saves R30, allocates registers and stack
  places, initializes the arguments before the locals and statics
  and brackets the body with stack pointer changes. `alloc_stack`
  probes memory and checks the guard size. `translate_lexpr` scopes
  both branches, restores the state after each and uses their lengths
  for relative jumps.
* Lines 297–385. All three `test` proofs end in `Abort`. The client
  checks every instruction and result of each with `cbv`, plus
  five error cases, last occurrence and spilling after one register.
  `ProofFixedValues` is the class of ambient parameters for the proof.

### Encoding differences

* (2) Lines 63–72 and 88–295. Lean has record update syntax for
  `CGState` and definitional structure eta. This replaces the
  `eta_state` registration for `Settable`. Binary naturals use Lean's `Nat` with explicit
  casts at integer instructions. `cput` results are bound to a
  wildcard as they return the old state.
* (2) Lines 152–169 and 255–280. Computing long programs by
  `cbv` through both `Bind.bind` and `MBind.mbind` reached Lean's
  default recursion limit on the main functions in CoroutineExample,
  IntPtrCast and Memmove. `alloc_saved` proves the first saved
  register step by unfolding `allocate_places` and reflexivity.
  `translate_let` first evaluates the operation and assignment.
  The proof splits on each result and uses associativity of list
  concatenation in the successful case. Both are `cbv_eval`
  equations on the original definitions. See the exact code checks
  in [CoroutineExample](DimSumTest/Examples/CoroutineExample.lean),
  [IntPtrCast](DimSumTest/Examples/IntPtrCast.lean) and
  [Memmove](DimSumTest/Examples/Memmove.lean).

## Code generator simulation and primitive operations

* `compiler/codegen.v` lines 387–495. The two stack pointer
  positions and the register scramble relation belong to
  `cr2a_regs_inv`. `cr2a_places_inv` records defined values, slots,
  preservation of unsaved registers and uniqueness of allocated
  registers. Its two monotonicity proofs transport the big separations
  along register preservation and stack growth.
* Lines 496–621. The local `cr2a_codegen.sim` quantifies over memory,
  last registers and frame. `iSat_end` returns to indexed simulation
  against the Rec-to-Asm wrapper. `sim_Amov` and `sim_Aadd` share
  the three steps in `simWriteReg`. `sim_Astore` uses `r2a_mem_lookup`
  then `r2a_mem_update`. `sim_Var` takes the undefined source step.
* Lines 623–785. `move_sp_correct` and `alloc_stack_correct` use
  `sim_get_sp` and `deep_to_asm_instrs_cons_inv`. The probe uses
  `r2a_mem_exists`, steps to a halted state on the guard page and
  calls `r2a_mem_alloc` only after an initialized read. Stack writes
  and `clear_mem_correct_inv` invoke `sim_Astore`. The induction
  on mapped offsets uses `cmap_S`. Both clearing proofs compose the
  register changes via `map_scramble_preorder` with
  `map_scramble_insert_r_in` at each write.
* Lines 786–936. `read_var_correct` uses `bigSepM_lookup_acc`.
  `write_var_correct` deletes the updated key and uses the injection
  condition on the remaining places. Both split registers from stack
  slots. Function addresses in `translate_val_correct` use
  `r2a_f2i_incl_single`. `save_r30_correct` composes allocation of
  one word with `write_stack_correct` to establish the first saved
  register.

### Encoding differences

* (2) Lines 560–592 and 739–763. `simWriteReg` takes the exact
  decoded instruction as a premise. The private equalities
  `emit_append` and `emit_nil` expose the list monoid to the
  simplifier.

## Register allocation and initialization

* `compiler/codegen.v` lines 938–1034. `allocate_places_correct`
  uses one stack slot for a spill or for saving the register it
  assigns. `s_stack_places_insert` controls the size in both branches.
  `submseteq_cons_l` exposes the permutation of remaining registers.
  `sim_mono_s` changes the assignment state before reapplying the
  induction hypothesis. `addSpill` and `addRegister` establish the
  two instances of the place invariant, including register uniqueness.
  In the register case the two PC writes (allocation and store)
  and the R17 write all occur in the scramble proof at 1031–1033.
* Lines 1036–1104. `initialize_args_correct` uses `r2a_args_cons`,
  `write_var_correct` and `r2a_args_mono` for the unread suffix.
  `elem_of_drop` reduces noninterference to membership in the full
  register list. `initialize_statics_correct` recurs on later
  declarations first. It strips the PC write and uses
  `map_scramble_insert_l_not_in` for the additional R0 write.
  The address for each static comes from its prefix offset. Earlier
  declarations replace later ones without assuming distinct names.
* Lines 1106–1183. `initialize_locals_correct_inv` uses the positive
  sizes from the source step for the guard probe. It composes
  `alloc_stack_correct`, `sim_Aadd`, `clear_mem_correct`,
  `sim_alloc_shared` and `write_var_correct`. `initialize_locals_correct`
  supplies a fresh allocation and passes the address bounds, sharing
  assertions and updated bindings to the continuation under `FreeA`.
  The application to the inner body infers `rec_expr_fill_FreeA`.
  The pass proof uses this rule again on entry to the compiled body.

### Encoding differences

* (2) Lines 987–1001. The std++ bridge `submseteq_cons_l` applies
  the proved `Submseteq.iff_subperm` and Lean's
  `List.Sublist.exists_perm_append` to get the same head permutation.
  `absentZip` in the initialization proofs uses the left projection
  of zip membership, which also works when a zip truncates.

## Calls, operations and control flow

* `compiler/codegen.v` lines 1185–1242. The `translate_args_correct`
  induction carries the evaluated prefix in `CallCtx`. `argWrites`
  uses the next argument register, prefix distinctness and
  `map_preserved_app`. `r2a_args_cons` combines the result.
  `call_correct` quantifies over concrete call sites outside the
  entailment.
* Lines 1243–1348. `translate_lexpr_op_correct` uses
  `read_var_val_correct` for the operands. `RecExprFill` selects
  the operand or function position and later the test of `If` or
  the bound expression of `LetE`. `opCall` invokes
  `translate_args_correct` and the call hypothesis. `opBinary` uses
  `binValue` to relate each operation on source values to its machine
  result, and `simWriteReg` for the decoded instruction. The load
  and store proofs use `r2a_heap_lookup_shared` and
  `r2a_heap_update_shared`, respectively.
* Lines 1350–1424. `translate_lexpr_correct` follows the linear
  expression induction. It reestablishes the place invariant after
  substitution under a let. `branchCode` and `skipCode` use
  `deep_to_asm_instrs_app` and disjoint consecutive ranges to
  recover the code at each jump destination. The std++ bridge in
  `Stdpp/Submap` supplies both right inclusion lemmas for map union.
* Lines 1426–1463. `restore_callee_save_registers_correct` applies
  `read_stack_correct` to each saved slot. A later restore of the same
  register uses preservation in the tail. Otherwise the tail's
  scramble bound protects the value just loaded.

### Encoding differences

* (2) Lines 1243–1424. The five cases of the operation proof use
  private lemmas with the same motive `OpCorrect`. The source
  conditional step and the first jump are factored through a
  continuation quantified over the actual branch flag and updated
  program counter. Both successors use the original induction
  hypotheses with the corresponding emitted code.

## Code generation for a function

* `compiler/codegen.v` lines 1467–1555. `sim_intro` instantiates
  `ProofFixedValues` from registers, tables, call stack and base,
  then opens satisfiability. `init_mem_statics_share` uses
  `iinduction` with `FromMathlib.List.reverseRec` for `rev_ind`.
  `fd_init_heap_snoc` supplies the last zero block,
  `init_mem_statics_app` splits off its address range and `r2a_share`
  pairs them using the prefix offset. Earlier pointers are unchanged.
* Lines 1557–1633. `pass_correct` applies `rec_to_asm_proof` to the
  static sharing invariant. It checks the table against the singleton
  function domain and uses `sim_intro`. `passBody` composes the
  proofs for saving R30, assigning places, initializing arguments,
  locals and statics, moving SP and translating the expression.
  `passSubst` reorders the substitution maps with `map_union_comm`
  only after showing the argument names disjoint from the rest.
* Lines 1634–1683. `passCall` steps through the branch with link
  and the Rec call. It supplies the call continuation with the
  argument relation and retains the place invariant for the return.
  `nextAfterCall` applies `deep_to_asm_instrs_subseteq_range`.
  At the last address `deep_to_asm_instrs_lookup_nat` would decode
  `Aret`, a one-operation instruction, where the call requires two.
  The returned saved-register agreement restores SP and the places.
* Lines 1685–1749. `passExit` moves SP back, uses
  `restore_callee_save_registers_correct` and takes the `FreeA` step.
  `r2a_heap_free_list_shared` recovers the local blocks.
  `bigSepM_toList` and `bigSepL_filterMap` recover spilled slots.
  `stack_slot_uninit_to_uninit` and `stackRanges` establish the
  bounds and total length for `r2a_mem_delete_big`. `savedAtReturn`
  checks the return value and both cases for callee-save registers.
* Lines 1751–1769. `pass_fn_correct` uses
  `compiler_success_fmap_success` and `pass_correct`. The client
  checks axioms of both theorems and the static initialization proof.

### Encoding differences

* (2) Lines 1557–1749. `CallRule` and `ReturnRule` abbreviate
  the two continuation premises
  of `rec_to_asm_proof` at the fixed parameters. `stackRanges`
  inducts on the paired address and size evidence to do the two list
  calculations together. These private factors keep the pass premises
  and the resources carried by the continuations unchanged.

## Rec-to-Asm compiler

* `compiler/compiler.v` lines 11–45. `tmp_var_ne_ssa_var` compares
  the last byte after `string_list_eq` and `string_to_list_app`,
  using `pretty_N_last` and `pretty_N_char_digits`.
  `compile_ssa` first converts the static body. `compile_linear`
  eliminates the empty error type, `compile_mem2reg` maps over that
  result and `compile` binds it to code generation with `CodegenError`.
* Lines 47–93. `compile_correct` requires compilation success, the
  decoded code map, the function entry, the table condition,
  nonnegative static sizes, the initial memory and the initial heap.
  It decomposes success with all three monad inversion lemmas.
  `cr2a_codegen.pass_fn_correct` uses `cr2a_mem2reg.NoDup_pass_fn`
  and the linearizer and SSA layout lemmas. The first
  `rec_to_asm_trefines` lifts `cr2a_mem2reg.pass_fn_correct`.
  `r2a_bij_vertical_N` removes the iterated heap wrapper.
  `fd_init_heap_ext` and `init_mem_statics_ext` transport the layout
  along `cr2a_ssa.pass_fn_statics_eq_snd`. The second wrapper step
  lifts `cr2a_linearize.pass_fn_correct` and `cr2a_ssa.pass_fn_correct`.
  Freshness uses `cr2a_ssa.pass_fn_vars` and `tmp_var_ne_ssa_var`.
  The last equality uses the static function round trip.
* Lines 95–244. Both source functions are exported under `cr2a_test`.
  The seven `test` lemmas end in `Abort`. The separate test module
  checks the seven equalities with `cbv`, including every instruction
  in the two outputs. Additional tests check an unknown callee and
  apply `compile_correct` to the recursive sum with its concrete table.
  `DimSumTest.Compiler.Pipeline.sum_refines` gets the nonempty code
  range from the checked output equality.
* The additional [behavior test](DimSumTest/Examples/Compiler/Behavior.lean)
  uses `r2a_compile_success` to identify the output for a family of
  constant functions. It proves `compiled_refines_iff` directly with
  `asm_step` and `trefines_lrefines`. For the wrapped Rec specification,
  `wrapper_refines_iff` applies `compile_correct` and proves the converse
  for this family. It reuses the [call inversion](DimSumTest/Examples/RecBehavior.lean)
  from the contextual test. See the [stack cases](review/DISCUSSION.md#the-compiled-return-value).

### Encoding differences

* (1, 2) Lines 40–44. The Ltac helper returns an empty instruction
  list on error. With an empty table, `test_fn_1` fails at the unknown
  function `f`, so that helper erases the error and can silently
  define an empty code map. The Lean `r2a_compile` is a term with
  a success premise discharged by computation for concrete programs.
  `r2a_compile_success` proves the projected code equals the successful
  result. The compiler itself preserves every failure. Callers of
  the helper must use `compile` to examine a failure. The separate
  [Rocq](review/Compiler.v) and [Lean](review/Compiler.lean) clients
  exercise the unresolved call and the 55-instruction sum. Lean
  checks that the failed projection would require a proof of `False`.

## Hotpot Rec resources

* `iris/rec_basic.v` in the examples, lines 9–47. `RecPreGS` and
  `RecGS` supply heap and function-table ownership. `rec_heap_own`
  instantiates `bi_own_own` with the heap name. The five notations
  and abbreviations use that same ownership.
* Lines 49–133. `array` changes the keys of a `map_seqZ` by the
  location offset. `array_cons` shifts indices in both directions.
  `array_insert` combines `map_seqZ_insert` and `kmap_insert`.
  `array_dom_eq` uses `dom_kmap_L` and `map_seqZ_dom_eq`.
  `zero_block_array` opens the domain and cell ownership.
  `big_sepM_array_cons` uses `array_lookup_None` for disjointness.
  The std++ lemmas in `Stdpp/Array` correspond to `fin_maps.v`
  lines 4659–4663, 4715–4732 and `fin_map_dom.v` lines 433–436.
* Lines 135–202. `rec_fn_mapsto` is sealed. `rec_fn_lookup` uses
  `rec_fn_auth_agree` to identify the table behind the seal.
  `rec_state_interp` chooses a concrete heap equality or ownership
  of its invariant. `recgs_alloc` first allocates the table, then
  the heap, and applies `heapUR_init_own`. The client `table_reopen`
  combines `dimsumΣ` and `recΣ` and retains the table after projection.

### Encoding differences

* (4) Lines 12–35, 138–139, 172–179 and 195–202. The mixed
  signature occurs in `iris/echo/echo_rec_speclang.v` lines 505–537.
  `DimSumTest/Examples/Iris/RecBasic.lean` reproduces the failures
  for `fnsUR` at signature level 2. The heap uses `ConstantG.lifted`.
  Agreement has no unit, so it cannot use that function camera.
  Iris-Lean has no CMRA instance for `ULift fnsUR`. The agreement
  resource in the signature instead lifts its argument.
  `Iris/Adapter/Agreement` uses `Agree.map` morphisms, proves both
  compositions equal to identity on all frames and reflects indexed
  validity. `agreeUp_toAgree` transports `to_fns`. There is no
  additional state or limit on the table contents.

## InteractionTrees dependency

`DimSum.ITree.Adapter` implements the portion of coq-itree 5.2.1 used
by the active development. These support modules have their own aliases
and do not count toward the 79 sources.

* `Core/ITreeDefinition.v` 24–100 → `Definition`. `ITreeF` preserves
  the return type, the silent successor and the visible event indexed
  by its response type. `unpack_pack` and `pack_unpack` identify this
  layer with the polynomial used for `itree`. `observe_go` and
  `go_observe` give the two inverse laws. `itree_coind` compares
  children for every answer, including an empty answer type.
* Lines 146–274 → `subst` through `Monad_itree`. The right summand
  in `substStep` copies the continuation after a return. `substStep_right`
  proves that this copy preserves the tree. The three substitution
  equations give right identity and associativity by coinduction.
  `iterStep_bind` yields `unfold_iter` with the required guard on a
  recursive result. `DimSumTest.ITree.Coalgebra` distinguishes an
  impossible event from `spin`, unfolds infinite repetition, and binds
  a tree returning a type in `Type 1` into a tree returning `Bool`.

### Encoding differences

* (2) Lines 41–42, 157–168 and 192–194. Lean's built-in coinductive
  predicates do not construct data. `Coalgebra.Tree` uses coherent finite
  observations from `Coinductive` at `e9b076b`. The library's `cofix`
  (`Coinductive/CoInd.lean` 249–258) ties the seed to the functor universe.
  Shrinking a tree (`dimsum/itree/small_itree.v` 33–41) needs a larger
  input. `corec` permits an independent seed level, `corec_eq` proves
  the constructor equation and `corec_same` proves agreement with
  `cofix` wherever both apply. Unfoldings use proved equalities.
  This representation supports extensional equality by coinduction.
* (2) The optional Lean `ITree/Definition.lean` 333–376 in that dependency
  gives `interp_trigger_identity` as equality. Its visible equation
  omits the silent step required by `dimsum/itree/upstream.v` 59–73.
  Only the underlying `Coinductive` library is imported. The indexed
  operations follow coq-itree, including the guard in `iter`. Lean's
  `Monad` instance covers a common result universe and explicit `bind`
  accepts different result universes.

### Equivalence and interpreters

* coq-itree `Eq/Eqit.v` 90–151 → `Adapter.Eqit`. `eqitF` inductively
  counts finite one-sided skips. Matched silent and visible steps
  go back to the coinductive relation. `eqit_body_mono` discharges
  Lean's monotonicity condition. `eqit.unfold` and `eqit.coinduct`
  expose the functional. `eq_itree_iff` identifies strong bisimulation
  over equality with equality of coherent trees. Lines 796–845 and
  1161–1198 → `eqit_trans` and `eqit_bind'`. Transitivity composes
  different return relations. `transF_aux` uses matched-step inversion
  and a second induction on the right witness for non-silent endpoints.
  `DimSumTest.ITree.Eqit` proves that divergence cannot match a return,
  a right skip fails for `euttge` and a left skip works.
* `Indexed/Sum.v` 17–27, `Core/Subevent.v` 30–72 and
  `Interp/Recursion.v` 116–158 → `Adapter.Interp`. `ReSum` resolves
  indexed injections. `callE` keeps the answer indexed by the body result.
  `Interp/Interp.v` 60–87 → `translate` and `interp`. The adapter supplies
  the instance of interpretation into interaction trees used throughout
  DimSum. It does not port the external library of arbitrary iterative
  monads. `interp_vis` follows from `unfold_iter` and `bind_bind`.
  `interp_id_h` permits the resulting extra step on the left.

## dimsum/itree/upstream.v → ITree.Upstream

* 4–86, `ITree.flat_map` through `euttge_cong_eq`. The two event
  equations apply `interp_vis` and `translate_vis` respectively.
  `DimSumTest.ITree.Upstream.read_not_strong` makes the distinction
  observable at the continuation of a Boolean read.
* 88–235, `interp_mrec'` through `interp_recursive'_call_eq`.
  `unfold_interp_mrec'` uses guarded iteration. The call case of
  `eq_itree_mrec'` applies `eqit_bind` and the sequencing theorem
  reassociates the call body with its delayed continuation.
  `interp_mrec'_as_interp_eq` uses that sequencing theorem,
  coinduction up to bind and a guard on the resumed continuation.
  `rec'_as_interp_eq` specializes to `callE` by handler congruence.
  `repeat_call_guard` tests the recursive call equation used by
  `itree_mod.v` and `itree/rec.v`.
* 239–258, `ITreeToTranslate` and its rules. The trigger rule requires
  equality of the two injections. Bind uses `translate_bind` and
  pointwise translation of continuations. The source tree is an
  `outParam`. `ReSum` need not be injective. For a particular
  preimage use `ITreeToTranslate_trigger` directly.
  [Translation.v](review/Translation.v) and
  [Translation.lean](review/Translation.lean) check the two preimages
  of a single event under an operation that forgets a tag. Arguments of the
  trigger, bind and return rules follow the pin. Lean takes the two
  premises of `ITreeToTranslate_bind` as instance arguments, so search
  recurses under the continuation.

### Encoding differences

* (2) 4–14 and 57–86. `open scoped ITreeStdppNotations` gives
  `k ≫= t` for `ITree.bind t k` and `t ;; u` for sequencing. `≫=`
  takes the continuation first and associates to the right, as on
  line 5. Lean `t >>= k` keeps its usual order. Lean `do` supplies
  single and pattern binds. `send` denotes the subevent version of `trigger`.
  `≈ᵢ` distinguishes the weak relation from Lean's setoid notation.
  `eqit_rewrite` transports through a supplied compatible predicate
  and `euttge_cong_eq` applies it. There is no global Rocq setoid
  rewrite database. Strong rewriting uses the proved `eq_itree_eq`.
* (2) 143–227. Paco's coinduction and up-to-bind proof steps use
  `coind_bind` with inductive `EqClosure` for a common prefix and
  guarded continuations. `EqClosure.step` proves compatibility by
  induction, reducing a returned prefix immediately. The recursive
  cases still have to exhibit a matching outer constructor.

## dimsum/spec.v → Spec

* 8–119, `void` through `Spec.forever`. `specF` retains all seven cases.
  `Spec.pack_unpack` and `Spec.unpack_pack` identify one observation
  with its polynomial layer. `Spec.coind_eq` proves extensionality
  from the seven matching cases. Use `Spec.substStep_right` for the
  return case of `Spec.bind_eq` and `Spec.iterStep_bind` for guarded
  iteration. `Spec.on_left` takes the left branch as a function in
  place of the parsing-only pattern and body at 95–99. `spec_inhabited`
  uses the empty universal choice.
* 122–227, `TRet` through `Equivalence_sobserving`. `TReceive` binds
  an existential reply to visibility. `test1` is the source program,
  including its repeated Boolean test. `sobserving` compares one layer.
* 229–357, `specE` through `spec_equiv_inv`. `spec_to_itree` sends
  each non-silent action to its own indexed event. `spec_equiv` is
  `eutt Eq` on those trees. `ITree.Adapter.Shallow` supplies the
  dependent comparison of responses and `eqit_inv` from coq-itree
  `Eq/Shallow.v` 21–30, 62–66 and `Eq/Eqit.v` 710–737.
  `spec_equiv_inv` uses `unfold_spec_to_itree` on both sides before
  `eqit_inv`. `specView_of_eqitView` splits both observations and
  recovers each choice domain before comparing continuations. The
  one-sided silent cases compose with `spec_eta`. The tests recover
  arbitrary domains and separate the two empty choices.
* 359–503, `spec'_equiv` through `bind_ret_l`. The properness proofs
  lift related continuations through matching events. Each uses
  `unfold_spec_to_itree` twice via `spec_constructor_equiv`. The guarded
  unfoldings use `sobserving`. `spec_to_itree_bind` coinduces after
  `unfold_bind_` and `unfold_spec_to_itree_eq`. `bind_Proper` and
  `bind_bind` consume this theorem. `unfold_forever` and `unfold_iter`
  remove only the guard with `stau_equiv`. These are the equalities
  used by `spec_mod.v` 315–340.

### Encoding differences

* (2) 21–45, 73–118 and 230–253. `spec` uses coherent observations
  at `max (b+1) e r` for state data in `Type b`. Choices are restricted
  to `Type`. The interpreter uses response indices one level above
  the state data, with `PUnit` and `ULift` for cumulativity. `EAll`
  and `EExist` retain the original choice type as data. Equality of
  the packed events yields equality of `specEventTag`, avoiding any
  assumption that equality of lifted types implies equality of their
  parameters. `DimSumTest.Spec` checks the small and large universes.
* (2) 143–188 and 288–308. A proposition used as a choice is carried
  in `PLift`. Use `open scoped SpecNotations` for `k ≫= t` and
  `t ;; u` with the same argument order as in `itree/upstream.v`.
  Lean `do` supplies the pattern bind in `test1`. `∀ₛ` and `∃ₛ`
  distinguish program choices from logical quantifiers. They accept
  mixed typed and inferred binders as at 179–180. [Binders.lean](DimSum/Binders.lean)
  expands a group into nested applications, also used in `iris/sim.v`.
  `HasEquiv` supplies `≈`. Explicit relation congruences, `Trans` and
  `spec_equiv_rewrite` take the place of setoid rewriting.

## dimsum/spec_mod.v → SpecMod

* 13–45, `spec_step` through `spec_step_mono`. Visible transitions
  have a unique successor. The universal choice passes an entire
  successor predicate and existential choice selects one answer.
  There is no transition for `STau`. `no_silent_transition` tests a
  hidden guard in front of an empty existential. All five constructors
  take the transition data in source order. Lean infers the inductive
  parameters `EV` and `S`. The `SAllS` and `SExS` answer type remains
  implicit.
* 47–225. The implementation postcondition changes covariantly in
  the progress flag and matches successors up to specification
  equivalence. The specification judgment uses a related postcondition.
  Both proofs use the corresponding steps unfolding. In the
  implementation proof, `rcases` applies the continuation to the
  result of `spec_step_mono` before the case split. Trace congruence
  uses inversion under `tall`, unchanged successor ordinals and
  `spec_step_mono`. The two `tsim` congruences use the indexed
  implementation trace and the unindexed specification trace.
* 229–340. `SpecEq` and `SpecTStep` normalize the expression.
  `SpecTStepS` and `SpecTStepI` lift to the generic step classes via
  `spec_rel_spec_elim` and `spec_impl_rel_elim`. The continuation
  instances recurse at higher priority than the stopping instances.
  The rules take the event and state types positionally at 175–184,
  200–204, 253–263, 280–300, 325–334 and 341–557. The lifts at
  264–270 and 302–312 infer those types.
* 341–559. The implementation rules invert `spec_step` via the five
  `spec_step_inv_*` lemmas and `spec_equiv_inv`. The specification
  rules construct steps from the same bind observations. The optional
  forms report no progress on successful return. `spec_test.test_spec`
  is the local program at 562–563. The goal at 564–580 was aborted.
  `DimSumTest.SpecMod.test_spec_self` is an additional Lean proof using
  `tsim_implies_trefines`, `tsim_tstep_i`, `tsim_tstep_s` and both
  `spec_rel_tsim` lemmas.

### Encoding differences

* (2) 40–225. Explicit congruence theorems carry the product relation
  `specStateRel` and the pointwise iff `SpecPredRel`. For a simulation,
  `spec_rel_tsim_l` and `spec_rel_tsim_r` apply the corresponding
  `tsim` congruence at an equivalent successor. For other continuations
  `intro_spec` introduces the related tree and retains the relation as
  a local `SpecEq` instance. Compose
  equivalences with `spec_equiv_equiv.trans`.
* (2) 229–559. `SpecTStepS` and `SpecTStepI` infer the preferred
  step. Both choices remain available to a client at a guard.
  [Rewrites.lean](review/Rewrites.lean) uses
  `spec_step_s_spec_step_no_cont` to stop at `none` and obtains
  the step with the visible event by inference. The fallback
  `SpecEq_refl` is below local instances. At a variable, Rocq
  looks for an equivalence hypothesis. Lean also has reflexivity
  there, which does not on its own yield a step. `spec_bind_sgo` uses `unfold_bind`, and the
  constructor lemmas use `sgo_proper`, the corresponding field
  congruence and `bind_ret_l`. The specification steps supply
  these equivalences to the step constructor. Implementation steps
  use `spec_step_mono` to transport a step before inversion.

## dimsum/iris/spec.v → Iris.Spec

* 5–36, `Hotpot.spec_inhabited` through `sim_gen_expr_spec_proper`.
  Both `spec_inhabited` instances give definitionally equal witnesses
  (checked in `DimSumTest.Iris.Spec`). The only evaluation context
  is unit. The expression relation is
  Spec equivalence. Unfolding the expression fixed point on both
  sides leaves the relation on the initial expression to transport.
  Two derived rules, `sim_gen_spec_bind_bind` and `sim_gen_spec_bind_ret`,
  specialize that congruence to sequencing. The Echo programs,
  Buffer, source linking and wrapper clients use both with `iapply`.
* 41–112. `sim_gen_TVis_strong` goes through `sim_gen_expr_steps`,
  `sim_gen_step_end` and `ts_step_dem`. `sim_gen_TVis` keeps the
  state and module resources across the switch. `sim_gen_TGet` uses
  the first conjunct and `mstate_var_merge` to identify the current
  state. `sim_gen_TPut` additionally uses `mstate_var_split` for the
  updated state. The proofs use the corresponding `spec_step_inv_*`
  lemmas and resume the expression with `sim_gen_expr_spec_proper`.
* 114–328. For universal choice the target picks one successor
  and the source handles all. Existential choice reverses these
  obligations. The target pays the ordinal later. Derived rules use
  `sim_gen_expr_spec_proper` with the bind equivalences, then the
  four constructor lemmas, including the empty answer types.
  The source's four aborted generic statements (181, 203, 251, 275)
  contribute no theorems.

### Encoding differences

* (2) 7–23 and 68–110. `MStateG` stores values at the module state
  level. `S` lives below that level and Lean has no implicit
  cumulativity. `MName.up` retains the same ghost name and
  `spec_state` packages `ULift.up s` at the level of `spec_trans`.
  The read and write proofs recover equality with `ULift.down`.
  `DimSumTest.Iris.Spec.alloc_split` checks the `mstate_var_alloc`
  and split sequence at `dimsum_examples/iris/echo/echo_rec_speclang.v`
  27–29 and 272–274 on unit and two integer buffers. `read_write`
  uses both rules in an expression proof. The full Echo proofs
  follow under `Examples.Iris.Echo`.

## dimsum_examples/iris/rec.v → Examples.Iris.Rec

* 9–114. `rec_mod_lang` composes evaluation contexts in reverse order.
  The three context rules preserve the distinct contract shapes.
  `rec_hoare_wand` transports both conditions. The two `TCallRet` rules
  reassociate Spec binds, switch on the outgoing call and receive a
  direct return. See `iris/rec_src_linking_example.v` 139 and 214.
* 116–392. The raw rules derive the call and return cases from
  `RecvCallS` and `RecvReturnS`. `rec_det_step` factors out the repeated
  `sim_gen_step_end` and `ts_step_det` proofs. `sim_gen_rec_Call_external`
  uses the absence of the function in the table, merges the two halves
  of the waiting state and resumes the suspended expression only on the
  specified return. Both waiting introductions use the raw rule.
* 395–691. The target rules invert an arbitrary step. The source ones
  exhibit a step and handle all successors via `sim_src_rec_head_wp`.
  In `sim_src_rec_Load_block`, `heapUR_lookup_block1` yields the
  value. `big_sepM_kmap_intro` reindexes the points by offset,
  `bigSepM_lookup_acc` opens the selected cell and its continuation
  restores the block before returning. Calls retain the distinct
  arity and label obligations. Allocation
  specializes only to default labels. Both sides use `heapUR_alloc_list`
  and bind the body in a `FreeACtx`. The target chooses a successor via
  `heapUR_free_list`. The source derives the domain equalities for the
  given successor via `heapUR_free_heap_free_list`. See `iris/buffer.v`
  235–251. `rec_continue_call` shares the expression elimination, table
  agreement, return transition and state switch in 375–391, 523–539
  and 674–690.
* 694–934. `rec_link_recv_eq` specializes the generic receive switch
  using the link filter. A call checks the left set first. Return
  dispatch pops the indicated side from the stack. The last eight
  rules use the four simple link lemmas and compute `rec_link_filterF`.
  See `iris/echo/echo_rec_speclang.v` 143–239. The extra Lean clients
  `write_read`, `let_add` and `overlap` check both polarities and
  dispatch when both sets contain the name.

### Encoding differences

* (2) 116–198 and 933–934. `rec_wait_event` abbreviates the repeated
  match on the incoming event. Ordinary proofs use `rec_waiting` and
  `rec_link_recv_switch` through their rules after `[irreducible]`.
  They remain available to explicit unfolding. The source repeats the
  latter name in its opacity declarations.

## dimsum_examples/iris/asm.v → Examples.Iris.Asm

* 9–165. Registers use full fragments of a ghost map under an
  existential submap with total lookup agreement. `reg_col_NoDup`
  deletes the two candidate occurrences and uses exclusivity.
  `asm_reg_auth_scramble_update` uses `iinduction` on that
  duplicate-freedom evidence (`List.Pairwise`). Each update uses
  `map_scramble_insert_l_not_in`. See `iris/rec_to_asm.v` 549, 588.
* 166–429. The instruction table is persistent agreement as in
  `rec_basic.v`. The lookup proof for deeply embedded instructions uses
  `deep_to_asm_instrs_lookup_nat`. `learn_regs_reg` rules out a duplicate
  fragment, `learn_regs_elim` consults the authority, and
  the clients apply `learn_regs_reg` to each named register assertion
  before `learn_regs_done`.
  Both register reconstruction rules use `big_sepL_impl_frame`. The
  accessors permute by `submseteq_app_difference` and keep the unused
  registers. See `iris/echo/echo_progs.v` 446–473.
* 431–738. `asmgs_alloc` allocates the table, empty memory and exactly
  the requested registers. `sim_gen_asm_init` uses the raw waiting rule,
  allocates memory and merges the state before entering the expression
  proof. The jump rules distinguish missing instructions. The write
  rule uses the additive conjunction to learn a register predicate
  while retaining ownership for the update. Both memory rules invert
  `asm_step`, including the uninitialized case. `sim_tgt_asm_Syscall`
  uses `sim_gen_step_end` for both switches and updates R0 on return.
* 740–894. Dispatch is left-biased for jumps and remembers the calling
  side for system calls. See `iris/echo/echo_asm_speclang.v` 53–55,
  159 and 247. `DimSumTest.Hotpot.Asm` checks inference of a two-register
  predicate and a PC increment through `sim_gen_asm_WriteReg`. It also
  elaborates both triple notations with the map notation in scope.

### Encoding differences

* (4) 15–35, 48–58 and 431–447. The pin's `Iris.GhostMapG` requires a
  signature with first universe zero. `DimSumTest/Examples/Iris/Asm.lean`
  checks the failure on `combined`, whose three levels are two, and
  checks all three preconditions on the same signature. The local
  `Iris.Adapter.GhostMap` uses the pin's `HeapView` over agreement on
  discrete values, with `ConstantG` transporting ownership to the
  larger signature. Allocation uses `update_big_alloc`. Full update
  uses `update_replace` with `map_insert` in place of the pin's
  delete/insert detour. Only the operations used by this file are
  adapted. The instruction table uses the agreement adapter from Rec.
* (2) 423–429 and 462–473. For register lists, the proof mode's
  `iapply` passes each fragment directly. Both languages' triple macros use
  the existing map delimiter tokens, which also fixes the Rec macro
  when `Iris.Std.PartialMap` is open. Use a single pair binder with
  projections for a pair-valued assembly postcondition.

## dimsum_examples/iris/rec_to_asm.v → Examples.Iris.RecToAsm

* 14–252. `exchange_block` and `exchange_cells` name the two iterated
  assertions in `r2a_exchange_rem`. The list of borrowed provenances
  has no duplicates. The heap broker tracks outstanding cell loans.
  The return rule uses the index of the unique matching provenance to
  leave the other blocks unchanged. Allocation excludes all borrowed
  blocks when selecting a fresh provenance. Free requires that none of
  the loans mention that provenance. Both use `memUR_trade_ptsto_big`.
  See `iris/buffer.v` 695 and 746. `r2a_exchange_close` performs
  `iinduction` on the borrowed list under `sat γ`. It destructs the
  embedded block at each head, returns it via `r2a_in_inj_return0`
  and passes the shorter list's uniqueness proof to the induction
  hypothesis.
* 254–435. `probe_stack` and `release_stack` perform the memory trades
  inside the expression proofs. On success `probe_stack` retains the
  memory lookup witness. The prologue uses `sim_gen_step_end` and
  `ts_step_det` for `SReadMem` and updates R9 with
  `asm_reg_mapsto_update`. On a guard hit the target takes `SReadMem` to
  `AHalted` and the next step is impossible. The register rules then
  implement the two PC increments and stack adjustment on the live
  path. The three code segments are submaps of the same `asm_fn`.
  `deep_to_asm_instrs_Some` bounds the addresses in the disjointness
  proofs. `asm_fn_lookup_None` negates `in_dom_asm_fn`.
  `asm_fn_asm_instrs_auth` (418–433) retains the surrounding
  `DimsumGS` parameter even though the splitting proof only uses
  `AsmGS`. It is applied twice in `EchoAsmSpeclang`.
* 437–605. Both incoming rules use `prepost_waiting_tgt_intro` and
  `close_exchange`. On return `reg_col_lookup` recovers SP and
  `learn_regs_elim` applies `learn_regs_reg_col` to the saved registers.
  `reg_col_construct` then reconstructs the touched register collection
  from its individual points and the authority. Both outgoing rules
  use `sim_tgt_prepost_out` with `asm_reg_auth_scramble_update`.
  `split_touched` applies `reg_col_app` and `reg_col_split` to separate
  R0, R30 and PC from the temporaries. The outgoing call checks each
  argument lookup against `r2a_args_pure`, including the register
  index. The return proof uses `bigSepL_mono` and
  `map_preserved_elem_of_eq` on each saved register. See
  `iris/wrapper_test.v` 362, 422, 496.
* 607–776. Stack conversion trades the guard map and the live sequence
  separately. A failed bound in `asm_mem_stack_alloc` opens the guard
  entry via `bigSepM_lookup_acc` and contradicts `memUR_lookup`.
  `asm_mem_stack_store_below_sp` uses the same halted branch
  as the probe. The live branch uses `ts_step_det` for `SWriteMem`
  and `memUR_update`. See `iris/buffer.v` 381, 400 and 437.
* The extra `initialize_stack` client allocates Rec and Asm with
  `recgs_alloc` and `asmgs_alloc`, uses `sat_alloc_open` on
  `r2a_res_init` and transfers the initialized stack into assembly.

### Encoding differences

* (2) 264–371, 437–605. The pinned proof mode needs an explicit
  persistence instance for the instruction map. It follows by unfolding
  to the existing map instance. Search for `CoreCancelable` on the
  nested wrapper product fails even though it succeeds on each factor.
  `rec_to_asmUR_core_cancelable` composes `prod_total_core_cancelable`
  three times. The wrapper still discharges the cancellation premise of
  the generic handler. Stack sizes and frame lengths use `Nat`, with
  signed offsets and address comparisons in `Int`.

## dimsum/itree/events.v → ITree.Events

* 8–161. The four state actions, the choice operators and visible events
  use `send` and `ITree.bind`. Translation instances use the equality
  of the two injections at the reply type. The test injects into
  `callE Nat Nat +' moduleE Nat Nat`, as in `itree_mod.v` 653–661.
  A second test rejects a different injection into a duplicated sum.
* 163–240. `moduleE_eq_itree_inv` specializes `eqit_inv` by eliminating
  equality of replies and then equality of their events. The view
  distinguishes all six event constructors, including heterogeneous
  choice continuations. See `itree_mod.v` 709–830.
* 242–337. All four shrinking instances reconstruct the original event
  and continuation. The two branches of a sum use the corresponding
  component law. `step` includes the original option failures, empty
  choices and trailing visible event.

### Encoding differences

* (2) 8–161. Replies use `PUnit` and `PEmpty` at the state witness
  level. A propositional choice uses `ULift (PLift P)`. Its inhabitant
  supplies a proof by two projections. The choice over an empty type
  still has no possible reply. The option postfixes are `?ᵢ` and `!ᵢ`
  because Lean uses unspaced punctuation in identifiers.
* (2) 28–52, 89–143, 152–158. `TCEq` search on direct composition
  failed at the recursive-call injection in `DimSumTest/ITree/Events.lean`.
  An explicit lambda and a reducible `ITree.subevent` expose the two
  projections during instance search. Action definitions retain ordinary
  transparency for proofs. They do not unfold during instance search.
* (2) 238–319. Lean does not cumulatively embed a smaller reply type in a
  larger universe. `ShrinkEvents` records the reconstructed reply type
  and the projection to a small reply. The built-in sums combine these
  maps. The state, choice and visible instances use identity maps.
  `small_events_roundtrip` packages the equality at the original reply
  type, event and reply map. This is the instance of 249–251 with
  `Y := X`, `k := id` and `f` the dependent tuple constructor.
  `small_events_eq` recovers the law for every result universe by
  applying the chosen handler to that tuple.

## dimsum/itree/small_itree.v → ITree.SmallITree

* 12–87. `itreeF` has return, silent and small visible cases. The
  carrier wraps the final coalgebra for `small_events E`.
  `go_observe` and `observe_go` prove the constructor and destructor
  inverse. `from_itree` and `to_itree` use the two guarded maps with
  the source unfolding equations. As in the pin's `Local Set Implicit
  Arguments` section, the round trip and the four relation conversions
  infer the trees. `from_to_itree` uses `eqit_coind`
  and `small_events_eq` on the visible branch.
* 89–160. Both equivalence and `⊒` are induced by `to_itree`. Only
  the source-to-small-to-source round trip is required. The proper
  lemmas, equivalence and preorder use the respective `eqit` laws.
  The large-reply client shrinks a sum of events replying with
  `ULift.{1} Nat` to a tree of type `Type 1` replying with `Nat`.

### Encoding differences

* (2) 161–168. The second Rocq `Check` leaves a `ShrinkEvents`
  metavariable. Import `dimsum.core.itree.small_itree` and
  `dimsum.core.universes` and try `Definition embed : TypeState :=
  itree choiceE nat.` The pin reports `State < Ordinal` and
  `Ordinal ≤ … ≤ itree.u2`, the return universe. The Lean test fixes
  the same levels with `ULift.{2} Nat`, a state at level one and
  reply types at level zero. It verifies that synthesis fails there.
  The universe-polymorphic Lean library also supports a lower return
  universe. The test checks this extra case separately.

## dimsum/itree_mod.v → ITreeMod

* 15–57. `itree_step` has all seven rules, including yield and
  a predicate of successors for angelic choice. Each continuation
  precedes the state as in lines 16–36. [A positional call](DimSumTest/ITreeMod.lean)
  checks `@IDemonicS` including the reply type and witness.
  `itree_mod` shrinks the initial tree. `itree_vis_no_all` inverts the step with `cases` to isolate the visible case.
* 92–365. `steps_impl_itree_equiv_mono` and `steps_spec_itree_equiv_mono`
  use well-founded induction on their respective least fixed points.
  `stutter_ind` handles finite skips of the larger tree.
  `matched_step` inverts the matching observation with
  `moduleE_eq_itree_inv` and transports each continuation by
  `supseteq_from_itree`. It keeps the same witness at a demonic
  choice and handles each witness at an angelic one. The specification
  proof reverses that match. Visible transitions use `steps_spec_step_end`.
  Silent transitions use `steps_spec_step` with either `steps_spec_end`
  or the induction hypothesis. The order is one-sided in both results.
* 423–476, 498–693. `itree_mod_rel`, `itree_mod_impl_rel` and the
  proper lemmas transport postconditions. The continuation classes
  distinguish `≳` and `≅`. Recursive calls use `interp_recursive'_call_eq`
  and `tau_euttge`. Non-call events use `ITreeToTranslate`,
  `interp_translate` (InteractionTrees 5.2.1, `InterpFacts.v` 295–310)
  and `interp_trigger_h_ge`.
* 695–1007. Both sides use the source choice polarities, including
  empty choices and option failure. The specification proofs for
  `UB`, `assume` and `assert` use `steps_spec_step_end` with
  `IAngelicS` or `IDemonicS` after unfolding the trigger. The
  inversion helpers use `moduleE_eq_itree_inv`. `DimSumTest.ITreeMod.test_itree_self`
  completes the tactic sequence for the aborted goal separately.

### Encoding differences

* (2) 1–15. `void` is the `Empty` abbreviation shared by
  `ITree.Upstream` (InteractionTrees `Basics.v` 46) and `Spec`
  (line 9). Sharing the name avoids exporting `Spec` from `ITreeMod`.
* (2) 593–693. A Rocq `Hint Resolve` can search for a final premise
  given by an arrow. Lean calls instance search for a bracketed
  argument. Both recursive bind rules and `itree_tstep_interp_rec_inr`
  use that form, after the explicit result tree and flag. See
  `echo_effect` in `Examples/Iris/Pseudo.lean` for the non-call case.
* (2) 498–585. [Rewrites.v](review/Rewrites.v) and
  [Rewrites.lean](review/Rewrites.lean) check stopping at a return
  and continuing to an event. To reassociate a nested bind, use
  `itree_tstep_bind` or `itree_tstep_eq_bind` directly. Inference
  simplifies the inner return first. `sim_gen_itree_norm` takes
  the `ITreeTStepEq` premise as an instance.
* (2) 471–476, 498–520, 963–981. `intro_itree` introduces the
  related successor and a local `ITreeModEq` witness.
  For an existing `h : x ⊒ ↓ᵢt`, use `haveI : ITreeModEq x t := ⟨h⟩`
  or call `tac_itree_step h` for a single step on that tree.
  The latter infers its two trees, the small tree and the
  `ITreeTStep true` premise. The caller can also supply `ht` by name.
  [Tests](DimSumTest/ITreeMod.lean) include two independent trees.

## dimsum/iris/itree.v → Iris.ITree

* 5–64. `ITreeGS` supplies an interpreter, three injections, five
  interpretation laws and the state predicate. The three injections
  are instances below the structural `ReSum` instances. The effect
  rules and Pseudo use them by inference. `DimSumTest.Iris.ITree`
  checks each projection and the priority of a direct sum injection.
  `itree_mod_lang` relates a small tree to the interpretation bound to the concrete
  continuation. `sim_gen_expr_itree_proper` and `sim_gen_itree_norm`
  require strong equality. Weak equality does not suffice for a
  postcondition that distinguishes silent steps.
* 66–101. `sim_gen_itree_bind` uses `sim_gen_expr_ind` with the
  quantified continuation from line 71. `bind_rel` rewrites by
  `interp_bind` and associativity on both branches of `sim_gen_wand`.
  Clients use `iapply sim_gen_itree_bind` and
  `iapply sim_gen_itree_norm` directly.
* 105–259. `sim_gen_Tau` and the strong visible, get and set rules
  use `ts_step_dem`. `interp_effect` specializes the trigger equation
  with its trailing `Tau`. `sim_gen_modify_state` simulates get,
  silent and set in sequence. The `itree_step_inv_*` inversion proofs
  are shared with `ITreeMod`.
* 261–397. Angelic and demonic choice split on the side with opposite
  quantifiers. Empty, assume and assert rules apply the choice rules
  through bind and normalization. `DimSumTest.Iris.ITree` uses the
  trigger interpretation from `dimsum_examples/iris/pseudo.v` 630–637.

### Encoding differences

* (2) 31–50, 66–101. Annotating `mtrans` by `itree_mod_lang`
  recovers the expression language for `WP`.
  In `sim_gen_itree_bind` the handler precedes both return types,
  so its type uses `itree_trans EV S` directly. The two judgments
  specify `itree_mod_lang R` and `itree_mod_lang U` explicitly.
  Both are instances of `sim_gen_expr`, the expansion of `WP`.
* (2) `iris/expr.v` 360–374 and `iris/itree.v` 31–46, 66–101.
  The handler in `sim_gen_rec_call_ext` (`dimsum_examples/iris/pseudo.v`
  203–227) is for a computation returning a value. The bind rule
  exposes an expression that returns a value and a heap. If instance search infers
  the language from the handler first, `imod` rejects the silent switch.
  The scoped low-priority `Hotpot.elim_modal_switch_None_itree` matches
  the handler on `itree_trans` and lets the expression supply the return
  type. Its proof is the original `elim_modal_switch_mod_all_None_sim_gen_expr`.
  See [`silent_before_bind`](DimSumTest/Iris/ITree.lean) for a smaller
  example with `Unit` and `Nat`. Removing the instance also breaks
  `sim_echo_itree_spec` in `dimsum_examples/iris/pseudo.v` 642–678.

## dimsum/pseudo.v → Pseudo

* 8–124. `sel_check` and `sel_select` use angelic choice.
  `sel_checkI` and the side-dependent introduction and wand lemmas
  give their expression rules. `Inj Eq And` expresses uniqueness
  of successful replies. Failure requires excluding every possible
  success.
* 127–230. `InState` contains the getter, modifier and exactly the
  read-after-modify equation. `InStateGlobalPreG` keeps the finite
  namespace table and its pairwise disjointness condition.
  `ins_col` filters on the encoded namespace. `ins_state_interp`
  holds the other half of every stored value.
* 231–379. `ins_names_alloc` inducts by fresh insertion, allocates
  and splits state variables. `ins_col_open` uses `bigSepM_delete`
  and `big_sepM_impl_strong'`. Closing uses `bigSepM_filter` and
  reinserts the component. `ins_interp_set` merges the two halves,
  writes the new value and uses `ins_global_disj` for all other
  entries. `ins_init` separates the halves again and supplies
  membership evidence per entry. The get and set rules use
  `HasInsStateInterp` and the Hotpot tree rules.
* 382–451. `PseudoFn`, `pseudo_wait_body`, `pseudo_wait`,
  `pseudo_sem`, `pseudo_itree` and `pcall` retain both dispatch
  branches. As noted upstream at 413–417, internal calls ignore
  the reentry flag. No syntactic/semantic linking equivalence is
  claimed. `pseudoGS_itreeGS` uses `recursive'` on this very body.
* 457–580. `sim_gen_pseudo_call'` uses the recursive interpretation
  equations. `sim_gen_pseudo_init` applies `sim_gen_expr_elim` and
  handles the empty selector on both sides. `pseudo_waiting_intro`
  unfolds one iteration and splits on returning or accepting a call.
  The external and internal proofs use `sim_gen_sel_select_None`
  and `sim_gen_sel_select_Some` respectively.

### Encoding differences

* (2) 14–23, 382–430. Lean indexed sums require one reply universe.
  `pseudoE` takes the event and state types at that level because
  `demonic EV`, `callE _ EV` and `get_state` must all be available.
  Selectors and the waiting loop choose `ULift Bool`.
  `ts_ex_all_lift_bool` proves the two-branch rule from
  `ts_ex_all_bool` and both projections. Rec and Echo use level zero.
* (2) 160–379. A component can live below the universe of the
  packaged module state. `InStateLift` makes inclusion explicit with
  two inverse laws. `inStateLift` uses `ULift` at any common upper
  bound. The component universe is a parameter of the namespace
  table. Mixed levels can be brought to that bound before building
  the table. `ins_interp_get` uses `down_up` after `mstate_var_agree`.
  `DimSumTest.Pseudo.single_update` and `upper_get` exercise smaller
  and state-sized components against the same signature. Lean
  needed explicit universe arguments at `HasInsStateInterp` in the
  latter.
* (2) 171–212. `InStateG` uses a namespace as input and infers
  its invariant from the global table. A component alone cannot
  identify a unique namespace. See the two legal entries in
  [Clients.v](review/Clients.v) and [Clients.lean](review/Clients.lean).
  [Pseudo](DimSumTest/Pseudo.lean) uses `(n := n)` to select an
  entry and checks the resulting assertion.
* (2) 433–449. The event and state types alone do not determine
  which `F` to interpret. With `F` as a plain input to `PseudoGS`,
  Lean rejects `pseudoGS_itreeGS` because `F` is still a metavariable
  at the `PseudoGS GF F` premise. A `semiOutParam` permits inference
  from a local table and respects an explicitly selected table.
  Both `pseudogs_ins_globalg` and `pseudoGS_itreeGS` are instances.
  `DimSumTest.Pseudo` checks resolution at two component universes
  and explicit selection with two tables. The Rec and Echo proofs use
  inference. `pseudo_mod_lang F` names the language for a given table.
  In `pseudo_waiting_intro` a nested bind returns `Unit ⊕ EV` inside
  a computation returning `EV`. At this point Lean cannot infer the
  return universe from the handler. `iapply sim_gen_itree_norm ts
  (Unit ⊕ EV)` gives the result type of the inner computation.
  The next application outside the bind uses `EV`.

## Rec over Pseudo (`dimsum_examples/iris/pseudo.v`)

* Lines 9–64 package a function map as a `PseudoFn` over calls with
  the default labels. `erreturn_sel_inj` recovers the result and
  heap from a return. `rec_call` assumes the supplied heap relation,
  then installs the incoming heap.
* 67–224. `PseudoRecGS` selects the heap component by namespace.
  `sim_gen_rec_pfn` runs a selected body. `rec_pseudo_waiting_intro`
  handles a reentrant call during a wait. The external and internal
  rules keep the two branches of `sel_select` separate.
* 225–345. The heap rules combine component tokens with `heapUR_inv`.
  `sim_gen_rec_store_big` uses domain equality, `sim_gen_rec_alloc`
  returns a fresh zero block. The source rules also cover arbitrary
  heap replacement and a validity assertion. The test `write_read`
  passes the invariant and updated cell to a second expression in
  both polarities.
* 352–557. Both trace proofs use `tsim_remember` on the two directed
  comparisons to the loop heads. The implementation makes the
  existential choices. In the reverse proof `echo_external` excludes
  both internal dispatches, and the source cannot reenter while
  awaiting a result. Only the last return goes back to the induction
  hypothesis. These proofs compare the variant with equal heaps and
  `ub = false` to `echo_itree`. Both proofs step the waiting loop
  with `itree_tstep_interp_iter`. For `getc` and `putc`, search
  under the bind uses `itree_tstep_interp_rec_call`, the silent
  step and `itree_tstep_rec` before `sel_select`. The last step on
  either side reinstates its directed hypothesis.
* 563–682. `sim_tgt_echo_spec` and `sim_src_echo_spec` apply the
  external-call rule twice. The source can replace its heap before
  each call. Its final `UB` explains the unrestricted postcondition.
  `sim_echo_itree_spec` unfolds one iteration under the plain trigger
  interpretation and consumes the guarded recursive continuation.
* 690–776. `echo_pseudo_refines_echo_pseudo_spec` switches suspended
  handlers on each event. The two component tokens are distinct and
  the heap invariant uses one shared name. `echo_io` allocates them
  with `heapUR_init_own` and two uses of `ins_init`.
  `echo_pseudo_refines_echo_pseudo` uses `sim_io_adequacy'` on
  `dimsumΣ ++ recΣ`. This last comparison has an I/O wrapper on the
  target. The target imposes no heap relation, the source checks
  equality after each call and ends in `UB`.

### Encoding differences

* (2) 403–472, 486–555. Rocq step search unfolds definitions under an
  interpreter. With the named program still folded, the first
  `tstep_i` on the Pseudo side in Lean selects the generic fallback.
  Both proofs unfold `pseudo_wait` in the tree while keeping
  `pseudo_sem` in the recursive handler. Most steps use `intro_itree`.
  At a Boolean branch, `dsimp only` computes with `echo_if_false`
  or `echo_if_true` before `intro_itree`. Rewriting propositions
  with `simp` here would change the next iteration's `assume (true =
  true)` to `assume True`, breaking the definitional match at the
  loop head. At 417, 441, 464 and 498, 525, 548, each update
  uses `ITreeToTranslate_modify_state`. A `conv` focused on
  `modify_state` unfolds the translated update, keeping the next
  update in the continuation folded. Unfolding under every binder
  would skip the corresponding translation step after a return.
  Both directions use the ordinary `ITreeTStep` instances.

## Echo programs (`dimsum_examples/iris/echo/echo_progs.v`)

* Lines 13–159. The Rec definitions call `getc` and `putc` and
  recur. The four Spec programs retain the order of the choices
  and the suffix check in the buffered version. In
  `echo_rw_spec_prog` the read length has type `Nat`. In
  `read_hoare` it has type `Int`, with coercion on the length of the
  array. Check with `Set Printing Coercions.` and `Print` on each.
* 166–260. `NR_READ` and `NR_WRITE` have Rocq aliases with their
  leading double underscores. `write_args` checks register 8 for 64
  and register 0 for 0, as in the code even though the comment on
  line 181 says 63. `syscall_sites` in the test checks the translated
  instructions at 1006 and 1107. `echo_syscall_spec_prog` retains
  the return address exclusion and a stack submap.
* 263–321. `echo_rw_pseudo` checks the arguments, validates both
  locations and asserts equality of the loaded values. The two
  `putc` variants assume the argument shape and use the Pseudo
  allocation and store operations.
* 326–446. The triples use `rec_hoare`. `sim_echo` applies
  `bi_loop_ind_fixed` at a variable postcondition. `sim_getc`
  and `sim_putc` bind the let contexts, pass the singleton array
  to the environment and use `heapUR_ptsto_uninit_block` before
  freeing. `zero_block_array` supplies the initial array.
  `array_one_kmap` applies `big_sepM_kmap_intro`, `bigSepM_singleton`
  and `offset_loc_0` to move in both directions between the array
  and its cell. `EchoProofs.close_cell` packages the freeing step.
  The other clients at `echo_rec_pseudo.v` 68, 87, 93, 111 and 226,
  `echo_rec_speclang.v` 228 and `rec_src_linking_example.v`
  149, 154, 211 and 223 use `EchoProofs.single_cell` for the rewrite
  via `array_singleton`.
* 447–602. `sim_getc_asm`, `sim_putc_asm` and `sim_read_asm`
  use instruction lookup, register learning and `sim_tgt_asm_Syscall`.
  The first two stop before the epilogue. The last follows `Aret`
  through register 30. The source has no companion write wrapper
  proof.
* 604–709. `sim_putc_spec_prog` and `sim_putc_buf_spec_prog` use
  fixed-body induction on the supplied loop. The flush branch
  allocates an array and checks equal domains before
  `heapUR_update_big`. The append branch leaves the new value at
  the head of the list. The loop premise for a flush gives the
  array to the write contract without requiring it back (703).
* 711–859. `sim_echo_rw_spec_prog` reuses the values supplied by a read
  at the write boundary, possibly at a different location.
  `sim_echo_rw_buf_spec_prog` updates the two histories separately.
  It applies `sim_src_TAssert` to the extended suffix proof for reads
  and to the caller's suffix proof for writes. `sim_gen_spec_bind_bind`
  and `sim_gen_spec_bind_ret` apply `sim_gen_expr_spec_proper` to `bind_bind` and
  `bind_ret_l`. Only `unfold_forever` expands the head of a loop.
* 861–923. `sim_echo_syscall_spec_prog` checks the entry assumptions,
  updates the memory resource with a same-length read and uses
  `memUR_lookup_big` for the submap required by the write.
* 925–1037. `sim_echo_rw_pseudo` keeps the two missing-function
  hypotheses even though the loop supplies proofs for the calls.
  `sim_src_rec_valid` and `sim_gen_rec_load_strong` supply the cells
  used to justify the assertion. The two Pseudo `putc` rules pass
  updated cells to a call proof, and update the buffer token only in
  the buffered program. They use the same interpreter and heap rules
  as `sim_src_echo_spec`. Rocq generalizes the enclosing `dimsumGS`
  from 372 and the second one at 926. The three rules keep both
  arguments. `About sim_putc_pseudo.` shows that the handler uses
  `dimsumGS1`. `DimSumTest.Examples.Iris.Echo.EchoProgs` checks that
  changing the first argument preserves the rule type.

## Rec against Spec (`dimsum_examples/iris/echo/echo_rec_speclang.v`)

* Lines 18–111. `linked_prog` combines the three Rec definitions.
  `full_rec_refines_echo_rw` starts the two languages with
  `sim_tgt_rec_init` and `sim_gen_expr_elim`. It consumes
  `sim_echo_rw_spec_prog` and `sim_echo`. The shared `invoke` rule
  opens just the outer triple. `echo_coind` applies `bi_loop_coind`
  with the suspended source loop and the pending I/O token.
  `rec_hoare_wand` uses both `sim_getc` and `sim_putc`. The length
  and map equations from the read force the single value used in
  the write. At 93 `heapUR_lookup_big` derives the pure submap
  fact. The proof passes both resources directly to the source,
  as at 94.
* 116–248. `small_linked_prog` omits `putc`. `smallLinkedModule`
  fixes its state universe at the level of Spec. In
  `echo_linked_putc_refines_echo_rw` the initial split and merge
  via `sim_gen_link_alloc_state` and `ready_rec` give the left
  handler to `sim_tgt_rec_init`. The right handler resumes
  `sim_putc_spec_prog`. The loop carries `Γ_link_in` at stack
  `[none]` and both suspended loops. The external read returns
  left. The internal call routes right, the write returns right,
  then the internal return goes left. These use the corresponding
  `rec_link_*_handler_*` and `rec_link_recv_intro_*` rules.
* 253–394. `echo_linked_putc_buf_refines_echo_rw_buf` maintains
  `rb = pbuf ++ wb`. A read prepends one value. The buffered
  program's universal Boolean choice either flushes the full
  pending prefix and clears it or returns immediately with the
  value prepended. The source chooses the matching read or write
  branch using `bi_loop_unfold`. The stack discipline is unchanged.
* 396–495. `full_rec_refines_echo_rw_buf` uses the same source
  with equal histories at each loop entry. Each read is followed
  by a singleton write, so each suffix check has empty witness.
* 501–541. All four `trefines` results use `sim_io_adequacy` with
  the combined DimSum and Rec signature, `recgs_alloc` and their
  respective logical simulations. They use the unwrapped targets.
  The Lean client checks the fourth statement outside the section
  without any ghost parameters.

## Rec and Pseudo (`dimsum_examples/iris/echo/echo_rec_pseudo.v`)

* Lines 17–115. `full_rec_refines_echo_rw` runs the three Rec
  functions against `echo_rw_pseudo heapI true`. The admissions
  of a call and the out-of-module lookup proofs come from the
  singleton function map. The proof uses `sim_gen_rec_pseudo_init`,
  `rec_pseudo_waiting_intro` and `sim_echo_rw_pseudo` with the
  initial state and heap token. On the call out to read,
  `sim_gen_rec_call_ext` yields the `read_into_heap` assumption.
  `heapUR_update` transfers its new value to the Rec cell.
  The write contract uses equality of the heaps.
* 117–252. `echo_linked_putc_refines_echo_rw_speclang` uses the
  same read path through the link as in `echo_rec_speclang.v`.
  The right side now suspends `rec_pseudo_waiting`. Equality of
  the ghost names identifies the two ownership predicates and
  hence the heap invariants. `sim_putc_pseudo` and
  `rec_pseudo_waiting_intro_return` account for the write and
  return without a second heap authority.
* 254–405. `echo_linked_putc_buf_refines_echo_rw_buf_speclang`
  adds the buffer token to the three-list invariant. On a flush,
  `sim_putc_buf_pseudo` lends all the cells for the write and
  requires them back. The immediate-return branch instead restores
  the token for the longer buffer. Both restore the link stack.
* 410–490. `full_rec_trefines_naive_spec` and
  `naive_putc_trefines_naive_spec` use `InStateGlobalPreG1`.
  `InStateGlobalPreG_heap_buf` checks both directions of component
  independence on the product. `buffered_putc_trefines_buffered_spec`
  uses `ins_init` once, extracts the heap entry with `bigSepM_delete`
  and looks up the buffer in the remainder using `heapN_bufN_ne`.
  Each theorem applies `sim_io_adequacy` to the actual target.
* `Examples.Iris.Echo.Proofs` is a private import for proof steps
  common to these clients and the Spec clients. It packages state
  allocation, one suspension unfolding, loop coinduction, the
  outer Rec triple elimination, a one-cell conversion and the
  initial suspended Rec rule. It supplies no upstream declarations.

## Wrapped echo and assembly (`dimsum_examples/iris/echo/echo_asm_speclang.v`)

* Lines 14–120 and 291–404. `echo_f2i` and `echo_getc_f2i` give
  the full maps. The two wrapped modules retain the smaller maps
  of just their own entry points. `enter` handles the common
  initialization given the inclusion and coverage proofs. It
  allocates the Spec, link and wrapper state, uses `asmgs_alloc`
  at the incoming jump, and runs `sim_echo_syscall_spec_prog`.
  `ready_wrap` uses `sim_prepost_init`. `sat_alloc_open` opens
  `r2a_res_init` for the full map. The first proof supplies
  `r2a_exchange_init` (83). At 362–367 the second proof
  initializes the trader and opens the broker explicitly, then
  switches the trader and applies `r2a_exchange_open`.
  The proof uses `r2a_mem_stack_init` with `bigSepM_subseteq`,
  `r2a_f2i_full_to_singleton` for the call and
  `r2a_f2i_incl_from_full` for the wrapped module.
* `ready_rec`, `sim_echo` and `ready_asm` start the two components.
  `invariant` combines the wrapper state and closed resource, saved
  return frame, I/O and link resources and two suspended handlers.
  `bi_loop_coind` is applied to the actual Rec contract. The
  transparent `echo_syscall_body` and `echo_syscall_write` in
  `EchoProgs` name the two parts of the source loop from
  `echo_progs.v` 861–923 so individual call proofs can pass it on.
* 123–201. `run_getc` uses `sim_gen_rec_Call_external`,
  `r2a_tgt_out_Call`, the full-map singleton lookup and
  `asm_link_left_handler_Jump_right`. The register sublists and
  `asm_fn_asm_instrs_auth` supply the prologue and `sim_getc_asm`.
  `read_syscall` sends the syscall through the link, selects the
  matching event, uses the length proof to recover a single
  cell and hands the write obligation to the continuation. The
  epilogue consumes the stack cell.
* 202–286 and 499–584. `run_putc` takes the value from the argument
  relation and follows the same dispatch, prologue, body and
  epilogue using `sim_putc_asm` and `write_syscall`. At 243 and 539
  `memUR_lookup` checks the write cell before transferring ownership
  to the source. `jump_back` uses the absence of
  a local instruction at the return address, both register lookups,
  the right-to-left link rule, `r2a_waiting_tgt_intro_Return` and
  `prepost_recv_switch_intro`. It reconstructs the temporary and
  saved register collections for different register files. The
  wrapper stack keeps its entry pointer throughout.
* 406–498. `echo_getc_linked_read_putc_refines_echo_syscall` uses
  `sim_getc` and `rec_hoare_wand` in Rec. `array_cons` and
  `bigSepM_insert` expose the one-cell buffer. `run_read` uses
  `r2a_exchange_heap_ptsto` with the shared address from the
  argument relation. It takes the new cell through `sim_read_asm`
  and passes `r2a_exchange_mem_ptsto` to `jump_back` to recover
  ownership in Rec. The read result register and the value in
  memory are separate. Only the latter is passed to `putc`.
* 589–610. Both external results apply `sim_io_adequacy` to the
  linked target with `dimsumΣ`, `recΣ`, `asmΣ` and the lifted
  satisfiability signature for `rec_to_asmUR`. The Lean client
  checks the concrete two-entry address set and code domains.

## Source linking (`dimsum_examples/iris/rec_src_linking_example.v`)

* 10–94. `TCallRetSel` retains the assertion between the event
  choice and its receipt. The source chooses an event satisfying
  the selector. A call leads to `TUb`. The target must establish
  the return shape for every event admitted by the selector.
* 95–234. `getc_refines` and `putc_refines` use `ord_loeb` and
  `sim_tgt_rec_init`, allocate the incoming heap, use `sim_getc`
  or `sim_putc` and discharge the external `read` or `write`
  contract via `sim_src_TCallRet`. The read takes a heap update,
  the write uses a lookup. Each resumes on the next input.
* 235–383. `src_linking_test_refinement` allocates three distinct
  Spec states. `ready_spec` factors the two uses of
  `sim_suspended_intro` and `sim_gen_expr_elim` at 306–311.
  `sim_gen_rec_link_init_waiting` supplies the initial empty
  stack. The proof enters `foo` on the left, calls `getc` on
  the right and calls out to `read`. `sim_tgt_TCallRetSel` and
  `exercise_sel` force a return. The proof uses the right receive,
  right-to-left return and external left return rules in order
  before invoking the ordinal induction hypothesis. All three
  results are I/O simulations with the upstream `RecPreGS` parameter.

## Wrapper test (`dimsum_examples/iris/wrapper_test.v`)

* 14–133. The wrapper's initial address table has just `test`.
  `test_spec` checks the two print calls, memory equality on each
  return and the final jump. `sim_test_spec` uses source choices,
  `sim_gen_expr_None` and the undefined-behavior rule at the end.
* 135–203. `sim_print_asm` and `sim_incr_asm` use the deep
  instruction lookups, register rules, syscall and memory rules.
  The print continuation receives the memory invariant and a
  proof the memory was preserved. The increment postcondition
  returns the cell with the successor value.
* 205–260. `test_hoare` nests the increment and two print
  contracts. `sim_test` allocates two one-cell blocks, stores
  distinct values, transfers the first cell to the increment
  contract and loads each before printing. Both blocks are
  returned to the allocation rule. `EchoProofs.bind_let`,
  `open_cell` and `close_cell` share the echo proof steps.
  The opening direction takes the head with `big_sepM_array_cons`.
* 268–357. `test_refines_spec` starts the linked target with
  `sim_gen_asm_link_init` and activates the source with
  `sim_test_spec`. `WrapperProofs` is a private import shared
  with `EchoAsmSpeclang`. It factors the two initial suspensions,
  the register distinctness calculation, the frame and the
  external Rec continuation. Here `asmgs_alloc` runs after
  dispatching the entry jump. `sat_alloc_open`, `r2a_exchange_init`
  and `r2a_mem_stack_init` use the full table `test_f2i` and
  the incoming memory. The call premise uses the singleton
  extracted from the full table, the wrapper invariant uses
  `r2a_f2i_incl_from_full`.
* 359–557. `run_incr` transfers a shared location with
  `r2a_exchange_heap_ptsto` and the updated cell back with
  `r2a_exchange_mem_ptsto`. `run_print` and `print_syscall`
  handle both occurrences, parameterized by the rest of the
  source specification. All three calls use `r2a_tgt_out_Call`,
  the left-to-right jump rule, the respective assembly triple,
  and `jump_back` with the original incoming register file saved
  in the wrapper frame. `finish_call` (558–570) uses
  `r2a_tgt_out_Return` and the two disjointness facts from the
  source assumption to jump out of the link.

## Compiled buffer callback (`dimsum_examples/iris/buffer.v`)

* 11–148. `buffer_asm_instrs` has the 27 instructions at 1000.
  `dom_buffer_asm` becomes irreducible after disjointness, with
  `dom_buffer_asm_def` for explicit unfolding. Rec `main_rec` at
  2000 passes the function pointer for `hash_rec` at 3000 to
  the reader. The callback walks backwards to the zero sentinel.
  `buffer_read_step` retains the existential and assertion on
  output, universal choice and assumption on input, and single
  byte memory update. `buffer_main_asm_pseudo` iterates through
  the first zero and jumps back with the sum in R0.
* 150–303. `sim_buffer_main_asm_pseudo` uses `bi_loop_ind_fixed`,
  `unfold_iter` under bind and `memUR_update`. `buffer_read_body`,
  `buffer_result` and `buffer_jump` name subexpressions.
  `sim_hash_buffer` uses `rec_hoare_ctx` and `ord_loeb`.
  `offset_tail` shifts the list ownership in both directions.
  `sim_main` invokes the reader contract with the callback.
* 305–502. `fetch` combines `sim_gen_asm_Jump_internal` with
  `asm_instrs_big_lookup_deep'`. `add_imm`, `mov_imm` and `mov_reg`
  specialize `sim_gen_asm_WriteReg` for addition and moves. An
  immediate move needs no source register, so `mov_imm` can use
  `learn_regs_done` directly (2, lines 310–315). Two-register
  instructions use `learn_regs_reg` twice. `sim_buffer_asm`
  stores below SP and uses `bi_loop_ind_fixed` over `buffer_inv`,
  including descending cells and the absence of zero. A nonzero
  read restores this invariant. A zero read invokes the callback
  via `sim_gen_expr_bind0` and `sim_gen_expr_wand_strong`.
  `buffer_cells` at 474 uses `iinduction` with
  `FromMathlib.List.reverseRec` to account for the last stored cell.
  `release_stack` uses it, `reverse_seqZ` and the full reversal
  permutation directly for `bigSepL_perm`, then
  `asm_mem_stack_delete`. The final stack size is existential
  as at 493. The proof stops via the silent steps and `sim_gen_stop`.
* 509–630. `buffer_example_refines_spec` permits any Rec domain
  containing both entry points and disjoint from the reader.
  `sim_io_intro` and `asmgs_alloc` supply shared resources before
  `sim_buffer_main_asm_pseudo`. `ready_wrap` uses `sim_prepost_init`,
  `sat_alloc_open` and the exchange and stack initializers. The
  full table yields the singleton for main and an inclusion for
  the wrapper. `sim_main` and `r2a_tgt_out_Call` expose PC and
  the callback in R0 through `r2a_f2i_full_singleton`. The stack
  goes to assembly for `sim_buffer_asm`.
* 631–809. `drive_reader` coinduces over `suspended` paired
  with the source loop, splitting on zero after `bi_loop_unfold`.
  `callback` routes the jump back via `sim_gen_asm_Jump_external_post`
  and `r2a_waiting_tgt_intro_Call`. `buffer_asm_cells` and
  `buffer_rec_cells` realize the block at negated indices using
  `big_sepM_kmap_intro` and `big_sepM_map_seq_0`. Allocation,
  register preservation and `rec_gen_waiting_mod_intro_Call`
  enable `sim_hash_buffer`. `r2a_tgt_out_Return` and `buf_unique`
  recover the block for deallocation. `resume` restores saved
  registers and uses both waiting return rules. `finish_jump`
  discharges the external jump by register lookups.
* 811–886. Both domain variants reach traces via `sim_io_adequacy`.
  `main_compiled_correct` and `hash_compiled_correct` apply
  `compile_correct` separately. `main_length` and `hash_length`
  compute the output lengths 14 and 61 for the layout proofs.
  `main_hash_compiled_asm_refines_rec` uses `asm_syn_link_refines_link`,
  `asm_link_trefines`, `rec_to_asm_combine`, `rec_to_asm_trefines`
  and `rec_link_refines_syn_link`. A second assembly link and
  `buffer_example_trefines_spec` finish the compiled result.
  The Lean test checks both complete compiler outputs against
  `Eval vm_compute` on `compile main_hash_f2i main_base_addr main_rec`
  and `compile main_hash_f2i hash_base_addr hash_rec` in Rocq.

## Coroutine library (`dimsum_examples/coroutine.v`)

* 11–205. `coro_saved_regs` appends PC to the 12 saved registers.
  `coro_regs_mem_n` uses `map_seqZ` from 3000. `coro_regs_regs_n`
  projects the same prefix to registers. The preservation and
  scrambling proofs use the individual insert rules from `Base`.
  The list lookup proofs share `project_some` over a duplicate-free
  list. `coro_saved_regs` becomes irreducible at 114 with an explicit
  equation. `coro_regs_mem_n_insert` excludes earlier occurrences
  by injectivity of lookup indices in the list.
* 209–435. `yield_asm` at 2000 uses `yield_swaps`, the indexed list
  of three-instruction swaps on `locked saved_registers`.
  The domain at 223 locks the `dom` function before application.
  See the definitional check in [Coroutine](DimSumTest/Examples/Coroutine.lean).
  The same reduction barrier occurs at `coroutine_example.v` 51–52,
  `int_ptr_cast.v` 265 and `memmove.v` 254–256. Unlocking the function
  rewrites all its applications in the goal at once.
  `yield_lookup` uses `deep_to_asm_instrs_lookup_nat` and
  `join_lookup_Some_same_length_2`. The last three instructions
  save R30 in the PC slot and branch to the restored PC.
  `yield_asm_refines_spec` retains both `tsim_remember` loops.
  The outer loop relates a waiting assembly state to `yield_spec`
  up to weak equivalence. `start_swaps` uses `deep_to_asm_instrs_cons`
  at the first instruction and indexed lookup at the next. The inner
  `swap_inv` in `run_swaps`
  relates the instruction offset to both partially updated maps.
  `swap_next` uses `save_slot` and `restore_slot`, then resumes
  the inner loop. `start_swaps` and `swap_finish` use
  `insert_insert_comm` and `insert_insert_same` to arrange register
  writes. `swap_finish` uses `restore_pc`, `save_pc` and
  the outside-domain premise. The specification permits arbitrary
  values for R16 and R17. The proof supplies the old PC and 3000.
* 438–523. `coro_link_filter` retains the initial entry function
  until the first left yield. That yield calls it. Later yields
  return a value to the other coroutine. Right returns and ordinary
  direct calls to the other component remain undefined. The filter
  and `coro_link_trefines` are general in `RecLabelParams`.
  `link_mod_trefines` consumes both visible-choice hypotheses.
  The tests check the instruction count and the three routing cases.
* 526–604. `coro_spec` uses the default Rec labels as required by
  the wrappers. Its parameters and layout premises include both
  maps, agreement, cross-domain conditions, yield entries, initial
  stack size and disjoint saved memory. `Layout` groups parameters
  inside the proof. `asm_link_trefines` first uses the assembly
  yield proof. `table_split` applies `r2a_f2i_incl_union` twice,
  first for the second component and then for yield. `initial_call`
  reopens the saved table split to check the PC using
  `f2i_fns_ins_wf_in_fns` and to allocate the stack with
  `r2a_mem_stack_init`. The initial entry (565), subsequent entry
  (827) and both yields (676, 854) use `tstep_s` with
  `link_trans_step_link_to_case_s`. The membership or length check
  becomes a hypothesis in the successful branch.
* 605–671. `run_coro` uses `tsim_remember` with `coro_inv`.
  It tracks all three shrunken assertions, the two component
  states, saved PC, control, call stacks, register conditions and
  the active wrapper's resource equivalence. `active` contains all
  three table inclusions, the dormant stack and saved block and
  both residual assertions. `run_left` and `run_right` use
  `tsim_mirror` and `vis_no_all`. `enter_left` and `enter_right`
  mirror incoming steps. The local state macros expand to nested
  pairs so instance search descends through both links.
* 672–769 and 853–916. `yield_to_right` and `yield_to_left` route
  the hidden jump. `yield_pre` uses `r2a_f2i_incl_agree_f` and
  `r2a_mem_lookup_big`. `yield_steps` executes the linked Spec
  program with `tstep_i` and `intro_spec`. `yield_first` supplies
  the initial table singleton. `yield_return` converts the sole
  argument through `r2a_args_intro` and `r2a_args_cons`. Both
  exchange stacks by `r2a_mem_swap_stack` and invoke
  `r2a_mem_update_big` with `coro_regs_mem_dom`.
* 770–852 and 917–961. `leave_left` and `leave_right` use
  `outside_pc` to exclude the other component and yield via
  `f2i_fns_ins_wf_not_in_fns`. `leave_sat` and `reenter_sat`
  rearrange the wrapper resources around the external transfer.
  `return_left` and `enter_again` handle the empty stack and a
  new environment call. The two running cases dispatch invalid
  lengths, illegal crossings and the right return to undefined
  behavior on the specification side.

## Print syscall (`dimsum_examples/print.v`)

* 9–36. `NR_PRINT` is syscall 8. The three instructions at 500
  write R8, invoke the syscall, then return. `print_args`
  constrains the argument count and positions 0 and 8.
  `print_spec` permits a different memory on syscall return.
* 38–79. `print_asm_refines_spec` uses `tsim_remember` over
  `print_inv`, equivalence to the repeating Spec program, a waiting
  instruction and the original code. `tstep_i` executes the three
  instructions. The specification proof uses `tstep_s` and
  `spec_rel_tsim_r` to choose the actual syscall argument list and
  return pair. After jumping outside the code,
  `insert_insert_comm` brings the writes of PC together before
  `insert_insert_same`. The continuation retains its original body. The
  subsequent coroutine client adds its own unchanged-memory assumption.

## Compiled stream (`dimsum_examples/coroutine_example.v`)

* 10–62. `stream_asm_refines_rec` and `main_asm_refines_rec`
  use `compile_correct` with the shared four-entry table, static
  bases 1000 and 2000, entry addresses 700 and 800. The two
  length proofs compute `compile`. The test compares the full
  successful lists (37 and 62 instructions) with Rocq's
  `Eval vm_compute in compile all_f2i 1000 stream_rec` and
  `Eval vm_compute in compile all_f2i 2000 main_rec`.
* 64–147. `main_refines_spec` executes the Rec components of
  `coro_link`, routing three yields into the recursive stream,
  handling two external print calls and returning 2. Both `main_spec`
  and `top_level_spec` spell out the event sequences. The proof of
  `top_level_refines_spec` gives `main_print`, `main_return` and
  `final_jump` as continuations definitionally equal to those bodies.
* 149–335. `PrintProofs.start` handles the initial jump and
  `initial_sat` splits `r2a_res_init` using the stack and the
  reserved memory. `top_level_refines_spec` uses
  `PrintProofs.print_step` twice. Each step derives the call
  address from `r2a_f2i_full_singleton`, reads R0 via
  `r2a_args_intro`, `r2a_args_cons` and `r2a_args_nil`, saves the
  wrapper resources with `iSatStop`, follows `print_spec` and
  uses the unchanged-memory assumption before transferring the
  resources back via `iSatMono`. At the final external jump the proof extracts
  2 via `bigSepL2_cons_inv_left`. The shared helpers also cover
  the corresponding sequences in `memmove.v` (599–746). Both files
  import [PrintProofs](DimSum/Examples/PrintProofs.lean) privately.
* 337–383. `assembled` uses `asm_syn_link_refines_link`,
  `asm_link_trefines`, both compiler results, `coro_spec` and
  `rec_to_asm_trefines` on `main_refines_spec`. The memory proof
  separates the saved registers at 3000 from the stack and its
  guard at SP 20000 with size 4098 by `lookup_map_seqZ_is_Some`
  and `coro_regs_mem_n_lookup_None`. `complete_refinement` links
  the result to `print_asm_refines_spec` and applies
  `top_level_refines_spec`.

## Angelic casts (`dimsum_examples/int_ptr_cast.v`)

* 10–48 and 85–158. `int_to_ptr_asm_refines_spec` remembers
  `cast_inv` with the shrunken wrapper resource, a possible leading
  `Tau`, the table and the shared base for each exposed provenance.
  `r2a_f2i_incl_in_ins` distinguishes 400 from 401. The first
  branch uses `bigSepM_lookup` to justify the angelically chosen
  location. The second exposes the base via `r2a_args_intro`. It
  splits on the table lookup, applies `bigSepM_lookup` and
  `r2a_shared_agree` in the present case (137–141), then extends
  the table with `bigSepM_insert_elim`. Both return with the
  assembly argument register unchanged.
* 173–257. `main_int_to_ptr_refines_spec` allocates a fresh cell,
  stores 1 and follows the two hidden transfers. The first cast
  takes an arbitrary base. The second chooses the original location,
  verifies the lookup by subtraction and recovers the stored 1
  through `heap_alloc_h_lookup`. The prose at 160–170 suggests
  casting the adjusted number. The actual argument at 180 is `z`.
  `main_rec` retains the unused binding `z'` and casts `z`. At 235
  the singleton argument list is expressed as `List.map Val` so
  the next call uses `as_vals_fmap`.
* 259–277. `main_asm_refines_rec` applies `compile_correct`.
  The compiler input uses static base 100 and entry 200.
  `compiled_length` evaluates the success equation with a variable
  output. The test separately checks the complete 81 instructions
  from `Eval vm_compute in compile main_f2i 100 main_rec`.
* 279–350. `exit_asm_refines_spec` checks the syscall arguments,
  including number 93 (`NR_EXIT`), and matches the reply.
  `tsim_remember spin` proves the silent loop at address 102
  with the specification at `NB`. This uses trace insensitivity
  to silent divergence.
* 354–480. `top_level_refines_spec` supplies the initial stack
  from `r2a_res_init` and uses `r2a_f2i_full_singleton` and
  `r2a_args_intro` for the jump to exit and syscall argument 1.
  The second check (436–437) reopens the saved context from 411.
  `complete_refinement` uses both syntactic links, assembly
  congruence, `rec_to_asm_combine` with the smaller cast table,
  `rec_to_asm_trefines` with the Rec result, `table_union`,
  the exit result and the final wrapper simulation.

## Overlapping copies (`dimsum_examples/memmove.v`)

* 12–120. `locle_asm_refines_spec_strong` remembers the wrapper
  state, table and shared provenance bases in `compare_inv`. It
  executes `Asle` and `Aret`. The two checks via
  `r2a_shared_agree_big` are separated by `TPut` and
  `bigSepM_insert_elim`. In particular, the second base is checked
  against the **updated** map.
* 122–179. `locle_spec_strong_refines_spec` remembers equivalences
  to both repeating specifications, exposing just the comparison
  result. For a common provenance the second lookup recovers the
  first base and it cancels. `locle_asm_refines_spec` lifts this
  through `rec_to_asm_trefines`.
* 183–280. `memmove_rec` chooses the starting addresses and
  direction. `memcpy_rec` performs the recursive copy. `main_rec`
  uses three local cells. The three `_asm_refines_rec` proofs
  invoke `compile_correct` with static bases 1000, 2000 and 3000
  at entries 50, 200 and 300. The test checks every instruction
  from `Eval vm_compute in compile main_f2i 1000 main_rec` and
  similarly for `2000 memmove_rec` and `3000 memcpy_rec`.
  The [code generator equations](#generating-instructions) let `cbv`
  check the programs at the default recursion limit. The lengths
  are 117, 86 and 86 respectively.
* 282–379. `memcpy_spec` retains the Rec-valued direction
  (`About memcpy_spec`), arbitrary context, source module,
  states and continuation. It inducts with `o_lt_ind` and uses
  `tsim_mono_to_tiS` for the smaller ordinal. A case split on
  `0 < (hvs.length : Int)` distinguishes the empty list. The forward branch
  takes the head, uses `offset_loc_S` and excludes aliasing with
  unread cells. `copy_forward` uses `heap_update_big_update` and
  `insert_union_r` with `lookup_kmap_None`. `map_shift` changes
  indices in both directions via `lookup_map_seqZ_Some`. The
  backward branch takes `snoc_inv`, uses the last index and
  bounds the remaining reads. `copy_backward` uses `map_seqZ_app`,
  `kmap_union` (in `Stdpp.Array`) and `offset_loc_add_sub`.
  Both branches restore the continuation by `tsim_mono`.
* 381–458. `memmove_refines_spec` remembers the linked waiting
  states and routes the hidden call to `locle_spec`. The Boolean
  result supplies the corresponding conditional ordering needed
  by each application of `memcpy_spec`, including when the
  provenances differ. At 438–451 both directions rewrite the
  decision about `o = ValNum 1`. `backward_ne_forward` uses
  constructor injectivity to distinguish the two values without
  reducing `val_eq_dec`. `bind_ret_l` restores the source loop.
* 460–595. `main_refines_spec` allocates three cells. The two
  stores give `before_values` and `before_alive`. The call moves
  two cells from offset 0 to offset 1. `after_values` reads the
  results through `map_union_weak_insert`. The two print calls
  require replies to preserve the heap. The source ends in `TUb`.
* 599–751. `top_level_refines_spec` uses `PrintProofs.start` on
  the empty reserved map. It selects the two existential heaps
  on the implementation side and applies `PrintProofs.print_step`
  for 1 and 2. Each syscall reply must preserve that call's memory.
  `main_spec_entry` and `top_level_spec_start` check by `rfl` that
  the two spec bodies are the inputs to these shared proof steps.
* 755–842. `syntactic_asm` and `linked_asm` expose the nested
  assembly links, lift the compiler and comparison results, and
  use `sub_combined`, `lib_combined` and `both_combined`. Each
  invokes `rec_to_asm_combine` with its own table and domain
  proofs. `syntactic_copy` uses `rec_link_refines_syn_link`.
  `complete_refinement` links print and lifts the Rec refinements
  through `rec_link_trefines` and `rec_to_asm_trefines` before
  `top_level_refines_spec`.

### Encoding differences

* (2) `spec_mod.v` 36 and `itree_mod.v` 44. Lean's typeclass
  index did not expose the projected transition system of a
  module packaged with an ordinary `def`. In particular
  `VisNoAng (spec_mod locle_spec ()).m_trans` at the second
  wrapper combination (799) and the analogous instance for
  `itree_mod int_to_ptr_spec ∅` at `int_ptr_cast.v` 465 failed.
  The two constructors are transparent `abbrev`s like `rec_mod`
  and `asm_mod`. The original `spec_vis_no_all` and
  `itree_vis_no_all` instances now resolve directly. Only
  elaboration transparency changes.

## Original Rec heap bijection (`dimsum_examples/rec_heap_bij.v`)

Upstream calls this development obsolete at line 12. It is still in
`_CoqProject`. The translation in `DimSum.Examples.RecHeapBij` is
independent of `RecHeapBij2`. Each proves its own contextual result
for the same example.

* 19–117. `heap_bijUR` combines optional agreement on static
  provenances with two `HeapView` cameras. `HeapBij` stores the
  specification map and private implementation map. The fields
  `hb_disj`, `hb_iff` and `hb_shared_prov` enforce disjointness,
  injectivity and kind agreement. Static pairs must be identical.
* 119–221. `hb_shared` and `hb_priv_s` use `bindAlter` for `omap`.
  `hb_shared_rev_lookup_Some` proves unique keys of the reversed
  binding list via `hb_iff`. It and `elem_of_hb_shared_i` use
  `Stdpp.map_to_list_mem`. Both shared domains and the full set
  of implementation provenances have membership laws.
* 223–592. The single and bulk operations insert, share or delete
  blocks. `restrict_shared` factors the record obligations that use
  a subset of the old shared entries. `hb_update_const_i_big_alt`
  gives the proof-independent form for map induction.
* 594–855. `heap_bij_auth` owns the two maps. Shared fragments
  use discarded fractions, constants use full fractions.
  `heap_bij_statics_eq` uses agreement. Allocation, freeing,
  lookup and replacement use the corresponding view laws with
  product updates. Bulk operations induct on the finite map.
* 857–941. `heap_bij_update_all` frees both sets of constants,
  allocates the additional shared pairs, then restores the new
  private specification entries. `retained_lookup` characterizes
  the intermediate map, `restore_disjoint` proves allocation
  possible and `restore_blocks` recovers the requested bijection.
* 945–1123. `loc_in_bij` requires equal offsets and kind agreement.
  `eval_binop_bij` handles the scalar cases and location addition.
  `heap_in_bij` relates definedness and contents at every shared
  offset. Paired updates and deallocation use `same_shared`.
  The one-sided rules exclude a shared specification block.
  At 1070 `heap_in_bij_share` also derives an inequality from
  `elem_of_hb_provs_i`. The old-entry branch applies the previous
  heap relation to the existing lookup. That application needs no
  inequality. Lean omits the unused local fact. The freshness premise
  of `hb_share` remains in both statements.
* 1125–1395. `heap_bij_inv` packages both provenance bounds,
  preservation of the private blocks, the shared fragments, both
  authorities, `heap_in_bij` and static agreement on each heap.
  `change_const_s` factors private mutation and freeing.
  `heap_bij_inv_free_list` transfers the range and block-kind
  conditions without the allocation history required by the
  corresponding proof in `rec_heap_bij2.v`. Sharing frees both
  private fragments before allocating the pair. `big_sepM_delete_2`
  drops the old key from the separating conjunction as the new
  shared fragment is inserted.
* 1398–1480. `rec_heap_bij_init` gives both sets of constant
  fragments. `heap_bij_inv_share_inits` inducts over functions
  after matching the zipped list of zero blocks to static
  locations. `heap_bij_init` starts with empty authorities.
  `heap_bij_inv_init` allocates both sets in a basic update. It uses
  `hb_shared_s_hb_update_const_i_big` and `hb_shared_s_empty` for
  disjointness, then the two bulk provenance laws to show that all
  implementation blocks are present. The shared assertion uses
  `bigSepM_intro`. A lookup would give a shared entry by
  `hb_shared_lookup_Some`, impossible by `initial_unshared`.
* 1482–1701. The event wrapper, iteration, call and return
  obligations, `rec_heap_bij_proof` and `rec_heap_bij_combine`
  follow the same source derivation as the second wrapper,
  instantiated with this invariant. `bijBody` records the
  allocation expression and the induction invariant across
  calls. As in the second wrapper, `iSatStop` saves the context
  after each argument length check. The combination proof uses
  `prepost_link` with explicit witnesses at both entries (1670, 1675).
* 1703–1923. Argument binding and structural simulation use the
  original load and store rules. As in the second wrapper,
  `rec_heap_bij_sim_refl_static` keeps the two `RecExprFill`
  premises in its induction and uses the expression instances. The store and list-free cases use
  ordinary satisfiability elimination. `rec_heap_bij_refl` uses
  `label_state_alloc_list_inhabited`, allocates matching lists
  and discharges the continuation after the two frees.
* 1925–2022. `rec_heap_bij_rec_closed` remembers the closed
  states, uses `heap_bij_inv_init` on entry and transfers scalar
  results. The final contextual theorem combines reflexivity,
  linking and closing in the presence of an arbitrary context.
* 2024–2090. `rec_heap_bij_example.bij_alloc_opt_refines`
  retains the updated private block across the external call,
  reads 1 using `heap_bij_inv_lookup_s` and releases the block.
  `bij_alloc_ctx_refines` applies the contextual theorem.
  The test queries axioms for every named theorem in this file.

### Encoding differences

* (2) Lines 72–104 and 223–535. Lean record fields hold the
  `Program` obligations. Equality of the map fields gives record
  equality by Lean proof irrelevance. For lines 88–93 apply `hb_iff`
  directly to identify two keys with the same shared implementation
  provenance. See the reverse lookup (145), insertion of missing
  shared blocks (884, 889) and `same_shared`. The
  [client](DimSumTest/Examples/RecHeapBij.lean) composes the result
  for three keys.
  The namespace keeps both files' identically named declarations
  available together. The compiler still uses the second one.

## Interaction-tree refinement imports (`dimsum/irefines.v`)

* 1–3. `IRefines` locally imports `Module`, `TRefines`, `ITree.Upstream`
  and `ITree.Events` and opens `DimSum.ITree`. The two blocks at
  6–43 and 46–185 are comments. In particular, `ihas_trace`,
  `irefines`, `mod_to_itree` and `irefines_trefines` supply no
  declarations. The `Admitted` at 173 is also inside the comment.
  There is no theorem or axiom from this file to test.

## Yielding languages (`dimsum/itree/program_logic/language.v`)

* 7–65. `LanguageMixin` and `Language` package the expression, value,
  state and observation types with both conversions, the seven-argument
  primitive step and its laws. `LanguageCtx` preserves and inverts
  that step. `stuckness_to_atomicity` maps `MaybeStuck` to strong
  atomicity and `NotStuck` to weak atomicity.
* 72–139. `Atomic` permits a non-yielding reduction without either
  postcondition. `step_atomic` looks up the current index, replaces
  the expression with `List.set` and appends the forked expressions.
  It constrains the next index only on non-yielding steps. In
  particular there is no additional bound on the next index.
  `erased_steps_nsteps` uses head induction on reflexive transitive
  closure and induction on the counted derivation in reverse.
* 141–199. `of_val_inj` uses the `Inj` class from `DimSum.Stdpp`.
  `strongly_atomic_atomic` uses value irreducibility in the yielding
  case. Both reducibility predicates have context introduction and
  inversion laws. `not_stuck_fill_inv` splits on `to_val`.
* 235–304, 343–347. `PureStep` requires safety with no observations,
  unchanged state, determinacy, no forks and a yield. `pure_step_ctx`
  uses `fill_step` and obtains the non-value condition for
  `fill_step_inv` by applying `val_stuck` to the step from safety.
  `pure_exec_ctx` uses the counted context lemma. `as_vals_of_val`
  uses `Iris.Std.TCForall`. `rtc_pure_step_val` excludes a first
  pure step using the inhabited state. The permutation, insertion
  and thread-pool commutation attempts at 201–234 and 315–339
  are commented out.
* No active file consumes this interface. The separate Lean test
  `DimSumTest.ITree.ProgramLogic.Language` proves that a first
  non-yielding step with observation 7 must retain the current
  thread. A second, pure yielding step permits any index. The test
  derives the erased execution and checks both instances.

### Encoding differences

* (2) Lines 23–46, 132, 241–273 and 343–347. Use field projections,
  `DiscreteO`, `FromMathlib.Relation.ReflTransGen` and
  `Relation.Iterate`. The source defines `pure_steps_tp` twice in
  different scopes with the same expansion. The Lean abbreviation
  at the first occurrence (241) remains visible after the section
  (347). `PureExec` takes the side condition, count and result
  as inputs. The [yielding language](DimSumTest/ITree/ProgramLogic/Language.lean)
  uses both a zero-step rule and a one-step rule at the same
  initial expression. The ordinary
  `Iris.ProgramLogic.Language` has neither the yield argument of
  `prim_step` nor the configuration index at 109–117. DimSum's
  record and both step relations remain separate. The excluded
  `itree_lang.v` lines 21–50 illustrate why the distinction matters
  for the silent and yielding cases.

## Assembly as an interaction tree (`dimsum/itree/asm.v`)

* 8–56. The three setters read the state before replacing one
  field. `asm_itree` repeats the case split on the run state with
  `ITree.forever`. Reads and writes use `assume_option` for the
  outer map lookup and `assert_option` for the inner option.
  The external jump sets `AWaiting`. A subsequent incoming jump
  requires a valid instruction address.
* 58–89. `asm_itree_refines_asm` uses `tsim_remember` with
  `asm_loop`, relating the tree by `⊒`, equating the state fields
  and fixing the original code. The invariant excludes
  `AWaitingSyscall` at the head of the loop. The syscall branch
  takes the call and return together, matching the two demonic
  choices against `asm_step_Syscall_ret_s`. The memory cases take
  the specification step first, then discharge the tree assumption
  and invert the assertion.
* 91–115. `asm_refines_asm_itree` reverses the state arguments.
  The memory cases choose the entry for the implementation step.
  An empty cell leaves `AHalted`, discharged by `asm_step_AHalted_i`.
  A missing outer entry gives no obligation on the specification
  side. Both proofs use the interaction-tree step instances through
  `tstep_i` and `tstep_s`. `intro_itree` records each new witness.
* (2) 58–115. The continuation rules `itree_step_i_itree_step_cont`
  and `itree_step_s_itree_step_cont` handle silent rewrites at the
  next step. The [same difference](review/DISCUSSION.md#proof-references)
  applies to the Rec proofs at 129–134, 196–342 and 344–473.
* The additional client `DimSumTest.ITree.Asm.asm_spec` transports
  arbitrary specification refinements in either direction and
  applies this to `print_asm_refines_spec`.

### Encoding differences

* (2) Lines 8–15 and 65–115. `moduleE` uses the small instance of
  `AsmState` as a state-event payload. Its tree module and the
  plain `asm_mod` argument to `trefines` have states in `Type 1`,
  as required by `SmallITree`. The equalities in `asm_loop` compare
  the four fields directly across the two instances. This uses the
  same values, instruction tables and steps for both sides.

## Rec as an interaction tree (`dimsum/itree/rec.v`)

* 11–56. `get_rec_heap` through `get_rec_fns` read and update the
  same state fields under `stateE`. `rec_expr_itree` produces a
  tree with recursive call events. Even a value operand goes through
  `call`, as in the active code at 25–32. The binary operator, load
  and store use assumptions to constrain the result. A store checks
  liveness before changing the heap.
* 57–127. `AllocA` assumes positive sizes, makes four demonic
  choices, checks the two allocation relations and updates both
  components. It recursively evaluates the substituted body
  before freeing, with angelic choices and two assumptions.
  `RecExpr.Call` evaluates the function before `ITree.flat_map`
  evaluates the arguments. A local call checks the label change and
  arity and substitutes static locations. A missing definition
  emits a call and waits. `Waiting` can receive another call or,
  with permission, a return. `rec_itree` begins in `Waiting false`
  and binds the top-level result to `NB`.
* 129–193. `intro_itree` supplies the directed relation for the
  next step. `rec_itree_expr_inv` excludes `FreeA`
  and `ReturnExt` in a recursive call. Their work is performed by the
  continuation. `Waiting` is admissible. `expr_ind` supplies the
  nested induction principle used to prove preservation by
  substitution and inclusion of `is_static_expr false`. The list
  substitution proof iterates the one-variable lemma.
* 196–228 and 344–377. Both call lemmas generalize the prefix of
  argument values and induct over the remaining list. The head is
  evaluated under `CallCtx`. The empty list reduces by `interp_ret`
  and `ITree.bind_ret_l`. The nonempty case uses `tstep_i` or
  `tstep_s`, then `tac_itree_step` to advance the tree through
  the bind. `expr_fill_app` joins this singleton
  to the outer context. `interp_bind`, `ITree.bind_bind`,
  `interp_ret` and `ITree.bind_ret_l` move the new value onto the
  prefix for the induction hypothesis.
* 230–304. `rec_itree_refines_rec` uses `tsim_remember` with
  `rec_i_inv`. It remembers a focus, context, continuation and
  directed tree relation. `rec_i_ret` works at either boolean index.
  Each recursive operand returns through this continuation.
  `RecExprFill` recovers the left and right positions, including
  the switch to the right operand after the first value returns.
  `call_i` uses `rec_itree_refines_rec_call`. The function body
  invariant follows from `fd_static` followed by the two list
  substitutions. A call outside the table matches the outgoing event.
* 305–342. `alloc_i` uses `heap_alloc_list_fresh`, length and label
  inhabitation to witness the specification step even for a failed
  size check. On success the continuation carries `FreeACtx`.
  `waiting_i` uses `rec_itree_expr_inv_forallb` for incoming
  arguments and `ReturnExtCtx` for the return before resuming.
* 379–433. `rec_refines_rec_itree` uses `rec_s_inv` and
  `rec_expr_depth_ind` at a fixed ordinal inside the remembered
  loop. `rec_s_case` keeps the arbitrary filled expression and its
  `RecExprFill` premise. For both operands, `rec_s_ind` permits a
  smaller expression before the implementation takes a step. `let_s` uses
  `rec_expr_depth_subst`. `tsim_mono_b_false` reinstates the
  continuation's arbitrary boolean.
* 434–473. `call_s` uses `rec_refines_rec_itree_call` and the
  membership bound `max_list_elem_of_le` (std++ `list_numbers.v`
  335–337) for the argument depth. `tstep_both` separates the
  internal and external cases and `TTraceEnd` finishes the corresponding
  trace before the loop resumes. The allocation and waiting cases
  now take witnesses from the Rec step for the tree choices.
* The additional Lean client `DimSumTest.ITree.Rec.rec_spec`
  transports refinements for arbitrary `RecLabelParams`.
  `compile_interpreters` specializes to the compiler's default
  parameters. It composes `asm_itree_refines_asm`, `compile_correct`
  and `rec_to_asm_trefines` applied to `rec_refines_rec_itree`,
  keeping all the compilation, layout and initialization premises.

### Encoding differences

* (2) Lines 11–127, 196–212 and 344–361. The tree payload uses
  `RecState.{0}` and the other module uses `RecState.{1}` as
  for assembly. The two invariants compare the same heap, label
  state and function table. The current expression on the tree
  side is immaterial in both sources. The constructor for Rec calls
  is qualified to distinguish it from the recursive event `Call`.
* (2) Lines 143–157. The auxiliary structural recursion `allArgs`
  follows `is_static_expr`. `inv_allArgs` proves the equation with
  `List.all` for arbitrary argument lists. The four invariant
  lemmas (159–193) and this predicate are protected. As in the
  source they can be used with explicit qualification.
* (2) Lines 230–342 and 379–473. The two loop invariants and their
  continuations are named private definitions. Constructor proofs
  are separate lemmas of `rec_i_case` and `rec_s_case`. The former
  starts just after the common interpreter unfolding at 244. The
  latter keeps that unfolding inside the cases as at 397–472.
  This exposes the progress and depth hypotheses at each use
  without increasing Lean's elaboration limits.
