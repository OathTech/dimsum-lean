# Finding the paper results

Section and figure numbers follow the [paper index at be5a4cc](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/README.md#mapping-between-the-development-and-the-papers).
Open a linked Lean module and search for the declaration. Its `rocq_alias`
gives the source name. See [PORTING.md](PORTING.md) for the proof
dependencies and differences at each source range.

## DimSum

[DimSum, POPL 2023](https://doi.org/10.1145/3571220) presents simulation.
The development also works with tree-trace inclusion. `sim_trefines`
converts in both directions. In `trefines m₁ m₂` the implementation is
`m₁`. The separate `tsim` carries an ordinal, a progress flag and a
pending trace for proofs by steps.

| Paper | Lean modules | Declarations |
| --- | --- | --- |
| §2, running example | [Memmove](DimSum/Examples/Memmove.lean) | `memmove_prog`, `top_level_spec`, `top_level_refines_spec`, `complete_refinement` |
| Figure 5, linking | [Asm](DimSum/Examples/Asm.lean) and [Rec](DimSum/Examples/Rec.lean) | `asm_syn_link_refines_link`, `asm_link_refines_syn_link`, `asm_link_trefines`, `rec_syn_link_refines_link`, `rec_link_refines_syn_link` and `rec_link_trefines` |
| Figure 5, wrapper and compiler | [RecToAsm2](DimSum/Examples/RecToAsm2.lean) and [Compiler](DimSum/Examples/Compiler/Compiler.lean) | `rec_to_asm`, `rec_to_asm_trefines`, `rec_to_asm_combine`, `compile_correct` |
| §3.1, Lemma 3.1 | [Module](DimSum/Module.lean), [TRefines](DimSum/TRefines.lean) and [ProofTechniques](DimSum/ProofTechniques.lean) | `ModTrans`, `Module`, `Trace`, `thas_trace`, `trefines_preorder`, `sim`, `sim_trefines` |
| Theorem 3.2 | [LRefines](DimSum/LRefines.lean) and [RefinesMeta](DimSum/RefinesMeta.lean) | `lhas_trace`, `trefines_lrefines` and the failed converse `lrefines_not_trefines` |
| §3.2 | [Spec](DimSum/Spec.lean) and [SpecMod](DimSum/SpecMod.lean) | `spec`, `spec_mod`. The language also supports private state via `TGet` and `TPut`. |
| §3.3, Figure 11 | [SeqProduct](DimSum/SeqProduct.lean), [Link](DimSum/Link.lean) and [Prepost](DimSum/Prepost.lean) | `seq_product_mod_trefines`, `seq_map_mod_trefines`, `link_mod_trefines`, `prepost_mod_trefines` and `prepost_link` |
| §4, languages | [Asm](DimSum/Examples/Asm.lean) and [Rec](DimSum/Examples/Rec.lean) | `deep_to_asm_instrs` expands `DeepAsmInstr` instructions into micro-instructions for `asm_mod`. See `RecExpr`, `rec_mod` and `rec_link` for Rec. |
| §4, coroutines | [Coroutine](DimSum/Examples/Coroutine.lean) and [CoroutineExample](DimSum/Examples/CoroutineExample.lean) | `coro_link`, `yield_asm`, `coro_spec`, `complete_refinement` |
| §5, compiler | [SSA](DimSum/Examples/Compiler/SSA.lean), [Linearize](DimSum/Examples/Compiler/Linearize.lean), [Mem2Reg](DimSum/Examples/Compiler/Mem2Reg.lean), [Codegen](DimSum/Examples/Compiler/Codegen.lean) | Each pass exports `pass_fn_correct` in its own namespace. [`compile_correct`](DimSum/Examples/Compiler/Compiler.lean) uses all four. |
| §5, vertical composition | [RecHeapBij2](DimSum/Examples/RecHeapBij2.lean), [RecHeapBijVertical2](DimSum/Examples/RecHeapBijVertical2.lean) and [R2ABijVertical2](DimSum/Examples/R2ABijVertical2.lean) | `rec_heap_bij`, `rec_heap_bij_vertical`, `r2a_bij_vertical`, `r2a_bij_vertical_N` |

The source index points to the [earlier heap bijection](DimSum/Examples/RecHeapBij.lean).
Its Lean definitions live in `DimSum.Examples.RecHeapBij`. The compiler
uses the second version. Its top-level theorem requires a successful
compilation of a single function and the table, layout and initialization
premises. In the [Buffer proof](DimSum/Examples/Iris/Buffer.lean),
`main_hash_compiled_asm_refines_rec` combines two such functions.

For the interpreters, [ITree.Asm](DimSum/ITree/Asm.lean) proves
`asm_itree_refines_asm` and `asm_refines_asm_itree`. [ITree.Rec](DimSum/ITree/Rec.lean)
proves `rec_itree_refines_rec` and `rec_refines_rec_itree`. The additional
[Lean client](DimSumTest/ITree/Rec.lean) composes these results with the
compiler theorem.

## Hotpot

[Multi-Language Program Logics, POPL 2027](https://doi.org/10.1145/3871715)
uses two unary judgments. The library has one, `sim_gen`. Set the side
to `Tgt` for the implementation or `Src` for the specification. The
binary Iris judgment is `DimSum.Hotpot.sim`. The call rules use the
expression judgment directly or package it in nested Hoare triples.

| Paper | Lean modules | Declarations |
| --- | --- | --- |
| §2.1, §2.2, Figure 2 | [Rec](DimSum/Examples/Iris/Rec.lean) and [Pseudo](DimSum/Examples/Iris/Pseudo.lean) | `sim_gen_rec_Call_external`, `sim_src_rec_Call_internal`, `sim_tgt_rec_Call_internal`, `rec_link_left_handler_Call_right` and `rec_pseudo_waiting_intro` |
| §2.3, Theorem 1 | [Sim](DimSum/Iris/Sim.lean), [Rec](DimSum/Examples/Iris/Rec.lean) and [Pseudo](DimSum/Examples/Iris/Pseudo.lean) | Combine `sim_io_adequacy` and `sim_io_intro` with `sim_tgt_rec_init` and `sim_gen_rec_pseudo_init`. |
| Figure 4 | [Sim](DimSum/Iris/Sim.lean) | `sim_tgt_switch_in`, `sim_tgt_switch_out`, `sim_tgt_switch_None`, `sim_src_switch_in`, `sim_src_switch_out` and `sim_src_switch_None` |
| §3.1, Theorem 2, Figure 6 | [Sim](DimSum/Iris/Sim.lean) | `MStateVarType`, `mstate_var_merge`, `mstate_var_split`, `mstate_var_agree`, `sim_gen_raw`, `sim_gen`, `sim_pre`, `sim_adequacy` |
| §3.2, Figure 7 | [Sim](DimSum/Iris/Sim.lean) | `DSHandler`, `sim_suspended`, `switch_mod`, `switch_mod_mono`, `switch_mod_redirect`, `switch_mod_None_intro` |
| §3.3, Figure 8 | [Sim](DimSum/Iris/Sim.lean) | `sim_tgt_handler`, `sim_src_handler`, `sim_io_intro`. The [I/O combinator](DimSum/IOMod.lean) enforces alternation on the implementation side. |
| §3.4, Figure 9 | [Combinators](DimSum/Iris/Combinators.lean) | `link_left_handler`, `link_right_handler`, `simple_link_left_to_right`, `simple_link_left_to_env`, `link_waiting_intro`, `link_recv_switch`, `sim_gen_link_left_handler_run` |
| §3.5, Figure 10 | [WeakEmbed](DimSum/Iris/WeakEmbed.lean) and [Sat](DimSum/Iris/Sat.lean) | `BiWeakEmbed`, `weak_embed_sep`, `weak_embed_bupd_bupd`, `sat_close`, `sat_closed` |
| Figure 11 | [Combinators](DimSum/Iris/Combinators.lean) | `prepost_handler`, `prepost_waiting_tgt_intro`, `sim_tgt_prepost_out` and `prepost_recv_switch` |
| §4.1, Figure 12 | [Expr](DimSum/Iris/Expr.lean) | `ModLang`, `sim_gen_expr`, `sim_gen_expr_stop`, `sim_gen_expr_bind`, `sim_gen_expr_None`, `sim_gen_expr_elim` |
| §4.2, Figure 13 | [Rec](DimSum/Examples/Iris/Rec.lean), [Asm](DimSum/Examples/Iris/Asm.lean) and [Pseudo](DimSum/Pseudo.lean) | `sim_gen_rec_BinOp` covers addition. See `sim_gen_rec_Load`, `sim_gen_rec_Store`, the call rules above and `sim_gen_asm_WriteReg`. |
| §2.4, §4.3, Figure 14 | [RecToAsm2](DimSum/Examples/RecToAsm2.lean), [MemUR](DimSum/Examples/MemUR.lean) and [HeapUR](DimSum/Examples/HeapUR.lean) | `r2a_in_inj_inv_borrow`, `r2a_in_inj_inv_return`, `memUR_trader`, `memUR_trade_ptsto`, `heapUR_trader`, `heapUR_broker` |
| Figures 5 and 15 | [Iris.RecToAsm](DimSum/Examples/Iris/RecToAsm.lean) | `r2a_exchange`, `r2a_exchange_heap_ptsto`, `r2a_exchange_mem_ptsto`, `r2a_tgt_out_Call` and `r2a_waiting_tgt_intro_Call` |

The linking proofs synchronize with the incoming switch directly.
The wrapper keeps a token and the closed satisfaction assertion. The
Rec-to-Asm injection works on blocks, so the exchange also uses the heap
broker. For adequacy check the `VisNoAng` hypothesis on the specification
and, for `sim_io_adequacy`, `RespectfulIO` on the implementation.

### Echo

In §5 start with [EchoProgs](DimSum/Examples/Iris/Echo/EchoProgs.lean).
The recursive `echo_rec` includes the role of the paper's main program.
See `sim_echo`, `sim_getc` and `sim_putc` for the triples. The two
Pseudo implementations of output are `putc_pseudo` and `putc_buf_pseudo`.
These nine results state tree-trace refinement outside Iris.

| Lean module | Implementations and results |
| --- | --- |
| [EchoRecSpeclang](DimSum/Examples/Iris/Echo/EchoRecSpeclang.lean) | Full Rec against two specs in `full_rec_trefines_echo_rw` and `full_rec_trefines_echo_rw_buf`. For separate output see `echo_linked_putc_trefines_echo_rw` and `echo_linked_putc_buf_trefines_echo_rw_buf`. |
| [EchoRecPseudo](DimSum/Examples/Iris/Echo/EchoRecPseudo.lean) | `full_rec_trefines_naive_spec`, `naive_putc_trefines_naive_spec` and `buffered_putc_trefines_buffered_spec` |
| [EchoAsmSpeclang](DimSum/Examples/Iris/Echo/EchoAsmSpeclang.lean) | `echo_getc_linked_read_putc_trefines_echo_syscall` uses Rec `getc` with assembly `read`. In `echo_linked_getc_putc_trefines_echo_syscall` both `getc` and `putc` are assembly programs. |

### Buffer

[Buffer](DimSum/Examples/Iris/Buffer.lean) contains the higher-order
example in §5. Follow `main_rec` into the assembly reader
`buffer_asm_instrs` and back into `hash_rec`. The proofs `sim_main`,
`sim_buffer_asm` and `sim_hash_buffer` feed into
`buffer_example_refines_spec`. The result `buffer_example_trefines_spec'`
eliminates Iris. The final `buffer_example_compiled_trefines_spec`
combines this result with the verified compiler.
