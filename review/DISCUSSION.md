# DimSum and Hotpot port review

The [comparison](README.md) uses [DimSum be5a4cc](https://gitlab.mpi-sws.org/iris/dimsum/-/tree/be5a4ccb58f985a7024f62afea362d0e404601bd).
The examples below test observable choices that are easy to miss in a
proof review. See [PORTING.md](../PORTING.md) for the statements,
proof steps, downstream uses and remaining differences. Agreement on these
clients and on the names used inside proofs cannot establish equivalence
of the libraries.

## A wrong result in Rec

[Rec.lean](../DimSumTest/Examples/Rec.lean) proves a constant fold
preserves contextual refinement. To check whether the observation
would detect a bad replacement, [RecBehavior.lean](../DimSumTest/Examples/RecBehavior.lean)
runs a nullary function through the closing filter. `returns` constructs
a trace with `ERCStart f []` and `ERCEnd (ValNum z)`. `wrong_return`
excludes that trace from a function returning a different integer.
Both proofs allow arbitrary heaps and Rec label parameters.

A single context suffices to refute the universal claim. Take the
empty function table and project the resulting tree refinement to
linear traces. `const_contextual` proves that one constant refines
another exactly when their integer results agree. By composition
with the positive fold, replacing `10 + 11` with any other integer
fails contextual refinement.

This observation is separate from termination. The
[silent client](../DimSumTest/Silent.lean) proves that a loop which
can only take silent steps refines every specification. The reverse
fails for a module with a visible trace.

## The compiled return value

[Behavior.lean](../DimSumTest/Examples/Compiler/Behavior.lean) compiles
the same nullary Rec functions. For any integer `z`, `compiled` checks
all seven instructions. The test enters at address 100 with the stack
pointer at 1 and the link register at 50. With any integer stored at
address 0, `run` constructs the outgoing jump and proves uniqueness
of the second event. The machine returns to address 50 with `z` in
`R0`, restores the stack pointer and saves the return address in memory.

The choice of input matters. The first instruction reads address 0.
An absent cell gives the read **no successors**. The universal premise
of `LTraceStep` then holds for any suffix. A cell containing `none`
gives a **halted successor**, which admits no next event.
`stack_controls` checks both cases on the same compiled program.

Using one mapped cell, `compiled_refines_iff` shows that tree refinement
between these open assembly modules requires equal return values.
`agrees_with_rec` relates that result to Rec contextual refinement
for this family with the default labels.

The compiler theorem compares a binary to a wrapped Rec program.
Could that wrapper admit a wrong result even when the assembly
interface distinguishes the two binaries? `wrapper_refines_iff`
proves that `binary z` refines `wrapped w` exactly when `z = w`.
The specification fixes addresses 100 through 106 independently
of the generated code. The positive direction checks that layout
and applies [`compile_correct`](../DimSum/Examples/Compiler/Compiler.lean).

For the converse, use the same call with one stack slot and the
guard page required by [the wrapper](../DimSum/Examples/RecToAsm2.lean).
[`initial_sat`](../DimSum/Examples/PrintProofs.lean) supplies the
resources for an empty heap and no arguments. The [shared Rec proof](../DimSumTest/Examples/RecBehavior.lean)
reduces the call to a return. The wrapper must put the first returned
value in `R0`, and its value relation for an integer requires equality.
The [Rocq client](Compiler.v) independently computes the seven
instructions and applies the pinned compiler theorem to the same
fixed layout. The [Lean client](Compiler.lean) checks the explicit
instruction list and both directions of the refinement test. The
converse is a Lean result for this family of functions. It gives
no general termination or full abstraction result.

## Parsing and binding

The type checker accepts both groupings of `P ∗ Q ∗/-∗{ts} R`.
[Notation.v](Notation.v) and [Notation.lean](Notation.lean)
check that the connective controlled by `ts` takes `Q` and `R`.
The earlier Lean precedence gave it `P ∗ Q` and `R`. The clients
also check nesting of traces, delays, continuations and grouped
binders. In both Spec and interaction trees, `f ≫= t` binds the
result of `t` to `f`. Both clients reject the other order.

For the side quantifiers the test deliberately distinguishes the
two languages. With `ts` also used as a bound name, Rocq's
`∀/∃{ts} (ts : tgt_src) y, F ts y` lets the bound value decide
which quantifier to use for `y`. Changing the bound type to `nat`
makes the expression ill typed. In Lean both binders take the
side specified before the list. See the discrepancy for
`dimsum/iris/sim.v` lines 296–301 in [PORTING.md](../PORTING.md).

## Generality of the witness lemmas

`forall_to_ex1` and `forall_to_ex2` in `dimsum/proof_techniques.v`
lines 686 and 723 conclude propositions. The trace proofs also use
propositions in the intermediate families. This hid a restriction
in the first translation. Ask Rocq for `About forall_to_ex2`. Its
`P2` and `R` can return data at different universe levels.
[Clients.v](Clients.v) and [Clients.lean](Clients.lean) specialize
them to indexed types, use elements of both types to build a pair
and conclude that the product is inhabited. The [Lean declarations](../DimSum/ProofTechniques.lean)
now accept these uses through separate `Sort` parameters.

## Key encodings

A round trip through `decode` and `encode` passed with two different
representations of an allocation block. [Keys.v](Keys.v) and
[Keys.lean](Keys.lean) expose the difference by comparing positive
numbers directly.

| Key | Earlier Lean | Rocq and corrected Lean |
| --- | ---: | ---: |
| `ProvBlock 1` | 6 | 4 |
| `ProvBlock (-1)` | 4 | 6 |
| `ProvStatic [] 0` | 53 | 7 |
| `"PC"` as an identifier | 453189824 | 82768 |

Use `open DimSum` or `open scoped DimSum` for the
[std++ instances](../DimSum/Stdpp/Countable.lean). The signed code,
interleaved product and [byte string](../DimSum/Stdpp/Strings.lean)
all matter. `Ident` abbreviates `List UInt8`. To encode a list of
ASCII characters in this scope, select `Pos.instCountableList`
explicitly. A one-byte identifier containing zero has code 256. The
list of characters has code 393216. The Iris-Lean defaults outside
the scope are unchanged.

## Enumeration and fresh names

[Order.v](Order.v) and [Order.lean](Order.lean) use a set of blocks
with numbers 1, 0 and −1. With an empty exclusion set the first
fresh name is block 0. Which key gets it depends on the order of
`elements`. The std++ fold visits a node, its even subtree and its odd
subtree. Prepending each entry reverses this order. Thus blocks −1,
1 and 0 receive 0, 1 and 2 respectively. The stack places of the
example table appear as 2, 1, 0.

[FoldOrder.lean](../DimSum/Stdpp/FoldOrder.lean) reconstructs this
traversal from an injective code. See `Trie.get_insert`,
`Trie.entries_ext`, `elements_eq_of_get`, `map_to_list_eq_of_get`
and [`map_fold_eq_of_get`](../DimSum/Stdpp/Finite.lean). The
representation in memory remains an
ordered search tree. The order affects `fresh_map`, `fds_init_heap`
and the compiler's `s_stack_places` even if an application needs only
a permutation to prove its result.

[Layouts.v](Layouts.v) and [Layouts.lean](Layouts.lean) check concrete
allocations too. With blocks −3 and 4 excluded, three allocations
give 5, 6 and 7 at offset zero. Allocating and freeing block 4 leaves
its provenance in the heap. The next fresh block is 5 even when
the exclusion set is empty.

## Products with repeated types

Rocq's `(a,b,c)` means `((a,b),c)`. In Lean `(a,b,c)` means
`(a,(b,c))`. The layouts above check the scheduler, the sequential
map, link routing, both compiler wrappers and the table of function
addresses. In `link_state_trans` the two states can have the same
type. The clients keep them as independent variables and reject an
exchange even when the active component is the right one.

The resource algebra in `rec_heap_bij2.v` lines 18–57 explicitly
groups the two heaps on the right in both languages. The source
uses the first of the two heaps and the implementation the second.
Both clients reject an exchange. The default
[heap bijection test](../DimSumTest/Examples/RecHeapBij2.lean)
also checks this before allocating the resources in Iris.

## Two entries for one state component

The disjointness condition on the table in `dimsum/pseudo.v`
lines 171–197 permits the identity projection on the one-element
type to occur twice. Modifying that state trivially preserves the
other observation. [Clients.v](Clients.v) and [Clients.lean](Clients.lean)
build this table with the root namespace and the singleton list
containing positive one, carrying arbitrary invariants `P` and `Q`.

Rocq finds both entries and rejects a search pairing the root with
`Q`. When both fields were outputs in Lean, the later entry hid the
earlier one. [InStateG](../DimSum/Pseudo.lean) now uses the namespace
as the key, as the underlying map does. The [client](../DimSumTest/Pseudo.lean)
selects the two invariants with `(n := [])` and `(n := [.xH])`.

## Choosing a step

A client must be able to select a rule even when another rule also
applies. The tests below check the proposition proved by each choice.
They use ordinary Lean inference for the common case and name the
rule or witness for alternatives.

The [Lean client](../DimSumTest/ProofTechniques.lean) also uses all
four step rules with an abstract postcondition. Reduction can make
no change in this case. With the event type specialized to `Nat`,
writing the specification rule's nested `match` again in a hypothesis
`h` can generate a different matcher. This occurs with the plain
`apply tsim_tstep_s` as well. To identify the continuations use
`refine Eq.mp (congrArg P ?_) h`, then `funext κ Q` and
`cases κ <;> cases xs <;> rfl`. The `tstep_trace` case only needs
`cases κ <;> rfl`. The concrete rules for the two-state example
reduce the match at the event itself.

* [Steps.v](Steps.v) and [Steps.lean](Steps.lean) use a local
  zero-step rule and both generic steps at the same state. They
  also reduce a nested call argument, choose the left and right
  occurrences of a repeated operand in a store and stop at either
  position in a list of two identical values.
* [NamedSteps.v](NamedSteps.v) and [NamedSteps.lean](NamedSteps.lean)
  reduce a named addition both directly and under a link. In Lean,
  `unfold myAdd` exposes the operation before `steps_impl_tstep_i`.
  A named write similarly unfolds before `steps_spec_tstep_s`.
* [Rewrites.v](Rewrites.v) and [Rewrites.lean](Rewrites.lean)
  check stopping after an internal step and continuing to a visible
  event, for both Spec and ITrees. At a nested bind one can
  reassociate or perform the inner return. `tac_itree_step h`
  advances the selected hypothesis while retaining a dependent
  proof about a different tree.
* [Modalities.v](Modalities.v) and [Modalities.lean](Modalities.lean)
  keep an embedding or simplify it. The same choice applies to the
  ordinal later. In both cases the default lemma is usable directly.

### Open witnesses in the proof mode

In the [weak embedding client](../DimSumTest/Iris/WeakEmbed.lean),
`iexists _` asks Lean to leave a witness open. With a hypothesis
`⌈P @ᵂ W⌉` and a goal `⌈P @ᵂ ?V⌉`, an unrestricted search for
`IntoWeakEmbed` could pick `W` for `?V`. It could also specialize a
hypothesis with an unknown embedding to match the goal. Both choices
can affect other goals sharing the witness.

`imodintro @ᵂ` now fails in both situations. It still moves from
`⌈?Q @ᵂ W⌉` to `?Q` when `W` is known. In that case `iexact` can
supply the final witness. These checks exercise the Lean adapter for
carriers at different universe levels.

## Nonunique translations and pure steps

[Translation.v](Translation.v) and [Translation.lean](Translation.lean)
give two preimages of one event by forgetting a Boolean tag. The Lean
client applies `ITreeToTranslate_trigger` at each tag. A preferred
source for instance search does not imply injectivity.

The same clients prove both a zero-step and a one-step `PureExec`
at a common starting expression. The
[concrete language](../DimSumTest/ITree/ProgramLogic/Language.lean)
uses identity iteration and the yielding transition. Zero steps are
allowed at line 245 of the pinned `language.v`.

## Witnesses in the wrapper proofs

In [RecToAsm2](../DimSum/Examples/RecToAsm2.lean), compare
`leaveLeft` and `leaveRight` with `rec_to_asm2.v` lines 1340–1500.
The pin chooses several existential witnesses with local tactics.
In Lean, `refine` supplies the argument list for a call and the
saved registers for a return. Both cases compose the same two
`map_scramble` hypotheses. The two heap-bijection developments also
give the event, heap and splitting resources explicitly.

There is a separate distinction for finite maps. A proof that two
writes commute needs an inequality between their keys. The
[print proof](../DimSum/Examples/Print.lean) uses that law at the
two writes it needs to reorder. A program that *enumerates* a map
can observe the order. Those uses still need the correspondence
with std++ described [above](#enumeration-and-fresh-names).

## The linearizer's error sort

Rocq infers `Prop` for the empty inductive at
`dimsum_examples/compiler/linearize.v` line 26. The unannotated
Lean inductive lived in `Type`. Both versions let the compiler
eliminate the impossible error. Only the proposition admits the
statement `¬ cr2a_linearize.Error`. The [paired](Compiler.v)
[clients](Compiler.lean) now check this distinction. They also
place the results of the linearizer, code generator and whole
compiler in the smallest data universe. The [compiler monad](../DimSum/Examples/Compiler/Monad.lean)
supports both error sorts.

## Program data and the compiler helper

The program comparison caught a difference in seven assembly tables
in Coroutine, CoroutineExample, IntPtrCast and Memmove. Rocq applies
`locked dom` to the table. Locking `dom table` instead leaves a
different term before unlocking. The Lean definitions now lock the
function. The comparison includes the register functions and all the
instructions. As negative controls, changing the expected equality
operator to less-than in `test_sum`, the first `R1` to `R0` in
`asm_add`, or the first `Aload` to `Astore` in `memcpy_asm` broke
the respective equalities. To repeat a control in a scratch tree,
use `--programs --show` with the qualified name and edit the printed
goal after the `PRELUDE` from [programs.py](programs.py).

[Compiler.v](Compiler.v) demonstrates a separate upstream problem at
`dimsum_examples/compiler/compiler.v` lines 40–44. With the empty
table both compilers report `UnknownFunction "f"` for `test_fn_1`.
The example helper then produces an empty program in Rocq.
[Compiler.lean](Compiler.lean) checks that the corresponding
projection fails in Lean. A user who wants the error calls `compile`.
The success case has 55 instructions for the recursive sum on both
sides. `compile_correct` still requires an actual successful result.

## Proof references

The report distinguishes uses in the body from uses in the signature.
Ten direct references in the Rocq proofs have no direct Lean counterpart.

* Both directions of the Asm and Rec interaction-tree equivalences
  use `tac_itree_step` through `go` (`itree/asm.v` 58–115 and
  `itree/rec.v` 129–134, 230–342 and 379–473). In Lean,
  `itree_step_i_itree_step_cont` and `itree_step_s_itree_step_cont`
  carry silent rewrites into the next step. A return handed directly
  to a continuation reduces by the interpreter and bind equations.
  No general pass over the tree hypotheses is needed.
* In both Rec argument-list proofs, the empty case (`itree/rec.v`
  219 and 368) uses `itree_tstep_interp_ret` and `itree_tstep_ret`
  via `go`. Lean rewrites with `interp_ret` and `ITree.bind_ret_l`
  directly, the same laws used by the two instances. The nonempty
  cases still use `tac_itree_step` on the new argument tree.

* At `dimsum/refines_meta.v` line 283, `dem_trace_to_set_inj` adds
  `events_to_set_nil` before automation. Constructor disjointness
  already excludes `[Nb] = Vis a :: zs`. The lemma remains in use
  in `lhas_trace_shas_trace` at line 332.
* At `dimsum_examples/rec_heap_bij.v` line 1070, `heap_in_bij_share`
  derives a key inequality via `elem_of_hb_provs_i`. The old-entry
  branch applies the existing relation directly to the old lookup.
  Its application does not use this inequality. The constructor
  `hb_share` still requires the freshness proof.

Three further references in the definitions of `min_ordR` and
`min_ordUR` move to the Lean `CMRA` and `UCMRA` instances. Rocq
bundles the laws with the carrier. The [two Lean names](../DimSum/Iris/MonoOrd.lean)
denote the carrier, and the instances supply `min_ord_ra_mixin` and
`min_ord_ucmra_mixin` when that structure is required.

Use `--extra` to display the 551 additional Lean references, including
implicit arguments, with one label per caller and lemma.

* 77 point to the same two ordinal mixins. This category takes
  precedence over indirect uses.
* 164 reach a lemma also used transitively in the corresponding Rocq
  body. For example, `buffer_example_refines_spec` reaches
  `sim_gen_link_run_left` in Lean through an auxiliary proof. Rocq
  reaches it through `link_left_handler` and its first obligation.
  The ordinary count stops at the named handler.
* The remaining 310 are grouped by the module of the lemma.
  The largest groups are Base (113), Rec (44), Spec (28),
  RecToAsm2 (21), SpecMod (19) and TRefines (19). Examples are
  explicit map rewrites using `lookup_kmap_Some_strong` and
  `map_preserved_eq`, eliminating a return with `bind_ret_l` and
  applying `spec_step_mono` in `sim_gen_TGet`. Use `--show` to
  inspect the enclosing term's other dependencies and read the
  two proof scripts together.

### Following intermediate declarations

A missing name below a proof can come from the way a definition or
instance between them is represented. For example, the body of
`spec_step_All_s` in Rocq reaches `steps_spec_end` through
`steps_spec_spec_proper` and `steps_spec_spec_equiv_mono`. Both
implementations actually take the step with `steps_spec_step_end`.

The comparison follows bodies from all 4,238 paired declarations and
counts each reachable paired `prf` once, excluding the starting name.
`sim_trefines` reaches all 40 corresponding proofs, `prepost_link` all
114, `sim_adequacy` all 70, `compile_correct` all 731 and
`buffer_example_compiled_trefines_spec` all 1,118. Use `--show` for
one starting name or `--extra` to find the 47 with a dependency on the
Rocq side alone. They fall into the following groups.

| Starting declarations | Count | Why the path changes |
| --- | ---: | --- |
| `min_ord`, ordinal later and `ds_handler_None` | 9 | The carrier and its algebraic laws separate as described above. |
| `o_min_assoc_1` | 1 | At [ordinal.v 171–173](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum/ordinal.v#L171-173) rewriting inside `o_min` calls `o_mono_flip_proper`. The [Lean proof](../DimSum/Ordinal.lean) reduces the inner left choice directly. |
| Spec steps | 10 | [SpecMod](../DimSum/SpecMod.lean) supplies a bind equivalence to the constructor. This avoids transporting the whole step by `steps_spec_spec_proper`. |
| ITree steps | 11 | [ITreeMod](../DimSum/ITreeMod.lean) rewrites a trigger or return before applying the constructor. In particular the successful `itree_step_AssertOpt_s` uses `steps_spec_end` on both sides. Only the Rocq rewrite needs `steps_spec_itree_proper_flip`. |
| ITree and Pseudo logic | 6 | [`sim_gen_expr_itree_proper`](../DimSum/Iris/ITree.lean) applies [`eq_itree_eq`](../DimSum/ITree/Adapter/Eqit.lean) to the strong tree equality before shrinking. The Rocq `SmallITree_equiv_proper` proof reaches `equiv_from_itree`. |
| Integer and pointer casts | 2 | `exit_asm_refines_spec` and `int_to_ptr_asm_refines_spec` inherit the same change via the specification steps. |
| Rec and Asm interpreters | 5 | The tree equations and congruences described above account for the changes here. |
| Demonic traces | 3 | `dem_trace_to_set_inj` and two callers lose the path to `events_to_set_nil`. |

This check follows body references through named declarations. A name
that remains reachable can still occur in a different branch or be
applied to different arguments. The direct comparisons and the
file-by-file review are important for exactly these cases.

## Reproduction

With the [reference environment](README.md#reproduce) and `src` set
to its built checkout, run

```sh
lake --no-cache build
python3 review/compare.py "$src" --programs --clients --extra --trust
python3 review/compare.py "$src" --show dimsum.core.iris.sim.sim_adequacy
```

[The trust checks](../README.md#verification) include isolated Lean
kernel replay separately. To replay the Rocq library as well, add
`--rocq-check` to either comparison command.
