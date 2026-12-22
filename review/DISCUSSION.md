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
`Q`. With the namespace and invariant marked `outParam`, Lean failed
to find the root entry after the second was registered. The new
[search rules](../DimSum/Pseudo.lean) use both supplied fields.
[The tests](../DimSumTest/Pseudo.lean) also check that supplying
either field alone produces the same invariant assertion as specifying
both. A singleton still works with neither field specified.

## Step rules with a given result

The [Rocq](Steps.v) and [Lean](Steps.lean) clients add local
zero-step rules for both sides. With an unknown postcondition the
tactics should choose these rules. With the generic postcondition
specified, search should still find `tstep_i_generic` and
`tstep_s_generic`. Initially Lean only found the local rules. Both
clients also check that changing the event or claiming progress
does not produce a rule.

There is a second choice of when to compare results. For addition in
the second argument of a call, both clients find `rec_step_BinopAdd_i`
when its postcondition includes the inferred `CallCtx` frame.
Writing the definitionally equal expression with the call already
reconstructed makes `eauto_tstep` fail at the pin. Lean's
`inferInstance` also fails on that statement. The Lean
[`eauto_tstep`](../DimSum/ProofTechniques.lean) can infer the step
before comparing the result, retaining this use of the nested rule.
The Rocq client uses the first result directly to check conversion.

## Named operations

The implementation rule for addition yields one result, the sum.
The generic binary operation rule asks the caller to exhibit a
result of `eval_binop`. With `def myAdd := AddOp`, only the
generic rule fired in the first translation. The difference was
invisible in tests with `AddOp` written directly.

[NamedSteps.v](NamedSteps.v) packages the inferred postcondition
on each side, then checks the projections by reflexivity.
[NamedSteps.lean](NamedSteps.lean) checks the resulting goals of
`tstep_i` and `tstep_s` and requests explicit postconditions.
[The default tests](../DimSumTest/Examples/Rec.lean) also use
a symbolic operator, a conditional with a named guard and a local
step hypothesis. The suspended branch retains its original name.

The assembly tests give a register write and its enclosing
instruction list names. For a function `f` and register map `rs`,
Rocq finds the rule with result `f rs`. When `f` is the constant
function returning 5 and the result is already written as 5,
unification fails. Applying the first proof works. Lean also
accepts this second form through the postcondition fallback.

## Prefixes of a call

For a call on two values, `AsVals` can split before either one.
The ordinary search with `Some` and no further information prefers
the second. A supplied empty prefix forces the first. All the
fully specified requests worked, but Lean got stuck when even
one argument of `Some` was unknown. [Steps.v](Steps.v) and
[Steps.lean](Steps.lean) vary the prefix, the focused value and
the remaining list. They test the three-value case with just one
position left after the focus.

Rocq requires the head of the input list and the outer option
constructor. An initial default instance could guess `none`.
A recursive one could also keep trying longer input lists.
[The new rules](../DimSum/Examples/Rec.lean) require the relevant
constructor and recurse on the tail projection of a matched list.
The negative tests leave the list or the option unknown.

## Repeated operands

In `Store (Val v) (Val v)` either occurrence of `Val v` can fill
a hole. When only the redex is given, the rule for the right
operand wins. With the left context given, an unconditional
output parameter lost that choice. [Steps.v](Steps.v) and
[Steps.lean](Steps.lean) check the two results, the default
selection, the empty context and a rejected load context.
At the pin the explicit left frame must be written with the
append generated by the rule. The Lean client also uses a
singleton list. [Rec.lean](../DimSumTest/Examples/Rec.lean)
covers nested calls and nonconstant tails.

## Choosing the end of a rewrite

[Rewrites.v](Rewrites.v) and [Rewrites.lean](Rewrites.lean)
give an explicit result for two different rewrites of a nested
bind, under both strong equivalence and the directed relation `≳`.
Both rewrites were registered, yet a request for reassociation
could fail when Lean first simplified the inner return. Two
equivalences from a common source caused the same problem.

The clients also put a guard (Spec) or a bind of a return (ITree)
before a visible event. The silent and visible results are both
derivable on both sides. With the results marked `outParam`,
only the preferred continuing step was available by direct search.
The [Spec](../DimSumTest/SpecMod.lean) and
[ITree](../DimSumTest/ITreeMod.lean) tests now check the two
requests, search with just the event or just the postcondition,
the default choice, and rejection of an inconsistent pair.
The proof-mode consumers matter here. Changing search also
required `sim_norm` to ask explicitly for an inferred result in
[Hotpot](../DimSum/Iris/ITree.lean).

## Keeping or simplifying a modality

[Modalities.v](Modalities.v) and [Modalities.lean](Modalities.lean)
test competing results at `MakeWeakEmbed` and `MaybeIntoOrdLater`.
Both libraries can keep the embedding around `emp`, or simplify it
to `emp`. They can recover the source from an explicit embedded
target. A bare `emp` does not determine the source. One draft
incorrectly accepted the latter case by running the simplifying
rules backwards. The negative example checks that they still
require a known source.

For an ordinal later the default search strips one layer.
Asking to retain the layer must also work. The Lean classes use
`semiOutParamIPM .out` to let ordinary search check a supplied
result while keeping the output mode used inside Iris tactics.
See the [framing](../DimSumTest/Iris/WeakEmbed.lean) and
[modality introduction](../DimSumTest/Iris/OrdLater.lean) examples.

## When an output is not unique

[Translation.v](Translation.v) and [Translation.lean](Translation.lean)
give two valid translations into the same event by forgetting a
Boolean tag. Each uses the library's trigger lemma. Given the
translated tree and the event map, either original tree must be
selectable. The clients reject an event with the wrong tag.

The same clients use a zero-step and a one-step `PureExec` rule
for a common starting expression. Both examples failed in Lean
when an earlier instance was hidden by the later one. The
[concrete language](../DimSumTest/ITree/ProgramLogic/Language.lean)
uses the yielding transition and identity iteration to check
the inferred fields. Zero steps are allowed at line 245 of the
pinned `language.v`.

## Splitting with a local rule

A closed proof using `split!` conceals a missing argument of
`split_step` at `base.v` lines 123–169. The linking proof defines
a local tactic, passes it to `split_tac` and uses the resulting
`r2a_split!` for both calls and returns. See
[RecToAsm2](../DimSum/Examples/RecToAsm2.lean) for the same use in
Lean. The callback can determine a witness from a hypothesis when
an ordinary ground assumption test cannot.

[Tactics.v](Tactics.v) and [Tactics.lean](Tactics.lean) check
the pure and Iris forms. Order matters. If neither disjunct is
impossible, `split_or` leaves the choice to the caller. If the Iris
context cannot be shared, `iSplit_step` fails at the separating
conjunction. In each case the manual proof works. An earlier version that
retried the callback in these branches accepted both negative tests.
[Base](../DimSumTest/Base.lean) also supplies callbacks that use
`all_goals`, checks the untouched sibling and tests a no-op.

## Decision patterns and map updates

The [tactic clients](Tactics.lean) also check negative cases in
[Tactics.v](Tactics.v). A pattern mentioning `x` skips a decision
about `y`. An unrestricted less-than comparison finds the latter
in a hypothesis before searching the goal. The length test in
[Memmove](../DimSum/Examples/Memmove.lean) uses this open pattern.

Sorting by the positive key code needs care. Lean's simplifier
originally rejected a swap of 1 and 0 on syntactic ordering grounds.
A second version reordered registers inside the body of the
repeating print specification. That stalled the proof at its loop
invariant. The Rocq test with a write depending on a lambda binder
confirms that the body must stay intact. `sort_map_insert` in
[Base](../DimSum/Base.lean) now rewrites a whole pair of updates
in scope. Equal keys maintain their relative order. Besides the
tests, see `print_asm_refines_spec` and `yield_asm_refines_spec`.

## Clearing relations and choosing a hypothesis

In `itree_mod.v` lines 969–981 the first candidate can itself
admit a step and still be ineligible. If a proof depends on that
hypothesis, `clear` fails. Rocq tries the next candidate. The
original Lean `replace` could keep the old proof and stop. It also
found the wrong hypothesis when two binders had the same name.

The [Rocq](Rewrites.v) and [Lean](Rewrites.lean) tests require
the explicit step to fail on the dependent proof and the automatic
one to find the alternative. They also check composition through
a removable variable on both kinds of tree. A negative search
after a step checks that the old relation has left the context.
[RelationHints](../DimSum/RelationHints.lean) uses local assertions.
A first version using local definitions kept a dependency that
blocked simplification of a conditional in [IntPtrCast](../DimSum/Examples/IntPtrCast.lean).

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
Two proofs have a reference only in the Rocq body.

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

Use `--extra` to display the 565 additional Lean references, including
implicit arguments, with one label per caller and lemma.

* 91 point to the same two ordinal mixins. This category takes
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

## Reproduction

With the [reference environment](README.md#reproduce) and `src` set
to its built checkout, run

```sh
lake --no-cache build
python3 review/compare.py "$src" --programs --clients --extra --trust
python3 review/compare.py "$src" --show dimsum.core.iris.sim.sim_adequacy
```

[The trust checks](../README.md#verification) include isolated kernel
replay separately. The comparison inspects compiled terms and runs
client proofs. It does not replay the libraries.
