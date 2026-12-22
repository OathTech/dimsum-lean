# DimSum and Hotpot for Lean

A standalone Lean translation of
[the Rocq development at `be5a4cc`](https://gitlab.mpi-sws.org/iris/dimsum/-/tree/be5a4ccb58f985a7024f62afea362d0e404601bd).
See [source correspondence](PORTING.md) for coverage, proof dependencies
and differences. The package includes both directions of `sim_trefines`,
the indexed proof rules, set-based refinement, filtering, parallel and sequential products,
state transformations, the I/O discipline, linking, linear traces and
demonic modules. It includes the linking laws, the refinement comparisons
and their upstream counterexamples, including the failure of set
refinement preservation under nondeterministic filtering. The separate silent-loop test checks
termination insensitivity. The satisfiability module includes proof-mode
tactics for saving and resuming resource contexts. Weak embeddings support
token-threaded basic updates and proofs in either logic. The Iris
satisfiability construction includes allocation, switching and closing.
The tests reopen a closed resource and combine two resource algebras
in a single ghost signature. The 22-file foundation includes the
precondition and postcondition wrappers, their link theorem,
composition in both logics, implementation and I/O discipline.
The first Hotpot modules add the no-step transition system and
an authoritative minimum algebra over the original ordinal trees.
The ordinal later modality includes allocation, Löb induction,
strict-decrease elimination and proof mode instances. Hotpot's ghost
signature supports packaged states with state-sized ordinal choices
and fancy-update soundness. The simulation module includes the
impredicative loop, unary handlers, alternating binary simulation,
suspension, switching and both trace and I/O adequacy. Expression
rules include evaluation contexts, binding, switching and elimination
back to module simulations. The Hotpot combinators cover mapping,
sequential products, state transformation, wrapper filters, named
link handlers and functional routing. `DimSum.Iris.Iris` provides
the upstream Hotpot import set. `DimSum.Iris.BiOwn` provides resource
ownership for the heap and memory developments. The assembly module
includes the operational semantics, syscall interface, syntactic and
semantic linking, contextual refinement and deeply embedded instructions.
The Rec module covers provenance and heaps, the operational and static
languages, the two call and return proof principles, closing, both
directions of linking and contextual refinement. A Lean client proves
contextual correctness of a constant fold and checks the wrapper rule.
The heap module supplies ownership, lookup, allocation, updates
and deallocation at both cell and block granularity. Its trader and
broker handle ownership transfer and updates across two embeddings. Assembly memory
has a separate authority and trader for integer addresses.
The Rec-to-Asm wrapper includes horizontal composition and the full
stack example. The earlier heap bijection in `Examples.RecHeapBij`
tracks private blocks, shared origins and agreement on statics.
The second heap bijection wrapper has vertical composition
with itself and with Rec-to-Asm, including iteration. The verified
compiler passes cover SSA renaming, linearization, promotion of stack
variables to let bindings in Linear Rec and assembly code generation.
`compile_correct` composes all four passes and the wrappers for a
single function. The compiler tests compare both complete instruction
lists and prove refinement of the recursive sum example.
The interaction-tree modules include strong and weak bisimulation,
translation, recursive calls and the guarded interpreter used by DimSum.
The state, choice and visible events include shrinking into small trees
with a strong round-trip theorem. The independent program-logic
interface records the current thread and whether a step can yield.
The pinned `irefines.v` has imports only. Its proposed refinement
relation and correspondence are commented out.
`DimSum.Spec` provides the smaller specification language and proves
its weak equivalence and sequencing laws via interaction trees.
`DimSum.SpecMod` connects it to traces and the two step tactics.
`DimSum.Iris.Spec` supplies Hotpot rules for its actions and choices.
The Hotpot Rec rules include function contracts, raw and expression
steps, initialization and linking in both directions.
The assembly rules cover register collections, memory operations,
jumps, target syscalls and link dispatch. The Hotpot wrapper proves
exchange of single cells, blocks and stacks, the function prologue and
epilogue, and both directions of calls and returns on the target side.
The initialization test allocates both language resources and the
wrapper in one ghost signature at the universe used by Spec.
The Hotpot interaction-tree rules support Pseudo's state components,
internal and external calls, and the Rec heap interface.
The echo examples prove nine trace refinements. They include the
unbuffered and buffered contracts, separate modules written in Spec
or Pseudo, and two links between wrapped Rec and assembly. Both links
refine the syscall specification. One implements `getc` in assembly.
The other keeps `getc` in Rec and shares a cell with an assembly
`read` across a syscall.
The source-linking test selects the Rec implementation of each
contract. The wrapper test carries a shared location through an
assembly increment and two print calls. The buffer proof links a
handwritten reader to a compiled main function and a compiled
recursive callback. The linked assembly refines the specification
of reads through the first zero and a final jump with the sum.
The coroutine library verifies the 41-instruction yield routine and
its use with two separately wrapped Rec programs. `coro_spec` proves
that this assembly link refines a single wrapper around the Rec
coroutine link. The compiled stream example links `yield`, `main`,
`stream` and `print`. Its top-level specification prints 0 and 1 and
returns 2 when the caller satisfies the entry and syscall assumptions.
The integer–pointer cast example links the compiler result with the
two identity routines and an exit syscall. An angelic choice recovers
the original location from its recorded provenance and offset.
The `memmove` example proves directional copying of an arbitrary
list. Its compiled client moves two cells one cell to the right and
prints 1 and 2 under the stated entry and syscall assumptions.
The assembly interaction tree and the transition semantics refine one
another for every instruction table. Rec has both refinements for
arbitrary label parameters. The additional Lean test
`DimSumTest.ITree.Rec.compile_interpreters` checks the compiler
refinement between the two interpreters using the original wrapper.
The package has no dependency on the parent project.

```lean
import DimSum

open DimSum Iris.Std Iris.Std.PartialMap

example (x y : Nat) :
    (ofList [(1,x),(1,y)] : Std.ExtTreeMap Nat Nat) !! 1 = some x :=
  (list_to_map_lookup_Some _ _ _).mpr ⟨0, rfl, by simp⟩
```

## Verification

The package pins Lean 4.36.0 and Iris-Lean
`dd3afcc7bf8f47737f92249b08ecbc0cf254c9aa`. Build from this directory.
The manifest also pins Qq, Batteries and the [Coinductive library](https://github.com/ISTA-PLV/coinductive)
at `e9b076be95c23b03577cd3041ce55f20df214a9b`. The latter supplies the
polynomial coalgebra for interaction trees. For an offline build, place separate
Git checkouts at the recorded revisions in `.lake/packages/`.

```bash
lake build
lake env lean AxiomReport.lean
lake check
```

The trust checks for translated proofs are the library and test build,
inspection of `#print axioms` on the main results, and isolated kernel
replay. Standard Lean axioms are `propext`, `Classical.choice` and
`Quot.sound`. Include tests in `DimSumTest` and import all translated
modules in the checked targets. Inspect the build messages or run
`lake env lean DimSumTest/Name.lean` on the relevant test file.

`AxiomReport.lean` also checks the declarations in the imported DimSum
and DimSumTest modules for placeholders and collects axiom dependencies
of safe entries. This catches holes introduced by elaboration, even
without a placeholder in the source. The report follows types and bodies from
every library and client theorem and every DimSum alias through imports.
The [review guide](review/README.md#additional-checks) explains how
it handles repeated equation lemmas and compiler-generated recursion
helpers. It reports any unsafe or partial declaration in the logical
closure as an error. Interpret runtime annotations separately. The toolchain marks
operations on numbers, strings and arrays with `extern` or
`implemented_by`. It also generates unsafe `ctorIdx._impl`
implementations for inductive types. Kernel replay uses the logical
definitions. The report lists runtime overrides without following
them as proof dependencies.

Run `lake check` on a host that supports the Bubblewrap sandbox.
Replay with isolation disabled is only a diagnostic.
Review correspondence with upstream separately, including proof structure.

## License

See the [upstream BSD license](LICENSE) and [std++ license](LICENSE.stdpp).
Material adapted from Iris-Lean retains its [Apache 2.0 license](LICENSE.iris-lean)
and [notice](NOTICE.iris-lean). The InteractionTrees 5.2.1 adapters
retain the [DeepSpec MIT license](LICENSE.itree).
