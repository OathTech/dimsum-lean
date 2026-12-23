# DimSum and Hotpot for Lean

DimSum lets you compare the behavior of programs written in different
languages. Hotpot is an Iris program logic for proving those refinements
one component at a time. This standalone Lean 4 package translates the
79 active files in the [Rocq development at be5a4cc](https://gitlab.mpi-sws.org/iris/dimsum/-/tree/be5a4ccb58f985a7024f62afea362d0e404601bd),
including the Rec-to-Asm compiler and its clients.

* [Paper guide](PAPERS.md) locates definitions, rules and worked examples.
* [Source correspondence](PORTING.md) tracks declarations, proofs,
  downstream uses and differences from the pin.
* [Review](review/DISCUSSION.md) describes checks that distinguish
  closely related statements and programs.

## Build and use

Use Lean 4.36.0. Run the following commands from the directory containing
[this package](lakefile.toml). The default build includes the library and
[its Lean clients](DimSumTest.lean). It requires no Rocq installation.

```sh
lake build
lake env lean AxiomReport.lean
lake check
```

For a separate project with a sibling `dimsum` directory, add this entry
to its `lakefile.toml` and run `lake update dimsum` in the client.

```toml
[[require]]
name = "dimsum"
path = "../dimsum"
```

The [manifest](lake-manifest.json) pins [Iris-Lean](https://github.com/leanprover-community/iris-lean/tree/dd3afcc7bf8f47737f92249b08ecbc0cf254c9aa/Iris),
[Coinductive](https://github.com/ISTA-PLV/coinductive/tree/e9b076be95c23b03577cd3041ce55f20df214a9b),
Batteries and Qq. For an offline build, put separate checkouts of
the recorded revisions in `.lake/packages/` under the package names
from the manifest. Run `lake --no-cache build`.

## Try a proof

A `ModTrans` packages a state type and a transition relation. Each step
chooses an optional event and a predicate on successor states. Here the
initial state `false` takes one silent step to `true`. Each step from
`true` then emits 7 and returns to `true`. Save the following as
`Example.lean` and run `lake env lean Example.lean`.

```lean
import DimSum.ProofTechniques

open DimSum

namespace Example

-- The first step is silent. Each subsequent step emits 7.
abbrev two : ModTrans Nat :=
  ⟨fun (ready : Bool) event next =>
    event = (if ready then some 7 else none) ∧ next = (true = ·)⟩

theorem emits : false ~{two, tcons 7 tnil}~>ₜ (true = ·) := by
  apply TTraceStepNone
  · exact ⟨rfl, rfl⟩
  rintro _ rfl
  apply TTraceStepSome
  · exact ⟨rfl, rfl⟩
  rintro _ rfl
  exact TTraceEnd rfl .nil

#print axioms emits

end Example
```

`TTraceStepNone` and `TTraceStepSome` require a proof for every state
allowed by the successor predicate. Here `rintro _ rfl` identifies the
unique successor. `TTraceEnd` closes the trace at that state. It does
not require the machine to halt.

## Proving refinement

In `trefines implementation specification` the implementation comes
first. Every tree trace of the implementation must be admitted by
the specification. The [silent-loop client](DimSumTest/Silent.lean)
shows why refinement alone gives no termination guarantee. The
[Rec client](DimSumTest/Examples/RecBehavior.lean) shows that a wrong
integer result is nevertheless observable.

There are three useful entry points.

| Starting point | When to use it |
| --- | --- |
| [`sim_trefines`](DimSum/ProofTechniques.lean) | Convert between the coinductive `DimSum.sim` on initial states and tree-trace refinement, in either direction. |
| [`tsim_implies_trefines`](DimSum/ProofTechniques.lean) | Prove `tsim` for an arbitrary ordinal. The judgment tracks progress and a pending specification trace. |
| [`sim_adequacy` and `sim_io_adequacy`](DimSum/Iris/Sim.lean) | Prove a simulation in Iris. Both require `VisNoAng` on the specification. I/O adequacy also requires `RespectfulIO` on the implementation. |

### Taking a step

[ProofTechniques.lean](DimSumTest/ProofTechniques.lean) gives the two
states of `two` local `TStepI` and `TStepS` rules. The proof
`delayed_refines_ready` takes two implementation steps and matches
the event. The reverse proof `ready_refines_delayed` takes one
implementation step and constructs a two-step specification trace.

Each shorthand applies one theorem and reduces its continuation
by definitional simplification. Import `DimSum.ProofTechniques` and
`open DimSum` to use them.

| Goal | Shorthand | Theorem | What remains |
| --- | --- | --- | --- |
| `tsim`, empty pending trace | `tstep_i` | `tsim_tstep_i` | Step the implementation and record the event to match. |
| `tsim` | `tstep_s` | `tsim_tstep_s` | Take a silent specification step or match the next pending event. |
| `tsim`, empty pending trace | `tstep_both` | `tsim_tstep_both` | Produce a matching specification trace and resume with no pending event. |
| `thas_trace` | `tstep_trace` | `thas_trace_tstep_s` | Extend the trace proof by a specification step. |

Lean infers the postcondition of a step through the corresponding
instance. For a different rule, apply the theorem directly and pass
`h` by name. [Steps.lean](review/Steps.lean) shows how to select a
generic rule even with a local rule in scope.

## Larger examples

* [Linking](DimSum/Link.lean) composes a state transformation, a map
  and a sequential product. The two implementation modules in
  `link_mod_trefines` need `VisNoAng`. The [wrapper proof](DimSum/Prepost.lean)
  `prepost_link` also tracks the resources that cross the boundary.
* [`compile_correct`](DimSum/Examples/Compiler/Compiler.lean) proves
  refinement for **one** successfully compiled Rec function given its
  entry address, function table and initial memory layout. Use
  [`rec_to_asm_combine`](DimSum/Examples/RecToAsm2.lean) for separate
  components. The [recursive sum](DimSumTest/Examples/Compiler/Compiler.lean)
  and the [two interpreters](DimSumTest/ITree/Rec.lean) show how clients
  supply the premises.
* [Hotpot](DimSum/Iris/Iris.lean) uses `Tgt` for the implementation
  and `Src` for the specification. `sim_gen` is the unary judgment
  for either side. `DimSum.Hotpot.sim` relates the two sides. The
  [Echo proofs](PAPERS.md#echo) link Rec, Pseudo and assembly.
  [Buffer](DimSum/Examples/Iris/Buffer.lean) links a handwritten
  assembly reader with a compiled main function and recursive callback.

For the full library use `import DimSum`. In a file beginning with
`module`, use `public import DimSum` if your public declarations
mention types from DimSum. In a Hotpot proof,
`open scoped DimSum.Hotpot` enables the `WP` notation and scoped
instances for Spec and interaction trees.
The [satisfiability client](DimSumTest/Satisfiable.lean) uses
`iSatStart h`, `iSatStop h'` and `iSatMono h'` to save and resume
both named contexts. [WeakEmbed.lean](DimSumTest/Iris/WeakEmbed.lean)
uses `imodintro @ᵂ` for embeddings between BI carriers at different
universe levels.

## Verification

The trust checks are the library and client build, inspection of
`#print axioms` on the headline results, and isolated kernel replay
with `lake check`. The latter requires a working Bubblewrap sandbox.
Replay with isolation disabled is only a diagnostic. For a focused
axiom report run, for example, `lake env lean DimSumTest/Iris/Sim.lean`.
The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[AxiomReport.lean](AxiomReport.lean) also inspects the imported library
and test declarations. It follows types and proof terms through imports,
including alternate bodies of generated equation lemmas. It reports
unexpected axioms and rejects unsafe or partial declarations in the
logical dependency graph. It lists runtime overrides separately. Lean's
kernel uses the logical definitions of operations such as arithmetic,
including when the compiler uses `extern` or `implemented_by`.

The [compiled comparison](review/README.md) is a separate review of
the translation. It checks the active inventory, imports, declaration
order and selected type and proof properties. It also runs paired clients
and checks program data extracted from Rocq. A successful replay checks
the Lean statements. It cannot establish that the translation matches
the intended source.

## Credits and licenses

This port uses the [BSD 3-Clause license](LICENSE) of
[DimSum and Hotpot](https://gitlab.mpi-sws.org/iris/dimsum/-/tree/be5a4ccb58f985a7024f62afea362d0e404601bd).
The headers of adapted files identify their sources.

* The [Iris code](third_party/iris/LICENSE) and [std++](third_party/stdpp/LICENSE)
  use BSD 3-Clause. The Iris code license excludes its upstream `docs/`
  and `tex/` directories.
* Adaptations from Iris-Lean retain the [Apache 2.0 license](third_party/iris-lean/LICENSE)
  and [notice](third_party/iris-lean/NOTICE). The tag named in that notice
  belongs to [Iris-Lean](https://github.com/leanprover-community/iris-lean/tree/copyright-notices).
* The [interaction-tree adapters](DimSum/ITree/Adapter) include material
  from InteractionTrees 5.2.1 under the [DeepSpec MIT license](third_party/itree/LICENSE).
