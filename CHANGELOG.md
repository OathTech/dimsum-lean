# Release notes

## 0.0.1

**Early alpha.** AI agents built this Lean port, its proofs, tests,
review tools and documentation. Expect changes to names, interfaces
and automation. Pin the commit you review.

### What's included

* The standalone `dimsum` package targets [Lean 4.36.0](lean-toolchain).
  It covers the 79 active Rocq files at
  [be5a4cc](https://gitlab.mpi-sws.org/iris/dimsum/-/tree/be5a4ccb58f985a7024f62afea362d0e404601bd).
  Start with the [build instructions and first proof](README.md#build-and-check).
* [DimSum](PAPERS.md#dimsum) provides modules, traces, simulations,
  linking and the Rec-to-Asm compiler. [Hotpot](PAPERS.md#hotpot)
  provides the Iris program logic, including the [Echo](PAPERS.md#echo)
  and [Buffer](PAPERS.md#buffer) examples.
* The [Lean clients](DimSumTest.lean) exercise the public interfaces.
  They distinguish [wrong Rec results](review/DISCUSSION.md#a-wrong-result-in-rec)
  and [wrong assembly returns](review/DISCUSSION.md#the-compiled-return-value)
  and check how the proof mode handles [open witnesses](review/DISCUSSION.md#open-witnesses-in-the-proof-mode).

### What to check before relying on a result

* Tree refinement allows [silent divergence](DimSumTest/Silent.lean).
  It gives no termination guarantee.
* [`compile_correct`](DimSum/Examples/Compiler/Compiler.lean) applies
  to one successfully compiled function. The caller supplies the
  entry address, function table and memory layout. The
  [constant-function test](DimSumTest/Examples/Compiler/Behavior.lean)
  checks a particular family of calls at the open assembly interface
  and proves that the wrapped specification rejects every wrong
  integer result for this family.
* Hotpot uses Iris-Lean's natural-number step indices. Its
  [adapters](DimSum/Iris/Adapter) support larger state universes.
  [Import visibility](PORTING.md#imports-and-visibility) and
  [rule selection](review/DISCUSSION.md#choosing-a-step) can differ
  from Rocq.
* [Kernel replay and the axiom audit](README.md#verification) check
  the Lean results. Assess the translation separately using the
  [source correspondence](PORTING.md) and the optional
  [compiled comparison](review/README.md). The comparison cannot
  establish equivalence of statements or semantics.
