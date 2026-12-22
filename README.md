# DimSum and Hotpot for Lean

This standalone package is the starting point for a structurally faithful
port of [the Rocq development at `be5a4cc`](https://gitlab.mpi-sws.org/iris/dimsum/-/tree/be5a4ccb58f985a7024f62afea362d0e404601bd).
It currently contains the package setup only. **Zero upstream declarations
have been translated.** The library root is empty and the test root checks
that the library and the Iris proof mode can be imported.

The package pins Lean 4.36.0 and Iris-Lean
`dd3afcc7bf8f47737f92249b08ecbc0cf254c9aa`. Build from this directory.
The manifest also pins Qq and Batteries. For an offline build, place separate
Git checkouts at the recorded revisions in `.lake/packages/`.

```bash
lake build
lake check
```

The trust checks for translated proofs are the library and test build,
inspection of `#print axioms` on the main results, and isolated kernel
replay. Standard Lean axioms are `propext`, `Classical.choice` and
`Quot.sound`. Include tests in `DimSumTest` and import all translated
modules in the checked targets. Inspect the build messages or run
`lake env lean DimSumTest/Name.lean` on the relevant test file.

Run `lake check` on a host that supports the Bubblewrap sandbox.
Replay with isolation disabled is only a diagnostic.
Review correspondence with upstream separately, including proof structure.
See the [upstream BSD license](LICENSE).
