# Comparing the compiled libraries

The report reads Rocq proof terms, including `Qed` proofs, and the Lean
declarations named by `rocq_alias`. It also checks examples against data
extracted from the compiled Rocq programs. See the [findings](DISCUSSION.md)
and the [file-by-file correspondence](../PORTING.md). These tools are
optional. Using the Lean library requires no Rocq installation.

## Reproduce

Use a clean, trusted checkout of [DimSum at be5a4cc](https://gitlab.mpi-sws.org/iris/dimsum/-/tree/be5a4ccb58f985a7024f62afea362d0e404601bd)
with its [dependencies](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/coq-dimsum.opam)
on the search path. The reference build used Rocq, its runtime and
Stdlib 9.2.0, Iris `dev.2026-11-29.1.4750006f`,
std++ `dev.2026-11-27.2.4bfcd9aa`, RecordUpdate 0.3.6, ITree 5.2.1
and Paco 4.2.3. The native query uses the Rocq 9.2 OCaml interface,
including the development files for `rocq-runtime.vernac`. It was tested
with OCaml 4.14.2 and ocamlfind 1.9.8. The Python scripts use the
standard library of Python 3.9 or newer. See [local Rocq setup](#local-rocq-setup)
for a separate switch with these versions.

Run these commands in the [Lean repository](../README.md). Set `src`
to your Rocq checkout if you keep it elsewhere.

```sh
src="$PWD/.lake/dimsum-rocq"
git -C "$src" diff --exit-code be5a4ccb58f985a7024f62afea362d0e404601bd -- \
  _CoqProject dimsum dimsum_examples
make -C "$src" -j2
lake --no-cache build
python3 review/compare.py "$src" --show dimsum.examples.compiler.compiler.compile_correct
python3 review/compare.py "$src" --programs --clients --trust --rocq-check
```

The Git comparison should print no changes. Rebuild both libraries
after edits. The query checks the `.glob` digests, logical module names
and agreement between source and compiled aliases. It cannot detect
every stale proof body. It compiles a native Rocq plugin and temporary
clients under `.lake`, then removes the temporary directory. Use the
normal [trust checks](../README.md#verification) for any proof claim.

## Reading the report

* Each active `.v` path in `_CoqProject` has one Lean file with that path
  and revision in its header. For the 79 files, all 297 distinct internal
  library dependencies occur in the compiled Lean module headers.
  All 115 `Require Export` edges are public. Another 72 are public in
  Lean. The query uses the source position of each `.glob` library
  reference to find its `Require` mode. It compares direct edges, ignoring
  duplicates, ordering and transitive visibility. See
  [imports and visibility](../PORTING.md#imports-and-visibility).
* Within each file the 4,176 shared source names appear in the same order.
  Repeated names use their first source offset. The check reads the
  `prf`, `def`, `inst`, `ind`, `rec`, `constr`, `proj`, `abbrev` and `ax`
  records. It also checks the 4,274 compiled alias targets, including
  names omitted by the source index. Of these, 4,238 have compiled
  counterparts. The other 36 are 35 abbreviations and the `r2a_compile`
  tactic. The `void` alias belongs to `Spec` and refers to the same empty
  type used by `ITree.Upstream`.
  [Public.lean](Public.lean) resolves each target through an ordinary
  `import DimSum` and checks that definitions still expose their bodies.
* The pairs include all 194 inductive types, all 480 constructors and
  all five source assumptions. All 2,332 paired opaque Rocq proofs have
  a theorem or opaque declaration in Lean. For each paired declaration,
  Rocq retyping and Lean's `Meta.isProp` agree on whether its type is a
  proposition, including the 33 data-valued `Qed` declarations. This
  distinction says nothing about a type-valued argument inside the
  declaration. The result sort of each inductive is checked separately
  against the predicate or type produced by its Lean translation.
  The comparison reports the seven unpaired registration objects.
  Another 325 generated eliminators
  and 99 program obligations belong to paired parents. See
  [reading Rocq names](../PORTING.md#reading-rocq-names).
* For each direct argument whose type ends in a sort, the query records
  the number of arrows and whether the sort admits data. The sequence
  for `forall_to_ex2` is `0T 0T 0T 1P 3T 2P 2T`. In particular, the
  last parameter takes two arguments and can return data. Use `--show`
  to see these sequences. The query recognizes the five universe
  abbreviations in Lean and looks through lets. It does not unfold
  arbitrary aliases, match binders by name or compare universe levels.
  At this pin 1,468 nonempty sequences agree. In 614 cases the lists of
  arities differ, for example when a bundled Rocq BI becomes a carrier
  and a typeclass in Lean or a seven-argument relation has a Lean type
  alias. The other 2,156 pairs have no such direct arguments on
  either side.
* A second pass expands reducible Lean abbreviations along the same
  arrow spines. This exposes both seven-argument relations in
  `link_comm` and the type argument of `ITreeGS.itreegs_interp`.
  Of all 4,238
  pairs, 3,696 now have identical lists (including empty ones). For
  236 others the nonempty sequence in Rocq occurs in order in a
  longer Lean list. In the remaining 306 cases only Lean has entries.
  This check detects missing or reordered arities and result sorts.
  It cannot disambiguate arguments with identical entries, inspect
  inside arbitrary Rocq definitions or establish type equivalence.
* For each body the query follows internal references through unpaired
  helpers until it reaches a paired name. It counts a reference to a
  `prf` once per caller and includes implicit arguments and types inside
  the term. It excludes the separate signature of the caller and
  references to external libraries. `--extra` lists every additional
  reference in Lean and groups them by the rules in the [review](DISCUSSION.md).
* `--show` takes a complete Rocq name. It keeps the library totals and
  limits the individual proof references to this caller unless you also
  select `--extra`. It separately displays signature and body references,
  including definitions, instances, constructors and
  projections. It also lists proofs reachable only through the Rocq
  body, following indirect paths through named definitions and instances.
  It runs Rocq's `Print Assumptions` and Lean's `#print axioms` on
  the selected pair. These queries follow dependencies outside DimSum.
  `--extra` gives the counts for each [such starting declaration](DISCUSSION.md#following-intermediate-declarations).
  For `compile_correct`, look for the four `pass_fn_correct`
  lemmas, the wrapper refinement lemmas and `r2a_bij_vertical_N`.
  Compare the [proof](../DimSum/Examples/Compiler/Compiler.lean) with the
  [source](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/dimsum_examples/compiler/compiler.v#L47-93)
  to check their arguments. A match of names cannot check the statements,
  chosen invariants, order of applications or strength of premises.

| Callers | Direct lemma uses in both | Only Rocq | Only Lean |
| --- | ---: | ---: | ---: |
| 2,019 proofs | 6,510 | 10 | 506 |
| 915 definitions and 346 named instances | 166 | 3 | 39 |
| 5 automatically named instances | 3 | 0 | 6 |

Eight proof differences concern the reduction of interaction trees.
Two are intermediate facts the corresponding branches close without.
The three differences in definitions are laws carried by the
ordinal typeclass instances. The [review notes](DISCUSSION.md) give
the locations and a breakdown of additional uses.

## Program bodies

`--programs` reads the Rocq kernel terms of 131 closed data definitions
from the examples and four parameterized assembly helpers. It generates
a Lean module with 135 equalities to the corresponding Lean declarations.
To see one generated goal, add `--show dimsum.examples.memmove.memcpy_asm`.

| Rocq type or group | Number |
| --- | ---: |
| Rec `fndef` and Linear Rec `lexpr` | 27 + 3 |
| Maps from names to functions or integers | 17 + 10 |
| Assembly tables and lists of deep instructions | 25 + 3 |
| Name sets and address sets | 2 + 8 |
| Integers and register lists | 28 + 8 |
| `yield_swap_reg`, `asm_fn_prologue`, `asm_fn_epilogue` and `asm_fn` | 4 |

[The translator](programs.py) maps references through the compiled aliases.
It decodes signed integers and byte strings, preserves binder indices,
and translates lists, map updates, unions, lookup, locking and arithmetic.
A function's proof of static syntax is recomputed in Lean. The other
constructor fields are taken from Rocq. For generated assembly, the check
uses `r2a_compile_success` and computation to compare the instruction list
under `deep_to_asm_instrs`. Handwritten register actions are checked as
functions, so no register samples are required.

This tests equality in the Lean model after translating the data. The
translator omits universe levels, casts, binder types and external type
and dictionary arguments. It interprets names such as `deep_to_asm_instrs`
by their Lean counterparts. The check covers the listed data, excluding
specifications, program logics and the semantics of the compiler passes.
The latter have their own proof dependencies and clients.

## Additional checks

`--clients` compiles each paired Rocq and Lean example here. The
[compiler client](Compiler.lean) imports the [behavior test](../DimSumTest/Examples/Compiler/Behavior.lean)
from the default build. It checks the same seven instructions and
address range as the [Rocq client](Compiler.v) for any integer result.

`--rocq-check` runs `rocq check -silent -o` on every active module
before loading the comparison plugin. The checker recursively replays
their dependencies and prints the assumptions of the whole environment.
With the reference switch this includes five assumptions from DimSum,
seven from Stdlib and `ITree.Axioms.guarded_choice`. Use `--show` to find
which assumptions a particular result uses. See the [Lean counterparts
of the source assumptions](../PORTING.md#dimsumaxiomsv).

`--trust` runs [AxiomReport.lean](../AxiomReport.lean), which can also
run separately with `lake env lean AxiomReport.lean`. It compares the
source trees with the imported modules in both directions, then scans
every library and test entry. Rebuild after changes to source contents.
The same equation lemma can occur in several module files, so the
report gives both raw and distinct counts.
For example, a local copy of `val_to_bool.eq_2` in
`DimSum.Examples.Compiler.Codegen` refers to a private match equation.
The audit includes direct dependencies of each alternate body as
well as the proof selected on import.

The audit identifies unsafe implementations of `ctorIdx` by checking
the index and its compiler mapping. Partial `_unsafe_rec` helpers must
have a safe base in the same module to be counted as generated.
The report lists other runtime annotations separately. The proof
dependency walk follows types and bodies through imports. It rejects
an unsafe or partial declaration there and permits only `propext`,
`Classical.choice` and `Quot.sound` as axioms. It does not replay
the kernel or follow native implementations as proofs.

At the pinned Lean version the audit visits 31,669 declarations from
12,050 roots. The three standard axioms above are the only ones used.
There are 81 `extern` and 70 `implemented_by` annotations in this
closure. Of the latter, 65 implement constructor indices. The rest
cover `Array.foldlM`, `Nat.repr` and the three `Lean.Name` constructors.
The package modules also contain 61 generated unsafe index helpers
and 69 partial recursion helpers, all outside the logical closure.
The package has no other runtime annotations. The pinned Iris-Lean
[proof mode](https://github.com/leanprover-community/iris-lean/blob/dd3afcc7bf8f47737f92249b08ecbc0cf254c9aa/Iris/Iris/ProofMode/SynthInstanceAttr.lean#L312-L351)
uses unsafe code to deserialize tactics and register attributes. Those
operations run during elaboration and do not occur in the proof terms.

## Local Rocq setup

The following recipe targets Linux with opam 2.5.2, Bubblewrap, Git,
GNU Make, a C toolchain, Linux userspace headers,
`pkg-config` and GMP development headers.
It creates a separate opam root under `.lake`. The pinned package
index contains the Iris and std++ versions required by the reference
build. Run this once from the top of your Lean working tree. Downloading the
packages and cloning the upstream source require network access.

```sh
(
  set -eu
  unset OPAMSWITCH
  export OPAMROOT="$PWD/.lake/review-opam"
  mkdir -p .lake
  opam init --bare --no-setup --no-opamrc
  opam switch create --no-switch review \
    --packages=ocaml-variants.4.14.2+options,ocaml-option-flambda
  opam repository add --switch=review coq-released https://rocq-prover.org/opam/released
  opam repository add --switch=review iris-dev \
    'git+https://gitlab.mpi-sws.org/iris/opam.git#8e7da9e5656d234e0376e558df6769dc8b1f7514'
  opam install --switch=review ocamlfind.1.9.8 coq.9.2.0 rocq-stdlib.9.2.0 \
    rocq-elpi.3.8.0 rocq-stdpp.dev.2026-11-27.2.4bfcd9aa \
    rocq-iris.dev.2026-11-29.1.4750006f coq-record-update.0.3.6 \
    coq-paco.4.2.3 coq-itree.5.2.1
  src="$PWD/.lake/dimsum-rocq"
  git clone --no-checkout https://gitlab.mpi-sws.org/iris/dimsum.git "$src"
  git -C "$src" checkout --detach be5a4ccb58f985a7024f62afea362d0e404601bd
)
```

For each session, open a shell with this switch and follow
[Reproduce](#reproduce). Use `exit` to return to the original shell.

```sh
opam exec --root="$PWD/.lake/review-opam" --switch=review --set-root --set-switch -- sh
```
