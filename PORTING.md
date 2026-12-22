# Source correspondence

Paths and line numbers refer to
[DimSum and Hotpot at be5a4cc](https://gitlab.mpi-sws.org/iris/dimsum/-/tree/be5a4ccb58f985a7024f62afea362d0e404601bd).
Each Lean file follows the corresponding source in order. Search the code
for `rocq_alias dimsum.core.` or `rocq_alias dimsum.examples.` followed by
the path and declaration. `DimSum.Stdpp` supplies additional std++ operations.
`DimSumTest` contains extra Lean clients. Neither counts toward upstream
coverage. Consumer references below identify the source uses checked against
the port. Only consumers in the coverage table have themselves been ported.

## Coverage

| Rocq file | Lean module under DimSum | Last declaration |
| --- | --- | --- |
| dimsum/base.v (partial) | Base | map_to_list_union |

0 of the 79 active files in [`_CoqProject`](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/_CoqProject)
are complete. Next is `subseteq_eq` at `dimsum/base.v` line 717.

Differences are recorded with each source file. The numbers identify
(1) an upstream defect or design problem, (2) a Rocq-specific feature
with a different Lean idiom, (3) a requirement of an actual client, or
(4) a limitation of the pinned Iris-Lean interface. A blocked consumer
remains open. Comments and aborted proofs supply no results.

## dimsum/base.v

* Lines 111–121 and 261–277. `SplitAssumeInj` and its higher arities mark
  injectivity patterns. `dimsum_examples/rec.v` lines 1651 and 1677 supply
  such markers explicitly. `SqSupsetEq` supplies `⊒` for the relation in
  `itree/small_itree.v`.
* Lines 280–355. `map_union_weak` updates only the second map's keys.
  The insertion proof splits on the key and then on the second lookup.
  See the heap update in `dimsum_examples/heapUR.v` and both uses
  of `map_union_weak_insert` in `dimsum_examples/memmove.v`. `fresh_map`
  zips the enumeration with a fresh list of the same length. The
  no-duplicates proof on the fresh values gives injectivity by swapping the
  pairs. `rec.v` lines 51–65 also inspect how the fresh values were chosen.
  `Infinite` therefore carries the selector as well as its laws.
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

### Encoding differences

* **Lean idiom (2), lines 1–277.** Lean record updates, pattern matching,
  `cases`, rewriting and typeclass inference take the place of RecordSet,
  Ltac, ssreflect syntax, hint databases and the `sqsupseteq_rewrite`
  registration for Rocq setoid rewriting. `SqSupsetEq.sqsupseteq` has
  scoped infix notation. The marker classes wrap a proof of `True` in a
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
  on a missing row defaults to the empty map. The enumeration order is
  that of the chosen Lean instance. No cross-language identity of the
  selected fresh bijection is claimed.
* **Iris-Lean interface (4), lines 424–450 and 702–713.** The first-key
  induction in std++ rewrites the remaining enumeration by equality.
  `Iris.Std.LawfulFiniteMap.toList_insert` promises only a permutation.
  `DimSum.map_list_ind` carries the actual list tail and its `ofList` map
  together, using `toList_noDupKeys` and `ofList_toList`. This keeps
  the order for `kmap` and gives exactly the permutation required for
  disjoint union. Neither proof assumes order independence without proof.
