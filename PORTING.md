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
| dimsum/base.v | Base | big_sepS_dom |

1 of the 79 active files in [`_CoqProject`](https://gitlab.mpi-sws.org/iris/dimsum/-/blob/be5a4ccb58f985a7024f62afea362d0e404601bd/_CoqProject)
is complete. Next is `Ax.eq_rect_eq` at `dimsum/axioms.v` line 7.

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
  `simplify_map_list` rewrites closed insertions with decidable side
  conditions. For inclusion and lookup goals use
  `map_list_included_insert` and `map_list_included_is_Some` directly.
  This leaves procedural Ltac search out of the public interface.
* **Lean idiom (2), lines 376, 429 and 1421–1840.** The section-local
  specializations of `map_img` and `kmap` use implicit type arguments on
  `DimSum.map_img` and `Iris.Std.FiniteMap.kmap`. The big operators follow
  Iris-Lean's scoped notation. Rocq's validity coercion on wands becomes
  an explicit `⊢`. Proof-mode tactics are imported privately as upstream.
  The frame rules use `BIUpdate` and the paired-map insertion rule is
  named `bigSepM2_insert_elim` in the pin. These results quantify over
  `BI PROP`. No choice of ghost functors is needed here.
