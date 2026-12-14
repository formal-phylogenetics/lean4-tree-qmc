# TREE-QMC (Han, Molloy 2023), in Lean

[![Lean Action CI](https://github.com/formal-phylogenetics/lean4-tree-qmc/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-tree-qmc/actions/workflows/lean_action_ci.yml)

This repository is a Lean 4 formalization of Yunheng Han and Erin K. Molloy (2023), "Improving
quartet graph construction for scalable and accurate species tree estimation from gene trees",
Genome Research 33(7), 1042-1052, [doi:10.1101/gr.277629.122](https://doi.org/10.1101/gr.277629.122),
with its Supplemental Materials. TREE-QMC estimates a species tree from gene trees by the divide and
conquer of weighted Quartet Max Cut: at each step it forms a graph on the taxa of the current
subproblem, whose edges weigh the quartets of the gene trees, and seeks a max cut. The paper
normalizes the quartet weights for the artificial taxa that the divide phase introduces, with
importance values from the hierarchy of subproblems, and computes the graph directly from the gene
trees, without listing their quartets: `O(s² n)` per gene tree for a subproblem with `s` taxa, by
counting quartets through subtree sizes and prefix sums along paths, and `O(n³ k)` for the whole
method on `n` species and `k` gene trees when the division is perfectly balanced.

Every mathematical claim of the paper and of its supplement is formalized and proved: the
normalization (Eqs. 1-5), the agreement of the graph built from gene trees with wQMC's graph, the
counting identities of the singly labeled and multilabeled cases (Eqs. 6-13, Lemmas 1-2), the
supplement's Lemmas 4-6 and Theorems 4-5 on Algorithms 1-3, the running times (Theorems 1-3,
Lemma 3), the divide-and-conquer framework, and the worked examples of Figs. 1, 6, S13 and S14.
The formalization is unconditional. Several algorithms and formulas of the supplement are
misprinted, each with one sensible reading, which is the one formalized; the normalization holds
only when every species is in each gene tree, as later work observed. The paper belongs to the hub
[lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree), in the
collection rooted at [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).

## Status

| Part of the paper | Status |
| --- | --- |
| The quartet graph of wQMC, built from weighted quartets or from gene trees (Methods; Eq. 13) | Proved |
| Normalization (Eqs. 1-5, Fig. 1) | Proved, with every species in each gene tree; refuted without (E1) |
| Singly labeled gene trees (the path argument, Eqs. 6-10, Fig. 6) | Proved |
| Multilabeled gene trees, case 1 (Eqs. 11-12, Lemmas 1-2, the multilabel example) | Proved |
| Supplement, Sections 5.2-5.3 and 5.6 (Eqs. 3-12, Lemmas 4-6) | Proved, Lemma 4 with Eqs. 15-16 corrected (E6) |
| Algorithms 1-3, Theorems 4-5 | Proved for the algorithms as intended (E3-E5) |
| Running times (Theorems 1-3, Lemma 3) | Proved, as counts of the operations that the proofs count |
| The divide-and-conquer framework (Supplement, Section 1) | Proved, in lean4-phylogenetics |
| Figs. S13 and S14 | Proved, with `p_Z[v.right] = 18` where 19 is printed (E2) |
| The evaluation criteria (RF error, quartet score) | Proved |
| Simulations and empirical analyses | Not mathematical claims |

## Main results

The theorems marked ✓ are compared with their statements in the Challenge
([`palomar/TreeQmc/Challenge.lean`](palomar/TreeQmc/Challenge.lean)).

| Paper | Lean | Statement |
| --- | --- | --- |
| Lemma 1 ✓ | [`TreeQmc.lemma1`](TreeQmc/Labels.lean#L208) | The total weight `I(z) I(w)` of the pairs of species with distinct labels is the modified binomial coefficient `g₀ = C(c₀, 2) + c₀ G₁ + (G₁² − G₂)/2`. |
| The graph from gene trees ✓ | [`TreeQmc.badEdge_quartetWeight`](TreeQmc/QuartetGraph.lean#L504), [`TreeQmc.goodEdge_quartetWeight`](TreeQmc/QuartetGraph.lean#L523) | Summed over the gene trees, TREE-QMC's `B[X, Y]` and `G[X, Y]` are the bad and good edges of wQMC's quartet graph for the weights of Eq. 3. |
| Normalization ✓ | [`TreeQmc.quartetWeight_treesOn`](TreeQmc/QuartetGraph.lean#L696), [`TreeQmc.main_one_vote`](TreeQmc/QuartetGraph.lean#L685) | With the importance values of each label summing to 1, each gene tree casts one vote on each set of four labels, split over the three quartet trees. |
| Eq. 5 ✓ | [`TreeQmc.RTree.sum_importance`](TreeQmc/Importance.lean#L79), [`TreeQmc.main_n2_normalizes`](TreeQmc/QuartetGraph.lean#L750) | The nonuniform importance values sum to 1 over each artificial taxon, and so normalize the weights. |
| Eqs. 6-10 ✓ | [`TreeQmc.equation6`](TreeQmc/SinglyLabeled.lean#L665), [`TreeQmc.main_bad_sum`](TreeQmc/SinglyLabeled.lean#L532) | For a singly labeled gene tree, `B[X, Y] = ∑ C(\|t_i\|, 2)` over the subtrees off the path between `x` and `y`, and, rooted anywhere, `C(n − c[lca], 2) + (p[x] − p[lca.left]) + (p[y] − p[lca.right])`. |
| Eq. 12, Lemma 2 | [`TreeQmc.equation12`](TreeQmc/Case1.lean#L43), [`TreeQmc.lemma2`](TreeQmc/Case1.lean#L65) | The same with the modified binomial coefficients for two singletons of a multilabeled gene tree, and `G + B` from the values at the root. |
| Lemmas 4-6 | [`TreeQmc.lemma4_R`](TreeQmc/Correctness.lean#L644), [`TreeQmc.lemma4_L`](TreeQmc/Correctness.lean#L692), [`TreeQmc.lemma4_A`](TreeQmc/Correctness.lean#L742), [`TreeQmc.lemma5`](TreeQmc/Correctness.lean#L774), [`TreeQmc.lemma6`](TreeQmc/Correctness.lean#L897) | The quartets with `X, Y` siblings counted at the lowest common ancestor, in the four cases of singletons and artificial taxa. |
| Theorems 4, 5 ✓ | [`TreeQmc.theorem4`](TreeQmc/Algorithms.lean#L269), [`TreeQmc.theorem5`](TreeQmc/Algorithms.lean#L316) | Algorithm 2 computes `B[X, Y]` and Algorithm 3 computes `G[X, Y]`. |
| Theorem 1 ✓ | [`TreeQmc.theorem1`](TreeQmc/Complexity/GraphCost.lean#L225) | Algorithms 1-3 take `O(s² n)` operations per gene tree. |
| Lemma 3, Theorem 2 ✓ | [`TreeQmc.lemma3`](TreeQmc/Complexity/MaxCut.lean#L206), [`TreeQmc.theorem2`](TreeQmc/Complexity/MaxCut.lean#L262) | Seeking the cut takes `O(s²)` operations. |
| Theorem 3 ✓ | [`TreeQmc.theorem3`](TreeQmc/Complexity/Overall.lean#L99) | On `n = 2^p + 2` species with a perfectly balanced division, TREE-QMC takes `O(n³ k)` operations. |
| Fig. 6 ✓ | [`TreeQmc.fig6_bad`](TreeQmc/Examples/Figure6.lean#L52) | `B[0, 17] = 16` on the tree of the figure. |

## What the audit found

| | Finding |
| --- | --- |
| E1 | The normalization by the importance values of Eq. 5 needs every species to be a leaf of each gene tree: on Fig. 1's gene tree without the species `0`, a set of four labels gets `5/6` of a vote. Han and Molloy's weighted TREE-QMC (2025) recomputes the values per gene tree for this reason. |
| E3-E5 | Algorithm 1 never sets the prefixes at leaves, which Algorithm 2 reads; Algorithm 2 puts the formulas of its two mixed cases under the wrong conditions, and its line 23 repeats line 22. As printed, Algorithm 2 does not compute `B`; as intended (Section 5.2, Eq. 14, Lemma 4's proof), it does. |
| E6 | Lemma 4's Eqs. 15-16 attach two cases to the wrong conditions and children; as printed they are false, as intended they hold. |
| E2 | The tables of Figs. S13-S14 print `p_Z[v.right] = 19`; the drawn tree gives 18. |
| E7 | Lemma 5's proof leaves out why the mixed placements of the other two leaves count nothing. |

The full list, with the typos, is in [REPORT.md](docs/TreeQmc/REPORT.md), with the use of cited results
and the paper's place in the literature. Every formal proof follows the paper's argument
([REPORT.md](docs/TreeQmc/REPORT.md), Section 7).

## Trust

- `lake build` succeeds with no `sorry` outside the Challenge's statements, no `axiom` and no
  `native_decide`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, with what
  it uses in the libraries it requires, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and
  [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and lists the results from prior work that each result uses.
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the
  paper's proof cites ([`docs/TreeQmc/paper_routes.tsv`](docs/TreeQmc/paper_routes.tsv), written from
  the text, since the paper has no TeX source), with the differences recorded in
  [`docs/TreeQmc/route_differences.tsv`](docs/TreeQmc/route_differences.tsv).
- Comparator accepts the Solution, with the Lean and the NanoDa kernels.
- AI agents reviewed the statements against the paper before the proofs, compared the proofs with
  the paper's, and checked the findings of the audit against the paper. No person has reviewed the
  formalization yet.

## Dependencies

| Library | Provides |
| --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | Finite sums, the real numbers, derivatives |
| [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics) | Rooted binary gene trees and the quartets they display, trees as split families and hierarchies, quartet trees, quartet support, the quartet graph of Quartet MaxCut and its divide-and-conquer framework |
| [lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree) | The hub's library of species tree estimation |
| [CSLib](https://github.com/leanprover/cslib) | Merge sort with its count of comparisons, for the sorting step of Lemma 3 |

## Palomar

[`palomar/TreeQmc/`](palomar/TreeQmc) holds the submission:
[`Challenge.lean`](palomar/TreeQmc/Challenge.lean) (the statements, in Mathlib's vocabulary, with
the definitions copied from [`TreeQmc/Defs.lean`](TreeQmc/Defs.lean)),
[`Solution.lean`](palomar/TreeQmc/Solution.lean) (their proofs, from the library, through
[`TreeQmc/Bridge.lean`](TreeQmc/Bridge.lean)) and [`comparator.json`](palomar/TreeQmc/comparator.json).
To compare them:

```sh
lake env lake comparator --config=palomar/TreeQmc/comparator.json
```

## Building

```sh
lake exe cache get
lake build
lake build Phylogenetics PhyloSpeciesTree Cslib.Algorithms.Lean.MergeSort.MergeSort
lake env lean scripts/Audit.lean
python3 scripts/route_check.py check docs/TreeQmc/paper_routes.tsv --accept docs/TreeQmc/route_differences.tsv
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)). The audit reads every module of the required libraries
that it imports, which the third command builds.

## Layout

| Path | Holds |
| --- | --- |
| [`TreeQmc/Foundations/`](TreeQmc/Foundations) | Rooted binary gene trees: vertices as paths from the root, lowest common ancestors, sums along paths, the quartets with a given lowest common ancestor, unrooted trees |
| [`TreeQmc/Labels.lean`](TreeQmc/Labels.lean), [`TreeQmc/QuartetGraph.lean`](TreeQmc/QuartetGraph.lean), [`TreeQmc/Importance.lean`](TreeQmc/Importance.lean) | Labels of a subproblem and the modified binomial coefficients (Lemma 1); the quartet graph from the gene trees and the normalization (Eqs. 1-5) |
| [`TreeQmc/Framework.lean`](TreeQmc/Framework.lean) | The divide-and-conquer framework (Supplement, Section 1), proved in lean4-phylogenetics ([`Phylogenetics.Tree.Amalgamation.Cases`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/10b63503e039bd264af3d7a6f9b680b67d77fb00/Phylogenetics/Tree/Amalgamation/Cases.lean), [`Phylogenetics.Tree.Amalgamation.Conquer`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/10b63503e039bd264af3d7a6f9b680b67d77fb00/Phylogenetics/Tree/Amalgamation/Conquer.lean)): the paper's claims matched to the root's theorems, and deprecated aliases in the namespace [`TreeQmc`](TreeQmc) |
| [`TreeQmc/SinglyLabeled.lean`](TreeQmc/SinglyLabeled.lean), [`TreeQmc/Case1.lean`](TreeQmc/Case1.lean) | Eqs. 6-12, Lemma 2 |
| [`TreeQmc/Correctness.lean`](TreeQmc/Correctness.lean), [`TreeQmc/Algorithms.lean`](TreeQmc/Algorithms.lean) | Lemmas 4-6, Algorithms 1-3, Theorems 4-5 |
| [`TreeQmc/Complexity/`](TreeQmc/Complexity) | Theorems 1-3, Lemma 3, Algorithm 4 |
| [`TreeQmc/Examples/`](TreeQmc/Examples) | Figs. 1, 6, S13 and S14 |
| [`TreeQmc/Evaluation.lean`](TreeQmc/Evaluation.lean) | The evaluation criteria |
| [`TreeQmc/External/`](TreeQmc/External) | The result the paper cites, proved ([README](TreeQmc/External/README.md)) |
| [`TreeQmc/Defs.lean`](TreeQmc/Defs.lean), [`TreeQmc/Bridge.lean`](TreeQmc/Bridge.lean) | The Challenge's definitions in Mathlib's vocabulary, and their agreement with the library's |
| [`palomar/TreeQmc/`](palomar/TreeQmc) | The Palomar submission |
| [`docs/TreeQmc/`](docs/TreeQmc) | The audit report, the credits, the routes of the paper's proofs |
| [`scripts/`](scripts) | The audit, the route check, the documentation checks |

## Related work and credits

- TREE-QMC builds on QMC (Snir, Rao 2010) and weighted QMC (Avni, Cohen, Snir 2015); weighted
  TREE-QMC (Han, Molloy 2025) and wQFM-TREE (Rafi et al. 2025) build on it, and TOB-QMC (Dai, Han,
  Molloy 2026) uses it. No erratum of the paper was found. The formalization of TOB-QMC restates
  Theorem 3 as a count. The paper's place in the literature, and what could come next:
  [REPORT.md](docs/TreeQmc/REPORT.md), Sections 10 and 11.
- The author of the formalization is The-Anh Vu-Le. It was written with Claude Code, with Claude
  Opus 5.5, following the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper)
  procedure; no person has reviewed the proofs yet. How it was made:
  [CREDITS.md](docs/TreeQmc/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
