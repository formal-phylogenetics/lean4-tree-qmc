# Audit of the paper and the formalization

Paper: Yunheng Han, Erin K. Molloy, *Improving quartet graph construction for scalable and accurate
species tree estimation from gene trees*, Genome Research 33 (2023) 1042-1052,
[doi:10.1101/gr.277629.122](https://doi.org/10.1101/gr.277629.122), with its Supplemental
Materials. No TeX source exists: the audit was made against the published PDF, its JATS XML
(PubMed Central PMC10538498) and the Supplemental Materials (36 pages, from the article's
supplementary files). Section, result, equation and figure numbers are the paper's. The
Supplemental Materials ("Supplement") number their lemmas, theorems and equations separately from
the main text: the main text's Lemmas 1 and 2 are the supplement's, and the main text's Eqs. 14 and
15 (in those lemmas) are not the supplement's Eqs. 14-16 (in Lemma 4). An equation number without
"Supplement" is the main text's.

Status of the formalization:

- Every mathematical claim of the paper and of its supplement is stated and proved: the
  normalization of the quartet weights (Eqs. 1-5), the quartet graph that TREE-QMC builds from the
  gene trees and its agreement with wQMC's graph, the singly labeled computation (Eqs. 6-10,
  Fig. 6), the multilabeled one (Eqs. 11-13, Lemmas 1-2), the supplement's Lemmas 4-6, Algorithms
  1-3 and Theorems 4-5, the cost of the algorithms (Theorems 1-3, Lemma 3), the divide-and-conquer
  framework of its Section 1 (in the library of lean4-phylo-qmc), the evaluation criteria,
  and the worked examples of Figs. 1, 6, S13 and S14.
- The result from prior work that a proof uses is merge sort's bound on comparisons, which Lemma
  3's proof takes for granted ("with a reasonable method"); it is proved from CSLib (Section 2).
- The formalization is unconditional.
- `lake build` succeeds; no `sorry` outside the Challenge, no `axiom`; [`scripts/Audit.lean`](../../scripts/Audit.lean) checks
  that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and
  [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and writes the routes that [`scripts/route_check.py`](../../scripts/route_check.py) compares with the paper's.
- The Challenge ([`palomar/TreeQmc/Challenge.lean`](../../palomar/TreeQmc/Challenge.lean)) restates the main results in Mathlib's
  vocabulary; Comparator accepts the Solution with the Lean and NanoDa kernels.
- Statements: printed misprints in Algorithms 1-3, Lemma 4 and a table of Figs. S13-S14 are read
  as intended (E2-E6); the normalization of Eq. 5 is stated with every species in each gene tree,
  the paper's standing assumption, and a counterexample shows it is needed (E1).
- Every proof follows the paper's argument (Section 7); the differences between the results that
  the formal proofs use and those that the paper's proofs cite are recorded in
  [`route_differences.tsv`](route_differences.tsv).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors (as printed; the intended reading holds) | E2: `p_Z[v.right]` printed 19 in the tables of Figs. S13-S14, 18 on the drawn tree. E3: Algorithm 1 never sets the prefixes at leaves, which Algorithm 2 reads. E4: Algorithm 2 puts the formulas of its two mixed cases under the wrong conditions. E5: Algorithm 2's line 23 repeats line 22. E6: Lemma 4, Supplement Eqs. 15-16, attach cases to the wrong conditions and children. E9: Lemma 4's proof subtracts a singleton above `v` that lies below `v`. |
| Gaps | E7: Lemma 5's proof splits the pairs `z, w` into three regions without saying why the mixed placements count nothing. E8: the main text counts the leaves above `v` as `\|D\| − c_D[v]` and does not restate the count for the normalized weights. |
| Missing hypotheses | E1: the normalization of Eq. 5 needs every species to be a leaf of each gene tree, as later work showed. Section 4 also lists the standing assumptions that the statements make explicit. |
| Redundant hypotheses | Lemma 4: `v` internal, which its other hypotheses imply, and, for `R_v` and `L_v` with the other taxon artificial, that this taxon lies below its child; Lemma 1: `u` internal (Section 5). |
| Use of cited results | The framework of QMC is described correctly, though the supplement attributes its rule for the quartets after a split to wQMC; Snir and Rao's bounds on `α` are quoted loosely, as motivation only (Section 2). |
| Typos | E10. |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| Merge sort sorts `s` numbers with at most `s ⌈log₂ s⌉` comparisons | Supplement, proof of Lemma 3: "sorting the elements of `θ`, which if can done with a reasonable method takes `O(s log s)` time" | textbook (merge sort) | [`External.MergeSort.sort_spec`](../../TreeQmc/External/MergeSort/Comparisons.lean#L25) | CSLib's `mergeSort_correct` and `mergeSort_time` |

The cost of Algorithm 4 ([`TreeQmc.alg4Cost`](../../palomar/TreeQmc/Challenge.lean#L223)) charges `s ⌈log₂ s⌉` for the sorting of line 6;
[`TreeQmc.sort_cost_le_mergeSortBound`](../../TreeQmc/Complexity/MaxCut.lean#L195) ties that charge to merge sort.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| A rooted binary tree displays exactly one of the three quartet trees on four of its leaves | main text, "each gene tree casts exactly one vote"; Lemmas 2 and 6; `G = C(n−2,2) − B` | [`Phylogenetics.GeneTree.displays_trichotomy`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Quartets.lean#L243) |
| Rooting a tree does not change its quartets; every unrooted binary tree has a rooting | Methods, "after rooting `T` arbitrarily" | [`GeneTree.displays_iff_displays_unroot`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Quartets.lean#L456), [`GeneTree.exists_geneTree_of_isBinaryTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Quartets.lean#L534) |
| Two leaves have one lowest common ancestor, with one leaf below each child | Supplement, Eq. 3 and Lemma 5 | [`GeneTree.lca_spec`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Vertices.lean#L369), [`GeneTree.lca_eq_of_mem`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Vertices.lean#L407) |
| `∑_{i<j} a_i a_j = ((∑ a_i)² − ∑ a_i²) / 2` | Eq. 11, Lemma 1 | inside [`TreeQmc.lemma1`](../../TreeQmc/Labels.lean#L208) |
| Prefix sums along a path telescope | Eqs. 9-10, 12; Lemma 4 | [`GeneTree.pathSum_sub_pathSum`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Vertices.lean#L441) |
| The quartet tree on `m, n, z, w` with `lca(m, n) = v` is `m, n \| z, w` exactly when `z, w` are above `v` or in one subtree off the paths from `v` to `m` and to `n` | Methods, "x, y are siblings if and only if leaves w, z are in the same subtree off the path"; Lemmas 4-5 | [`GeneTree.displays_iff_of_lca`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Quartets.lean#L356) |
| An unrooted tree on at most three taxa is unique; a binary tree on `n ≥ 3` taxa has `n − 3` internal edges | Results, "Overview"; "Evaluation criteria" | [`Phylogenetics.Amalgamation.eq_of_card_le_three`](https://github.com/formal-phylogenetics/lean4-phylo-qmc/blob/de2a72bad068d71319c4cbfd7549bd85ca759be0/PhyloQmc/Amalgamation/Cases.lean#L152), [`TreeQmc.main_rf_fn`](../../TreeQmc/Evaluation.lean#L58) (from [`Phylogenetics.fnRate_eq_nrfDistance`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/RobinsonFoulds.lean#L173) and [`Phylogenetics.IsBinaryTree.card_internalSides_eq`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/RobinsonFoulds.lean#L109)) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Snir, Rao (2010, 2012), QMC: the quartet graph, the objective `∑ (G − α B)` over a cut, the binary search for `α`, artificial taxa | Methods, "Review of wQMC"; Supplement, Section 1 and Theorem 2 | Correct. Supplement Section 1's four cases are QMC's; [`Phylogenetics.Amalgamation.quartet_cases`](https://github.com/formal-phylogenetics/lean4-phylo-qmc/blob/de2a72bad068d71319c4cbfd7549bd85ca759be0/PhyloQmc/Amalgamation/Cases.lean#L63), [`Phylogenetics.Amalgamation.discard`](https://github.com/formal-phylogenetics/lean4-phylo-qmc/blob/de2a72bad068d71319c4cbfd7549bd85ca759be0/PhyloQmc/Amalgamation/Cases.lean#L126). |
| Avni, Cohen, Snir (2015), wQMC: weighted quartets in the graph | Methods, "Review of wQMC"; Supplement, Section 1 | Correct for the weighted graph ([`Phylogenetics.Amalgamation.badEdge`](https://github.com/formal-phylogenetics/lean4-phylo-qmc/blob/de2a72bad068d71319c4cbfd7549bd85ca759be0/PhyloQmc/Amalgamation/Graph.lean#L40), [`Phylogenetics.Amalgamation.goodEdge`](https://github.com/formal-phylogenetics/lean4-phylo-qmc/blob/de2a72bad068d71319c4cbfd7549bd85ca759be0/PhyloQmc/Amalgamation/Graph.lean#L46)). The supplement also cites Avni et al. for the four cases of a quartet after a split and for adding up the weights of the copies of a relabelled quartet; the wQMC paper describes neither (it applies the method "recursively on the resulting subsets"), and both are QMC's (Snir, Rao 2010, Sections 2.2 and 2.5; 2012, Section 2.1.1 and Fig. 5). |
| Snir, Rao: "`α` is at most `4\|Q\|` ... if the max-cut heuristic always returns the exact maximum cut" | Supplement, after Theorem 2 | Applied loosely but correctly: Snir and Rao show that the best ratio is at most `4\|Q\|` when the graph has no perfect cut (Observation 5), that a nonempty cut returned for `α > 4\|Q\|` is a perfect cut (Observation 6), and that with an exact max cut the search makes `O(log \|Q\|)` calls (Corollary 3). The paper uses them only to motivate a longer search interval; the step count on that interval ([`TreeQmc.supp_thm2_remark`](../../TreeQmc/Complexity/MaxCut.lean#L277)) does not depend on it. |
| Burer, Monteiro, Zhang (2002); Dunning et al. (2018): the rank-two relaxation heuristic and its parameters `N = 10`, `M = 200` | Supplement, Algorithm 4 and Lemma 3 | Correct; Lemma 3's count is the paper's own ([`TreeQmc.lemma3`](../../TreeQmc/Complexity/MaxCut.lean#L206)). |

Citations that only give context, and are not used in a proof: MQSST is NP-hard (Lafond,
Scornavacca 2019); the optimal solution of MQSST is statistically consistent (Mirarab et al. 2014),
and ASTRAL is exact only within its constrained solution space; proofs of consistency assume
error-free gene trees (Roch et al. 2018); likelihood on a concatenation of alignments can be
inconsistent under the multispecies coalescent (Roch, Steel 2015); ASTRAL-III's running time (Zhang
et al. 2018); wQFM works on `Θ(n⁴)` weighted quartets (Mahbub et al. 2021); MaxCut is NP-complete
(Karp 1972); lowest common ancestors in constant time after linear preprocessing (Gusfield 1997),
which the implementation does not use; and Brodal et al. (2013), for the program that extracts the
quartets of the gene trees in the experiments. The paper's gloss of ASTRAL-III's running time,
`O((nk)^{1.726} x)` "where ... `x = O(nk)` is the size of the constrained solution space", is
loose: in ASTRAL-III's bound `O((nk)^{1.726} D)`, `D = O(nk)` is the sum of the degrees of the
unique nodes of the gene trees, and the size of the constrained space gives the power `1.726`. The
order is the same.

## 3. Errors and gaps in the paper

### E1. Main text, after Eq. 5: the normalization needs every species in each gene tree

"By construction, `∑_{z∈Z} I(z) = 1` so this approach normalizes the quartet weights." The importance
values of Eq. 5 are those of the species, the same for every gene tree. A gene tree that misses a
species then has importance values of a label summing to less than 1 over its leaves, and its votes
on a set of four labels sum to less than one. On the gene tree of Fig. 1 without the species `0`,
the leaves labelled `Z` have importance values summing to `5/6`, and the three quartet trees on
`{1, 2, Y, Z}` share `5/6` of a vote ([`TreeQmc.fig1_missing_not_normalized`](../../TreeQmc/Examples/Figure1.lean#L196)). The paper states its
vote counts "assuming no missing data" (Eqs. 1-2) and does not repeat the condition here. Han and
Molloy's weighted TREE-QMC (Syst. Biol. 2025, Appendix A) made this point and recompute the values
for each gene tree, as the code has done since July 2022 (version 1.1.1 in the article's
Supplemental Code); version 1.0.0, which the study ran (Supplement, Section 2.3.1), shares them
across the gene trees. With every species in each gene tree, the
claim holds: [`TreeQmc.main_n2_normalizes`](../../TreeQmc/QuartetGraph.lean#L739).

### E2. Figs. S13 and S14: `p_Z[v.right]` is 18, not 19

Both figures print the table of `v.right` with `p = 33, 13, 19, 19` for `p₀, p_X, p_Y, p_Z`. On the
drawn tree, the subtrees off the path from the root to `v.right` are `(11, X₆)`, `(X₅, Z)` and
`v.left`, and `p_Z[v.right] = g_Z(11, X₆) + g_Z(X₅, Z) + g_Z(v.left) = 1 + 0 + 17 = 18`. The value 19
would need the leaf drawn as `Z₃` above `v` to carry a label other than `X, Y, Z` (a singleton, say), which the entry `p_Z[v.left] = 6` of
Fig. S14 rules out. Every other entry of the three tables, and `B_v[7, Y] = 32`, `B_v[X, Y] = 18`,
`B_v[Y, X] = 3`, agree with the tree. The example's conclusions are unaffected.
Lean: [`TreeQmc.figS13_pZ`](../../TreeQmc/Examples/FigureS13.lean#L214), with the other entries in [`TreeQmc.figS13_right`](../../TreeQmc/Examples/FigureS13.lean#L187), [`TreeQmc.figS14_left`](../../TreeQmc/Examples/FigureS13.lean#L268).

### E3. Algorithm 1, line 7: the prefixes are not set at leaves

"if `v` is not a leaf then `p₀[v] ← p₀[v.parent] + g₀[v.sibling]`" (and `p_X[v]` likewise). Algorithm 2
reads the prefixes at leaves (`p_Y[x]`, `p_X[y]`, `p₀[x]`, `p₀[y]`, lines 11, 17, 20, 21), and the
proof of Lemma 4 uses `p₀[y]` for the leaf `y`. As printed, those reads find no value. The intended
algorithm sets the prefix at every vertex other than the root: [`TreeQmc.prefixTable`](../../TreeQmc/Algorithms.lean#L39), proved correct
by [`TreeQmc.algorithm1_prefix`](../../TreeQmc/Algorithms.lean#L193).

### E4. Algorithm 2, lines 4-17: the mixed cases under the wrong conditions

Lines 10-12 compute `c_Y[v.right] g_Y[v.above]`, `c_Y[v.right] (p_Y[x] − p_Y[v.left])` "where `y` is
the unique leaf labeled `Y`", and `f_{Y,0}[v.right]`: the formulas of Supplement Section 5.2 (Supplement Eqs. 5-7) for `X` a
singleton and `Y` artificial. They stand under "`X` is an artificial taxa", "else" (`Y` a singleton),
and lines 15-17 the reverse. The tables `c_Y`, `g_Y`, `p_Y`, `f_{Y,0}` exist only for artificial
`Y` ("We repeat this preprocessing to compute `f` for all `b` artificial taxa"), so the printed
branches read tables that do not exist; line 11's "`y` ... `Y`" is the `x ... X` of Supplement Eq. 6. The
intended algorithm exchanges the two branches: [`TreeQmc.alg2Step`](../../TreeQmc/Algorithms.lean#L66), with Theorem 4 proved for it
([`TreeQmc.theorem4`](../../TreeQmc/Algorithms.lean#L269)).

### E5. Algorithm 2, line 23 repeats line 22

Lines 22 and 23 both read `B[X, Y] ← B[X, Y] + A_v[X, Y] + L_v[X, Y] + R_v[X, Y]`. As printed, the
loop adds each `B_v[X, Y]` twice to `B[X, Y]` and never adds `B_v[Y, X]` to it, against Supplement
Eq. 3, Lemma 5 and Theorem 4. The intended line 23 updates the symmetric entry `B[Y, X]`: [`TreeQmc.algorithm2`](../../TreeQmc/Algorithms.lean#L95).

### E6. Lemma 4: Supplement Eqs. 15-16 attach cases to the wrong conditions

In this item the equations are the supplement's. Eq. 15 (`L_v[X, Y]`) gives `f_{X,0}[v.left]` "if only `Y` is artificial" and
`c_Y[v.right] (p_Y[x] − p_Y[v.left])` "if only `X` is artificial"; the conditions are exchanged
(`f_{X,0}` exists for an artificial `X`, `p_Y` for an artificial `Y`). Eq. 16 (`A_v[X, Y]`) gives
`c_Y[v.left] g_Y[v.above]` and `c_X[v.right] g_X[v.above]` for the two mixed cases, where `Y` lies
below `v.right` and `X` below `v.left`: `c_Y[v.right]` and `c_X[v.left]` are meant. As printed these
cases are false (for instance `c_X[v.right]` is 0 when `X` labels no leaf below `v.right`, while
`A_v[X, Y]` need not be). The printed Eq. 15 agrees with the printed Algorithm 2 (E4), so the two do
not confirm each other; Eq. 14, Section 5.2 and the proof of Lemma 4 decide the reading. The proof
of Eq. 14, in the case of two artificial taxa, ends with `c_X[v.left] · f_{Y,X}[v.left]` for the
`f_{Y,X}[v.right]` of the statement. Lean: [`TreeQmc.lemma4_L`](../../TreeQmc/Correctness.lean#L692), [`TreeQmc.lemma4_A`](../../TreeQmc/Correctness.lean#L742) (and
[`TreeQmc.lemma4_R`](../../TreeQmc/Correctness.lean#L644) for Eq. 14).

### E7. Lemma 5's proof: the mixed placements of `z, w`

The proof writes the sum over `z, w ∈ L(T)`, for `m` below `v.left` and `n` below `v.right`, as the
sum of the three sums over `z, w ∈ L(v.above)`, `z, w ∈ L(v.left)`, `z, w ∈ L(v.right)`, without
saying why a pair with `z` and `w` in different regions contributes nothing. It does not: the quartet
`m, n | z, w` needs an edge separating `m, n` from `z, w`, and with `z, w` in different regions no
edge does. The statement holds; Lean: [`TreeQmc.Bv_eq`](../../TreeQmc/Correctness.lean#L313), from [`GeneTree.displays_iff_of_lca`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Quartets.lean#L356).

### E8. Main text, the multilabeled case: the weight above `v` after normalization

"Note that we also need to compute modified binomial coefficient for the subtree "above" vertex
`v`, denoted `g₀[v.above]`. This can be computed in a similar fashion by noting that number of
singletons above `v` is `a − c₀[v]` and that the number of leaves above `v` labeled by each
artificial taxon `D` is `|D| − c_D[v]`." This holds for the unnormalized weights. The next section,
"Normalizing quartet weights while computing the bad edges", sets `c_D[v]` to the sum of the
importance values of the leaves below `v` labelled `D`, says that "all other quantities (`p`, `A`,
`L`, `R`) are computed from `g₀[u]`", and does not restate the weight above `v`: it is then
`c_D[r] − c_D[v]` at the root `r` (with every species in the gene tree and `n1` or `n2`,
`1 − c_D[v]`), not `|D| − c_D[v]`. Lean: [`TreeQmc.cnt_sdiff`](../../TreeQmc/Labels.lean#L267) and [`TreeQmc.c0_sdiff`](../../TreeQmc/Labels.lean#L257) give the weights
above a vertex as differences from the root, for any importance values.

### E9. Lemma 4's proof: the singleton remark in `A_v`

After the case of two artificial taxa of `A_v[X, Y]` (Supplement Eq. 16), the proof says: "These
equations are for artificial taxa `X, Y` but we can allow `X` to be a singleton by setting
`c_X[u] = I(x) = 1` and decreasing `c₀[u]` by `I(x) = 1` when computing `g_{X,Y}[u]`". In `A_v[X, Y]`
the `u` of `g_{X,Y}[u]` is `v.above`, and the singleton's leaf `x` lies below `v.left`: `c₀[v.above]`
does not count it, and nothing is to be subtracted. Supplement Eq. 16 and Supplement Eq. 5 use
`g_Y[v.above]` and `g₀[v.above]` unchanged, and are right. The decrement is that of Lemma 6 and
Algorithm 3, at the root, below which `x` lies. Lean: [`TreeQmc.lemma4_A`](../../TreeQmc/Correctness.lean#L742).

### E10. Typos

- Supplement, Lemma 2's proof: the sums run over `z, w ∈ L(u)`, `S(u)`, `A(u)` where the root `r` is
  meant.
- Supplement, Section 5.2: `f_{Y,0}` "can be computed in `O(n)` time a preorder traversal": its
  recurrence (Supplement Eq. 8) needs the children first, a postorder traversal, as Algorithm 1
  (line 11) has it. The same section has `f_{y,0}[leaf]` for `f_{Y,0}[leaf]`, and "multiple
  multiple".
- Figs. S13 and S14: two leaves are labelled `Z₃`; the one above `v` is a fourth leaf of `Z`.
- Supplement, Section 5.3: "for all ways of selecting one two artificial taxa".
- Fig. S14 caption: "In subfigure b)", with no subfigures; "`A_v[X, Y]` is therefore
  `c_X[v.right] · c_Y[v.right] · g_{X,Y}[v.above] = 6`", for `c_X[v.left]` (`= 3`; `c_X[v.right] = 1`
  gives 2).
- Algorithm 3, line 7: `G₁[v] − c_X[v]`, with `v` unbound, for `G₁[r] − c_X[r]` (as line 10 has).
- Lemma 4, Supplement Eq. 14: `cx[v.left] · (pX[y] − p x[v.right])`, lower-case `x` for `X`; Supplement
  Eq. 15, first case: `c_y[v.right]`, lower-case `y` for `Y`.
- Lemma 4's proof: "both `X` and `X` are artificial", for `X` and `Y`; "`N ∈ L(v.right): n = Y`", for
  "`n ∈ L(v.right): N = Y`".
- Lemma 5's proof: `q(n, m, z, w) = m, n | z, w` in its first and third lines, for `q(m, n, z, w)`.
- Lemma 6's proof: `c_X[T] · c_Y[T] · g_{X,Y}[T]`, with `T` for the root `r`.
- Lemma 3's proof: "Algorithm 4 (line 6) identifies the cut", for line 7 (line 6 sorts), and "lines
  8-18", for lines 9-19. Algorithm 4, line 9: `j ← n + 1` and `θ_{n+1}`, with `n` for `s`.
- Supplement, the remark after Theorem 2: the search on `[0, 4|Q|]` at fixed precision "would terminate
  after `log n + log k` steps"; it takes `log₂(40|Q|) ≤ 4 log₂ n + log₂ k + c` steps, which is
  `O(log n + log k)` ([`TreeQmc.supp_thm2_remark`](../../TreeQmc/Complexity/MaxCut.lean#L277) has the factor 4).
- Main text, Methods ("Idea"): "for all subtrees on the path from `x` to `y`", for "off the path".
- Main text, the multilabeled case: the number of ways to select two artificial taxa,
  `∑_{D≠E∈A(v)} c_D[v] · c_E[v]`, is over unordered pairs, as Eq. 11's `(G₁² − G₂)/2` shows.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Main text, after Eq. 5 (E1) | every species is a leaf of each gene tree | Fig. 1's gene tree without `0`: `5/6` of a vote ([`TreeQmc.fig1_missing_not_normalized`](../../TreeQmc/Examples/Figure1.lean#L196)) | [`TreeQmc.main_n2_normalizes`](../../TreeQmc/QuartetGraph.lean#L739): `t.leafSet = univ` |
| Supplement, Lemma 6 and Theorem 5, for a singleton `X` or `Y`; Lemma 2 | the singleton labels a leaf of the gene tree (the paper's gene trees are "each on `n` species") | a singleton missing from the gene tree: Algorithm 3 returns a positive value where `G[X, Y] = 0` | [`TreeQmc.lemma6`](../../TreeQmc/Correctness.lean#L897), [`TreeQmc.theorem5`](../../TreeQmc/Algorithms.lean#L316): `hXs`, `hYs`; [`TreeQmc.lemma2`](../../TreeQmc/Case1.lean#L65): `x, y` leaves |

The other standing assumptions of the paper are hypotheses of the statements: the gene trees have
each species at most once (`t.leaves.Nodup`), and a singleton labels one species, of importance 1
([`Labelling.IsValid`](../../palomar/TreeQmc/Challenge.lean#L104)).

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Supplement, Lemma 4 | "`v` an internal node": a leaf below `v.left` or `v.right`, which the lemma assumes, makes `v` internal | [`TreeQmc.lemma4_R`](../../TreeQmc/Correctness.lean#L644), [`TreeQmc.lemma4_L`](../../TreeQmc/Correctness.lean#L692), [`TreeQmc.lemma4_A`](../../TreeQmc/Correctness.lean#L742) are stated for every vertex |
| Supplement, Lemma 4, Eq. 14 (`R_v`), for an artificial `Y` | "`Y` ... below `v.right`": when no leaf below `v.right` is labelled `Y`, `R_v[X, Y]` and the two formulas for an artificial `Y` are `0`. For a singleton `Y` the formulas name the leaf `y` below `v.right`, and the statement keeps it | [`TreeQmc.lemma4_R`](../../TreeQmc/Correctness.lean#L644) |
| Supplement, Lemma 4, Eq. 15 (`L_v`), for an artificial `X` | "`X` a taxon below `v.left`", in the same way | [`TreeQmc.lemma4_L`](../../TreeQmc/Correctness.lean#L692) |
| Main text and Supplement, Lemma 1 (main text Eq. 14) | "the subtree rooted at internal vertex `u`": the identity holds for any set of species | [`TreeQmc.lemma1`](../../TreeQmc/Labels.lean#L208), stated for any finite set |

## 6. How the formalization reads the paper

- **Gene trees.** A gene tree is a rooted binary tree whose leaves are species, each at most once
  ([`Phylogenetics.GeneTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Basic.lean#L29) with `t.leaves.Nodup`). The paper's gene trees are unrooted, and the
  paper roots them "arbitrarily" for its computations; a rooting displays the quartets of the
  unrooted tree ([`GeneTree.displays_iff_displays_unroot`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Quartets.lean#L456)), and every unrooted binary tree has one
  ([`GeneTree.exists_geneTree_of_isBinaryTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Quartets.lean#L534)). In the "Idea" section the subtrees left by deleting
  the path between `x` and `y` are [`GeneTree.pathForest`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Vertices.lean#L128).
- **Vertices.** A vertex is the list of turns from the root (`false` to the left child). `L(v)`,
  `v.above`, `v.left`, `v.right`, `lca(x, y)`, the prefixes `p[v]` and the sets `P(i, j)` of the
  supplement are [`GeneTree.leafSetAt`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Vertices.lean#L97), [`GeneTree.leafSetAbove`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Vertices.lean#L102), `v ++ [false]`, `v ++ [true]`,
  [`GeneTree.lca`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Vertices.lean#L112), [`GeneTree.pathSum`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Vertices.lean#L118), [`GeneTree.offPath`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Vertices.lean#L86).
- **Labels.** A subproblem's labels ([`TreeQmc.Labelling`](../../palomar/TreeQmc/Challenge.lean#L89)) give each species its label, say which
  labels are artificial taxa, and give each species its importance value. The labels of a divide step
  (the species of one side and an artificial taxon for the other) are [`TreeQmc.sideLabelling`](../../TreeQmc/QuartetGraph.lean#L778).
- **Unordered pairs.** The sums over pairs `{z, w}` (Lemma 1, Eq. 13, `B[X, Y]`) are halves of the
  ordered double sums.
- **The quartet graph.** wQMC's graph is that of the library of lean4-phylo-qmc, for weights on the
  quartet trees on the labels ([`Phylogenetics.Amalgamation.badEdge`](https://github.com/formal-phylogenetics/lean4-phylo-qmc/blob/de2a72bad068d71319c4cbfd7549bd85ca759be0/PhyloQmc/Amalgamation/Graph.lean#L40), [`Phylogenetics.Amalgamation.goodEdge`](https://github.com/formal-phylogenetics/lean4-phylo-qmc/blob/de2a72bad068d71319c4cbfd7549bd85ca759be0/PhyloQmc/Amalgamation/Graph.lean#L46), with [`Phylogenetics.QuartetTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Defs.lean#L79)). TREE-QMC's `B[X, Y]` and
  `G[X, Y]` are defined from a gene tree ([`TreeQmc.bad`](../../TreeQmc/QuartetGraph.lean#L311), [`TreeQmc.good`](../../TreeQmc/QuartetGraph.lean#L319), Eq. 13), and summed over the
  gene trees they are the edges of wQMC's graph for the weights of Eq. 3
  ([`TreeQmc.badEdge_quartetWeight`](../../TreeQmc/QuartetGraph.lean#L493), [`TreeQmc.goodEdge_quartetWeight`](../../TreeQmc/QuartetGraph.lean#L512)): the paper's "construct the
  graph directly from the gene trees".
- **The framework.** The four cases of a quartet after a split, the base of the recursion and the
  conquer step (Supplement, Section 1) are the divide-and-conquer framework of Quartet MaxCut of
  lean4-phylo-qmc ([`PhyloQmc.Amalgamation.Cases`](https://github.com/formal-phylogenetics/lean4-phylo-qmc/blob/de2a72bad068d71319c4cbfd7549bd85ca759be0/PhyloQmc/Amalgamation/Cases.lean), [`PhyloQmc.Amalgamation.Conquer`](https://github.com/formal-phylogenetics/lean4-phylo-qmc/blob/de2a72bad068d71319c4cbfd7549bd85ca759be0/PhyloQmc/Amalgamation/Conquer.lean)),
  where the paper's *untouched* quartets are [`Phylogenetics.Amalgamation.Unaffected`](https://github.com/formal-phylogenetics/lean4-phylo-qmc/blob/de2a72bad068d71319c4cbfd7549bd85ca759be0/PhyloQmc/Amalgamation/Cases.lean#L54).
- **Eq. 5.** The tree `T_Z` is a rooted tree with any number of children ([`TreeQmc.RTree`](../../palomar/TreeQmc/Challenge.lean#L176)), and
  `I(z)` the product of `1/outdegree` over the path ([`RTree.importance`](../../palomar/TreeQmc/Challenge.lean#L202)).
- **The triplet counts.** `f_{Y,0}[u]` and `f_{Y,X}[u]` are defined as the proof of Lemma 4 writes
  them, `∑_{n ∈ L(u) : N = Y} I(n) ∑_{u' ∈ P(u, n)} g_Y[u']` (with `g_{X,Y}`); their recurrences
  (Supplement Eqs. 8-9) are theorems.
- **Algorithms.** Algorithms 1-3 are functional programs on the tree ([`TreeQmc.prefixTable`](../../TreeQmc/Algorithms.lean#L39),
  [`TreeQmc.tripletTable`](../../TreeQmc/Algorithms.lean#L54), [`TreeQmc.algorithm2`](../../TreeQmc/Algorithms.lean#L95), [`TreeQmc.algorithm3`](../../TreeQmc/Algorithms.lean#L104)), with the readings of E3-E5
  and of Algorithm 3's line 7 (E10).
- **Running times.** There is no machine model. The costs are the operations that the paper's
  proofs count: table entries of the preprocessing, the triples `(v, X, Y)` that Algorithm 2's loops
  enumerate ([`TreeQmc.alg2Iterations`](../../TreeQmc/Complexity/GraphCost.lean#L48)), the entries of Algorithm 3, and Lemma 3's line-by-line count
  of Algorithm 4 ([`TreeQmc.alg4Cost`](../../palomar/TreeQmc/Challenge.lean#L223)), whose mathematical steps are proved
  ([`TreeQmc.hasDerivAt_relaxation`](../../TreeQmc/Complexity/MaxCut.lean#L64), [`TreeQmc.ncard_angleCut_image_le`](../../TreeQmc/Complexity/MaxCut.lean#L107), [`TreeQmc.cutWeight_erase`](../../TreeQmc/Complexity/MaxCut.lean#L166)).
  "`O(·)`" is an existential constant, uniform over all inputs. The binary search for `α` takes
  `⌈log₂ 60⌉ = 6` halvings, the paper's "`log₂((6 − 0)/0.1)` steps". Theorem 3 is stated, as its
  proof is, for `n = 2^p + 2` species; its sum charges the `2^p` subproblems of three taxa, where the
  recursion stops, an overcount that the upper bound allows. The main text's list of case costs,
  `O(a²)`, `O(abn)`, `O(b² n)`, leaves out the `O(bn)` preprocessing that the supplement adds (its
  case 1 counts it, "`O(a² + bn)`"); both are proved ([`TreeQmc.main_case_costs`](../../TreeQmc/Complexity/GraphCost.lean#L279), [`TreeQmc.theorem1`](../../TreeQmc/Complexity/GraphCost.lean#L225)).
- **[`Displays`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Defs.lean#L96).** `Phylogenetics.GeneTree.Displays a b c e` holds on repeated taxa (a gene tree
  displays `a, a | c, e` whenever `{a}` is a cluster); every use is on four distinct taxa.
- **The Challenge** restates the gene trees and the definitions on them in Mathlib's vocabulary
  (`TreeQmc.Model`), and [`TreeQmc/Bridge.lean`](../../TreeQmc/Bridge.lean) proves that they agree with the library's.

Corrections of printed statements: E2 (the value 18), E3, E4, E5 (the algorithms as intended), E6
(Lemma 4's cases), the weights above a vertex (E8), and the typos of E10 that bear on formulas
(Algorithm 3's line 7).

## 7. Departures from the paper's proofs

Every proof follows the paper's argument. Where the paper gives no argument (the claims of the
"Idea" section, Eq. 4's "it is easy to see", Eq. 5's "by construction", the recurrences of the
triplet counts beyond `f_{Y,0}`), the proofs supply one along the lines the paper indicates. The
results that the formal proofs use differ from those that the paper's proofs cite in a few places,
each recorded with its reason in [`route_differences.tsv`](route_differences.tsv). Most are uses
that the paper leaves implicit: Lemma 1 and the count `c₀[r] − 2` in Lemma 2, Supplement Eq. 3 in Lemma 5,
Algorithm 1's tables in Theorem 4, the identities of `g_Y` and `g_{X,Y}` in Lemma 6, and one vote per
gene tree as what the normalization of Eq. 5 means. The others: Lemma 5 needs `A_v`, `L_v`, `R_v`
only as the quartet weights that Lemma 4 names, not Lemma 4's formulas for them; the prefixes of
Fig. 6C are computed from their definition, the sum that Eq. 7 unrolls; and Eq. 12 repeats the
argument of Eq. 6 with weights, as the paper's "redefining prefix sum" says.

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| (none) | | | | |

## 8. What each result depends on

The audit ([`scripts/Audit.lean`](../../scripts/Audit.lean)) lists, for each claim, the results from prior work that its proof
uses and its axioms. The claims that use a result from prior work:

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| Lemma 3, the sorting step | [`TreeQmc.sort_cost_le_mergeSortBound`](../../TreeQmc/Complexity/MaxCut.lean#L195) | [`External.MergeSort.sort_spec`](../../TreeQmc/External/MergeSort/Comparisons.lean#L25) |

Every other claim rests on the paper's own arguments and Mathlib. The route check
([`scripts/route_check.py`](../../scripts/route_check.py)) finds that every proof uses the results that the paper's proof cites,
except the differences recorded in [`route_differences.tsv`](route_differences.tsv), each with its
reason.

## 9. Not formalized

- The experimental study: the simulations, the data sets, the commands, the empirical runtimes and
  accuracies (Results; Supplement, Sections 2-4).
- The run of Fig. S1, an illustration of the divide-and-conquer framework on eleven species whose
  bipartitions are chosen by the max-cut heuristic; its steps are those of [`Phylogenetics.Amalgamation.conquer_spec`](https://github.com/formal-phylogenetics/lean4-phylo-qmc/blob/de2a72bad068d71319c4cbfd7549bd85ca759be0/PhyloQmc/Amalgamation/Conquer.lean#L214)
  (the conquer step) and [`TreeQmc.sideLabelling`](../../TreeQmc/QuartetGraph.lean#L778) (the divide step).
- The citations that only give context (Section 2).

## 10. The paper in the literature

Searched on 2026-12-13: web search, the bioRxiv, Crossref, OpenAlex, Semantic Scholar and Europe PMC
interfaces, the GitHub repositories of the method, and the Palomar registry. The works below are
those that say something about TREE-QMC's method or its questions; their statements were read in
their abstracts, theorems or text.

### Before the paper

- **QMC.** S. Snir, S. Rao, *Quartets MaxCut: a divide and conquer quartets algorithm*, IEEE/ACM
  TCBB 7 (2010) 704-718, [doi](https://doi.org/10.1109/TCBB.2008.133). The quartet graph with good
  and bad edges, the cut maximizing good minus `α` bad edges with `α` found by binary search, and
  artificial taxa for the deferred quartets; their Observations bound the best ratio (at least 2,
  Corollary 2; at most `4|Q|` when the graph has no perfect cut, Observation 5). Snir and Yuster
  (SIAM J. Comput. 41 (2012) 1466-1480, [doi](https://doi.org/10.1137/11086964X)) study the graph
  at `α = 2`, where a cut weighs `4m_s − 2m_v` for the quartets it satisfies and violates. A faster implementation: *Quartet MaxCut: a fast
  algorithm for amalgamating quartet trees*, Mol. Phylogenet. Evol. 62 (2012) 1-8,
  [doi](https://doi.org/10.1016/j.ympev.2011.06.021).
- **wQMC.** E. Avni, R. Cohen, S. Snir, *Weighted quartets phylogenetics*, Syst. Biol. 64 (2015)
  233-242, [doi](https://doi.org/10.1093/sysbio/syu087): each edge takes the weight of its quartet.
  QMC keeps the relabelled quartets in lists, so that the weights of the quartets that relabelling
  maps to one quartet on an artificial taxon add up (2012, Section 2.1.1), and TREE-QMC's supplement
  describes wQMC the same way (TREE-QMC's `n0`); the wQMC and wQFM papers do not say how such
  quartets combine. None of these papers normalizes them.
- **QMC on small inputs, and its consistency.** QMC does not always return a fully resolved tree
  on small definitive quartet systems, such as the linked system `{12|35, 13|45, 14|56}` (Moan,
  Rusinko, Involve 9 (2016) 171-180, [doi](https://doi.org/10.2140/involve.2016.9.171)). Davidson
  et al. (BMC Genomics 16 (2015) S1, [doi](https://doi.org/10.1186/1471-2164-16-S10-S1)) note that
  wQMC "may not be statistically consistent" under the multispecies coalescent, "because it is not
  guaranteed to solve its optimization problem exactly".
- **MQSST.** M. Lafond, C. Scornavacca, *On the weighted quartet consensus problem*, Theor. Comput.
  Sci. 769 (2019) 1-17, [doi](https://doi.org/10.1016/j.tcs.2018.10.005): NP-hard, with a PTAS and
  an implementable 1/2-approximation.
- **Quartet-based summary methods.** ASTRAL (Mirarab et al., Bioinformatics 2014,
  [doi](https://doi.org/10.1093/bioinformatics/btu462)) solves MQSST exactly in a constrained space,
  is statistically consistent under the multispecies coalescent, and counts the quartets shared by a
  tripartition and a gene tree from the sizes of intersections of clusters, a count through subtree
  sizes like TREE-QMC's; ASTRAL-II (Mirarab, Warnow, 2015,
  [doi](https://doi.org/10.1093/bioinformatics/btv234)) computes those intersections in a postorder
  traversal; ASTRAL-III (Zhang et al., 2018, [doi](https://doi.org/10.1186/s12859-018-2129-y));
  FASTRAL (Dibaeinia et al., 2021, [doi](https://doi.org/10.1093/bioinformatics/btab093)); wQFM
  (Mahbub et al., 2021, [doi](https://doi.org/10.1093/bioinformatics/btab428)), divide and conquer
  on `Θ(n⁴)` weighted quartets.
- **Counting quartets without listing them.** Quartet distance algorithms count the quartets that
  two trees share without listing them, down to `O(dn log n)` for trees of maximal degree `d`, with
  colourings of the leaves over a hierarchical decomposition of a tree (Brodal et al., SODA 2013,
  [doi](https://doi.org/10.1137/1.9781611973105.130)). The main text cites none of them; the
  supplement cites Brodal et al. 2013 only for the program that extracts quartets in the
  experiments. TREE-QMC's counts of the quartets with a given cherry, by prefix sums along paths,
  are of the same kind.

### Concurrent work

None found on either of the paper's contributions (normalizing quartet weights for artificial taxa,
or building QMC's graph directly from gene trees) between mid-2021 and mid-2023. Nearest: weighted
ASTRAL (Zhang, Mirarab, Mol. Biol. Evol. 39 (2022) msac215,
[doi](https://doi.org/10.1093/molbev/msac215); preprint February 2022), which weighs gene tree
quartets and optimizes without listing them; the paper calls it "published during our study".

### Since the paper

- **Weighted TREE-QMC.** Y. Han, E. K. Molloy, *Improved robustness to gene tree incompleteness,
  estimation errors, and systematic homology errors with weighted TREE-QMC*, Syst. Biol. 74 (2025)
  758-777, [doi](https://doi.org/10.1093/sysbio/syaf009). Shows that the importance values derived
  for the complete set of species are not a valid normalization for incomplete gene trees, and
  recomputes them per gene tree in `O(n)` (E1); adds support and length weights to the graph built
  from gene trees, at an extra factor `b`; handles polytomies by "refining polytomies and setting the
  resulting edges to have support zero and length zero".
- **wQFM-TREE.** A. Rafi et al., Bioinformatics Advances 5 (2025) vbaf053,
  [doi](https://doi.org/10.1093/bioadv/vbaf053). Adopts TREE-QMC's nonuniform importance values
  ("originally proposed and used in the TREE-QMC method") in a Fiduccia-Mattheyses search; claims
  `O(n³ k log n)` under balance, for binary (or arbitrarily resolved) gene trees. Its introduction
  counts QMC (Snir, Rao 2010) among the summary methods that are "provably statistically
  consistent"; QMC's paper proves no such property.
- **TOB-QMC.** J. Dai, Y. Han, E. K. Molloy, Genome Research (2026),
  [doi](https://doi.org/10.1101/gr.282203.126). Uses TREE-QMC to build a refinement of the tree of
  blobs of a network; its `O(n³ k)` rests on TREE-QMC's Theorem 3.
- **Other works.** Hasan et al. (GBE 2025, [doi](https://doi.org/10.1093/gbe/evaf159)) compare
  quartet weightings fed to wQFM and wQMC, against ASTRAL, (weighted) TREE-QMC and others
  (empirical). wQFM-GDL (Rafi et al., RECOMB-CG 2026, Comparative Genomics, LNCS, pp. 139-160,
  [doi](https://doi.org/10.1007/978-3-032-26891-4_8); extended preprint
  [doi](https://doi.org/10.1101/2025.04.04.647228)) and TQMC-pro (Parsons et al., preprint 2026,
  [doi](https://doi.org/10.64898/2026.01.20.700722)) extend the approach to multi-copy gene trees:
  wQFM-GDL's normalization is "an approximate strategy rather than an exact formulation", and TQMC-pro
  reports that the efficient normalization does not carry over once duplication quartets are
  excluded. QRAFT (Rahman et al., preprint 2026,
  [doi](https://doi.org/10.64898/2026.11.05.764586)) avoids artificial taxa altogether and claims
  `O(kn log² n)` under balance; since its score "does not guarantee that the selected bipartition is
  a true species-tree edge", a bipartition test guards each division and preserves statistical
  consistency.
- **Corrections.** No erratum to the paper. Apart from E1, no later work reports an error in its
  counting algorithm or its complexity theorems. Han's dissertation (*Accurate and Scalable
  Phylogeny Estimation via Graph Cuts*, University of Maryland, 2025, hdl:1903/34726) reprints the
  supplement as its Appendix A, with E2-E6 as printed. A later preprint (ECToBlob, Rhodes et al.
  2026) calls TREE-QMC statistically consistent; the paper claims no such guarantee ("TREE-QMC has
  no such guarantee").

### Formalizations

The formalization of TOB-QMC
([lean4-tob-qmc](https://github.com/formal-phylogenetics/lean4-tob-qmc)) restates Theorem 3 as a
count of work, charging `s² n k` to each subproblem, and bounds it by `14 n³ k` on `n = 2^p + 2`
species; it does not model the quartet graph, the normalization or the algorithms. No other
formalization of TREE-QMC, QMC or wQMC was found (GitHub, the Lean Zulip, the Palomar registry).
This formalization did not use it.

## 11. What's next

### Open directions

- **Statistical consistency.** TREE-QMC has no consistency guarantee; Han's dissertation lists
  it as open, and none is known for QMC or wQMC either, which wQFM-TREE counts as provably
  consistent (Section 10). Under the multispecies coalescent, does the max cut of the normalized quartet graph
  built from the expected quartet frequencies give a split of the species tree, and does the choice
  of normalization (`n0`, `n1`, `n2`) matter? The formalization gives exact definitions of the graph
  and its weights to state the question.
- **Running time under balance.** Theorem 3's `O(n³ k)` is not tight. A division gives each side
  one new artificial taxon and leaves every other artificial taxon on its side, so the two
  subproblems of a division together have two more artificial taxa than their parent, and the
  `2^d` subproblems at depth `d` fewer than `2^{d+1}`, none more than `d`. With the supplement's
  counts per gene tree, `O(a² + abh + b² n)` (proof of Theorem 1), the subproblems at depth `d`
  cost `O(n² + n d 2^d)` per gene tree, and the whole run `O(n² log n · k)`. On paper, not in
  Lean.
- **Running time without balance.** Theorem 3 needs perfectly balanced divisions; the most
  unbalanced divisions, into subproblems of `s − 1` and `3` taxa, cost `Ω(n⁴ k)` at the same
  per-subproblem costs (shown in the formalization of TOB-QMC). Han's dissertation proposes an
  average-case analysis, the expected cost over the divisions. A construction of the graph in
  `O(a² + bn)` per gene tree would give `O(n³ k)` for every division.
- **Lower bounds** for building the quartet graph from `k` gene trees (whether `O(n^{3−ε})` would
  contradict a fine-grained hypothesis), also listed as open in the dissertation; under balance
  the paper's own counts are already below `n³` (above). The closest
  fine-grained result is that computing the quartet distance of two trees is equivalent to counting
  4-cycles (Dudek, Gawrychowski, STOC 2019, [doi](https://doi.org/10.1145/3313276.3316390)).
- **The interval of `α`.** The paper searches `[0, 6]` where Snir and Rao allow up to `4|Q|`, and
  leaves the difference to future work; its effect on which cuts are found is not studied. Snir and
  Rao also show that the best ratio is at least 2 (Corollary 2), so the part of the interval below
  2 cannot contain it.
- **Normalization for multi-copy gene trees.** For missing taxa weighted TREE-QMC computes the
  importance values per gene tree, and it refines polytomies by edges of support zero. Multi-copy
  trees remain: wQFM-GDL's normalization is approximate, TQMC-pro does not normalize the graph, and
  weighted TREE-QMC accepts multilabeled trees without evaluating them ("This option is not
  evaluated").
- **Supertrees.** The paper's Discussion leaves open whether quartet weight normalization helps when
  TREE-QMC is used as a general quartet-based supertree method. Its other further work (comparisons
  with weighted ASTRAL and with other weightings, the random refinement of polytomies, data with
  several individuals per species, gene duplication or missing taxa) is experimental.

### Simpler proofs

- "`x, y` are siblings if and only if `w, z` are in the same subtree off the path" follows directly
  from the rooted characterization at `lca(x, y)` and the description of the subtrees, without the
  cases `i < j` and `i > j` of the paper's ordering claim. Checked in Lean only along the paper's
  route ([`TreeQmc.main_siblings_iff`](../../TreeQmc/SinglyLabeled.lean#L459) goes through [`TreeQmc.main_path`](../../TreeQmc/SinglyLabeled.lean#L426)).
- Lemma 1 and its variants follow from one identity: for the species with labels outside `E`,
  twice the pair weight is `(c₀ + G₁)² − (c₀ + G₂)` with the sums over the labels outside `E`, since
  each singleton adds 1 to the diagonal; the paper's split into three kinds of pairs is not needed.
  On paper.

### The formalization

- The general results on rooted binary gene trees that the proofs use (vertices as paths, lowest
  common ancestors, sums along paths, the quartets with a given lowest common ancestor, the bridge
  to unrooted trees both ways) are in the library `Phylogenetics`
  ([`Phylogenetics.Tree.GeneTree.Vertices`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Vertices.lean), [`Phylogenetics.Tree.GeneTree.Quartets`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Quartets.lean)), next to
  [`GeneTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Basic.lean#L29), where weighted TREE-QMC, wQFM-TREE and other methods that count quartets of gene
  trees can use them.
- [`TreeQmc.RTree.importance`](../../palomar/TreeQmc/Challenge.lean#L202) belongs with the methods that use TREE-QMC's importance values
  (weighted TREE-QMC, wQFM-TREE).
- [`TreeQmc/External/MergeSort/`](../../TreeQmc/External/MergeSort) states merge sort's bound from CSLib; other cost models that charge a
  sort could reuse it.
- Algorithm 4 is counted, not defined: a formal model of the rank-two relaxation heuristic and of its
  gradient descent would let Lemma 3 be stated about the algorithm itself.
