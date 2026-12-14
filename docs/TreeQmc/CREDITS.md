# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization.
- Formalization: Claude Code 2.1.346 (VS Code extension, Claude Agent SDK) with Claude Opus 5.5
  (`claude-opus-5-5`) as the main session and as every sub-agent; one session.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.1, with the conventions of the collection rooted at
  [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).
- Review: no person has reviewed the proofs. Sub-agents other than the writers reviewed the
  statements against the paper and its supplement before the proofs, with every example value
  recomputed; compared the formal proofs with the paper's; checked every finding of the audit
  against the paper with every number recomputed; and checked the report's account of the
  literature against the sources. Comparator compares the Challenge with the Solution.

## First formalization (2026-12-13)

How it was made:

- Setup and inventory: the main session read the paper, its JATS record and its Supplemental
  Materials (no TeX source exists), checked the figures' tables against their trees, listed every
  claim with a label of its own ([`paper_routes.tsv`](paper_routes.tsv)), and found no later
  version or erratum.
- Statements: the main session wrote every definition and statement with `sorry`, the Challenge
  and its definitions in Mathlib's vocabulary, and the bridges between the two; a sub-agent
  reviewed them against the paper, and the baseline was committed before most proofs. Three proof
  agents started on files whose statements the review did not touch.
- Proofs: sub-agents proved the parts of the paper in parallel, one area each: the foundations on
  rooted gene trees; the labels, Eq. 5 and the cost of the cut; the framework and the evaluation
  criteria; the quartet graph and the normalization; the singly labeled case and Eq. 12; Lemmas
  4-6 with Algorithms 1-3; Theorem 1; the bridges; the worked examples. The main session compared
  each statement with the baseline and each proof's route with the paper's, and proved merge
  sort's bound from CSLib.
- Audit: a sub-agent surveyed the literature, which led to the counterexample of E1; another
  compared the formal proofs with the paper's, and the proofs of Eq. 6 and Eq. 12 were rewritten
  onto the paper's route. The main session wrote the report and the README; an independent
  sub-agent, with two sub-agents of its own for the literature, checked every finding against the
  paper and its Supplemental Code and the account of the literature against the sources, and found
  E8 and E9; the main session checked its corrections against the paper and revised the report.
  A sub-agent explored follow-up work and another checked it; the remark on Theorem 3 under
  balance in Section 11 of the report comes from them.
- Integration and checks: the main session committed each part after its checks, ran the axiom
  audit, the route check, Comparator and the cleanup, and wrote the Palomar files.

Figures, from the session transcript, from the start (2026-12-13 19:12 UTC-8) to the commit that
completed the report (a1ecfcd, 2026-12-13 22:48 UTC-8):

- elapsed time: 3.6 hours, in one session, including the time between the maintainer's messages;
- sub-agents: 18 (15 started by the main session, 3 by sub-agents), at most 8 running at once,
  with 6.4 hours of working time in all and 1,358 tool calls; tokens: 2.02 M output, 6.55 M input,
  250 M cache reads;
- main session: 440 tool calls; tokens: 0.66 M output, 1.32 M input, 197 M cache reads;
- model calls: Claude Opus 5.5, 450 in the main session and 1,289 in the sub-agents.

The figures count only the work recorded in the transcript; the maintainer's time is not counted.

## The framework of Quartet MaxCut in the root library (2026-12-14)

The quartet graph of QMC and wQMC and the divide-and-conquer framework of the supplement's Section 1,
first written in this repository ([`TreeQmc/QuartetGraph.lean`](../../TreeQmc/QuartetGraph.lean), [`TreeQmc/Framework.lean`](../../TreeQmc/Framework.lean)), went up to
the root library lean4-phylogenetics in its version 0.8.0, in the namespace
`Phylogenetics.Amalgamation`. This repository uses the root's declarations, and its own names for
them are deprecated aliases. A Claude Code session with Claude Opus 5.5 made the switch and checked
with the skill's statement diff that no statement of the Challenge or the Solution changed.
