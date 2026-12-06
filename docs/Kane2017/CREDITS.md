# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the whole paper and chose
  to start it from the Kane-Tao modules of lean4-astral-iii.
- Formalization: Claude Opus 5.5 (`claude-opus-5-5`), in Claude Code 2.1.337 (VS Code extension,
  Claude Agent SDK): one main session and its sub-agents, all of the same model. The starting point
  was lean4-astral-iii's `AstralIII/External/KaneTao2017/` at `cbf7652b` (Theorems 1 and 2 for finite
  sets, Proposition 5, inequality (4) by an entropy argument, the sharpness by binomial bounds),
  written by the same model in that repository; it was imported unchanged as the first commit and
  then renamed.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.1, with the conventions of lean4-phylogenetics.
- Review: no person has reviewed the proofs. Independent agents of the same model checked the
  statements against the paper's TeX before the proofs, the formal proofs against the paper's
  arguments afterwards, and the report's findings and literature against the TeX and the works
  themselves.

## First formalization (2026-12-06)

How it was made:

- The main session read the paper's TeX, wrote the inventory and the plans for the numerics and for
  Remark 6, and stated every claim with `sorry` proofs: the Challenge, the Solution, the routes of the
  paper's proofs and the audit. The imported modules were reorganized: the paper's own argument for
  (4) and for the sharpness became the main chain, and the imported arguments were kept as theorems
  of their own.
- A review agent checked every statement against the TeX; its corrections (the error in Remark 6's
  formula for every `b`, the box (6) right as printed) went into the statement baseline.
- Seven prover agents, each in its own git worktree and on its own files, proved the statements: the
  set-level results with the reduction to finite cells, Young's inequality and Stirling; the boundary
  of (4); its interior and assembly; the certified numerics; Remark 6's one-dimensional inequality;
  Lemma 8; Theorem 7 and Remark 9. A literature agent searched the work since the paper.
- The main session merged each branch after checking its statements against the baseline, ran the
  audit, the route check and Comparator, removed the hypotheses that step lemmas did not use, and
  wrote the README and the report.
- A review agent compared every formal proof with the paper's (no departure without a reason; two
  departures stated more fully), and another checked the report's findings and literature (the
  literature corrected against the works themselves, two findings reclassified).

Figures, from 2026-12-06 08:35 CST to the commit that completes [`REPORT.md`](REPORT.md), 10:23 CST:

- elapsed time: 1.81 h;
- sub-agents: 12 (11 launched by the main session, 1 by a sub-agent), at most 8 running at once,
  3.3 h of working time in all;
- tool calls: 709 by the sub-agents, 192 by the main session;
- tokens, sub-agents: 1.20M output, 2.81M input, 107M cache reads; main session: 0.34M output,
  0.58M input, 100M cache reads;
- model calls: `claude-opus-5-5`, 193 by the main session and 682 by the sub-agents.

The figures do not include the formalization of the starting modules in lean4-astral-iii, nor the
same session's earlier work on the collection's library and catalogs that day.
