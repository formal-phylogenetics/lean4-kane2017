# Kane, Tao 2017, in Lean

[![Lean Action CI](https://github.com/formal-phylogenetics/lean4-kane2017/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-kane2017/actions/workflows/lean_action_ci.yml)

This repository is a Lean 4 formalization of Daniel Kane and Terence Tao (2017), "A bound on
partitioning clusters", Electron. J. Combin. 24(2), #P2.31,
[doi:10.37236/6797](https://doi.org/10.37236/6797) (arXiv:1702.00912v2). For a finite collection `X` of
sets, the paper bounds the number of ways a member of `X` splits into two disjoint members,
`|{(A₁, A₂, A) ∈ X³ : A = A₁ ⊎ A₂}| ≤ |X|^{3/p}` with `p = log₃(27/4)`, `3/p = 1.72598…`, and shows the
exponent is best possible; the count bounds the running time of ASTRAL's dynamic program over clusters.
The proof is a convolution estimate on `{0,1}ⁿ`, reduced by tensorization to a one-dimensional
inequality. The paper extends it to `k` parts (Remark 6) and proves the analogous bound
`E(A) ≤ |A|^{log₂ 6}` for the additive energy of a subset of `{0,1}ⁿ`.

Every mathematical claim of the paper is formalized and proved, nothing assumed: the theorems, the
lemma, the remarks (Remark 6 included, which the paper only sketches), the claims of the running text
and every decimal the paper prints. The paper belongs to the hub
[lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree), in the
collection rooted at [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).

## Status

| Part of the paper | Status |
| --- | --- |
| Theorem 1, its sharpness, the trivial bound (2), the bound on ASTRAL's pairs | Proved, for arbitrary sets, by the paper's reduction to finite cells |
| Theorem 2, Proposition 5, Remarks 3 and 4 | Proved |
| Inequality (4) and its equality cases | Proved by the paper's argument: the faces, the corner, compactness, the critical points and their numerical values |
| Remark 6, `k` parts | Proved along the sketch, with one step added where the sketch is wrong (E6) |
| Theorem 7, Lemma 8, Remark 9 | Proved |
| The paper's decimals | Proved, by certified enclosures of logarithms |

## Main results

The theorems marked ✓ are stated in the Challenge
([`palomar/Kane2017/Challenge.lean`](palomar/Kane2017/Challenge.lean)).

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 ✓ | [`Kane2017.theorem1`](Kane2017/Section1/Clusters.lean#L252) | `\|{(A₁, A₂, A) ∈ X³ : A = A₁ ⊎ A₂}\| ≤ \|X\|^{3/p}`, `p = log₃(27/4)` |
| Theorem 1, second part ✓ | [`Kane2017.theorem1_sharp`](Kane2017/Section1/Stirling.lean#L255) | no exponent `q > p` works in place of `p` |
| (2) ✓ | [`Kane2017.trivial_bound_sets`](Kane2017/Section1/Clusters.lean#L263) | the trivial bound `\|X\|²` |
| Theorem 2 ✓ | [`Kane2017.theorem2_cube`](Kane2017/Section1/Cube.lean#L79) | `f * g * h (1ⁿ) ≤ ‖f‖_{ℓᵖ} ‖g‖_{ℓᵖ} ‖h‖_{ℓᵖ}` on `{0,1}ⁿ` |
| Remark 3 | [`Kane2017.remark3`](Kane2017/Section1/Remark3.lean#L29) | Young's inequality: (3) with `3/2` in place of `p` |
| Remark 4 ✓ | [`Kane2017.remark4`](Kane2017/Section1/Clusters.lean#L280) | three collections: `\|X\|^{1/p} \|X₁\|^{1/p} \|X₂\|^{1/p}` |
| Proposition 5 | [`Kane2017.convEstimate_sum`](Kane2017/Section1/Convolution.lean#L167) | the estimate tensorizes |
| (4) ✓ | [`Kane2017.inequality4`](Kane2017/Section1/OneDimPaper.lean#L63) | `(ab(1-c))^{1/p} + (bc(1-a))^{1/p} + (ca(1-b))^{1/p} ≤ 1` on `[0,1]³`, with its equality cases and sharpness |
| Remark 6 ✓ | [`Kane2017.remark6_conv`](Kane2017/Section1/RemarkK/Conv.lean#L323), [`Kane2017.remark6_sets`](Kane2017/Section1/RemarkK/Conv.lean#L424) | `k` functions with `p_k = log_k(k^k/(k-1)^{k-1})`, and `\|X\|^{k/p_k}` partitions into `k - 1` parts |
| Theorem 7 ✓ | [`Kane2017.theorem7`](Kane2017/Section2/Energy.lean#L287), [`Kane2017.theorem7_sharp`](Kane2017/Section2/Energy.lean#L365) | `E(A) ≤ \|A\|^{log₂ 6}` for `A ⊆ {0,1}ⁿ ⊂ ℤⁿ`, with the best exponent |
| Lemma 8 ✓ | [`Kane2017.lemma8`](Kane2017/Section2/Lemma8.lean#L59) | `a₀ᵖ + 4(a₀a₁)^{p/2} + a₁ᵖ ≤ (a₀ + a₁)ᵖ`, `p = log₂ 6` |
| Remark 9 ✓ | [`Kane2017.remark9_l2`](Kane2017/Section2/Remark9.lean#L254), [`Kane2017.remark9_four`](Kane2017/Section2/Remark9.lean#L295), [`Kane2017.remark9_count`](Kane2017/Section2/Remark9.lean#L351) | `‖f * f‖_{ℓ²} ≤ ‖f‖²_{ℓ^{4/p}}` and its consequences |

## What the audit found

| E | Finding |
| --- | --- |
| E6 | Remark 6's formula for `d²v/du²` is wrong for every `b`, and `v(u)` is not convex for `b ≥ 2`, so the sketch's count of critical points fails for `k ≥ 4`; the remark holds |
| E8 | In Lemma 8, "`(2p-2)x ≤ px`" is false for every `x > 0`; the concavity it serves holds |
| E4 | The value of `1 + (u/2)^{1/(p-1)}` at `0` is `1`, not `0`; with the printed value the facts listed for (9) contradict its second solution, and with the true value they do not give it |
| E1 | The reduction of Theorem 2 to `n = 1` assumes `f, g, h ≥ 0` with non-zero norms |
| E3 | The monotonicity of `x ↦ x + x^{1-p}` is stated backwards |

Every result of the paper holds as stated. The other findings, typos included:
[REPORT.md](docs/Kane2017/REPORT.md), Sections 1 and 3. Every proof follows the paper's, except four
steps where the paper's argument is wrong or has a gap:
[REPORT.md, Section 7](docs/Kane2017/REPORT.md#7-departures-from-the-papers-proofs).

## Trust

- `lake build` succeeds with no `sorry` outside the Challenge's statements, no `axiom` and no
  `native_decide`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, and of the
  libraries it requires, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and lists the
  results from prior work that each result uses.
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the
  paper's proof cites ([`docs/Kane2017/paper_routes.tsv`](docs/Kane2017/paper_routes.tsv)); the
  differences, each with its reason, are in
  [`docs/Kane2017/route_differences.tsv`](docs/Kane2017/route_differences.tsv).
- Comparator accepts the Solution, with Lean's kernel and NanoDa.
- AI agents reviewed the statements against the paper before the proofs, the proofs against the
  paper's arguments afterwards, and the report's findings against the paper's text. No person has
  reviewed the formalization yet.

## Dependencies

| Library | Provides |
| --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | Real powers and logarithms, convexity, compactness, Stirling's formula, Hölder and Cauchy-Schwarz |
| [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics) | The collection's root library, which every repository requires |
| [lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree) | The hub's library of species tree estimation |

## Palomar

[`palomar/Kane2017/`](palomar/Kane2017) holds the submission:
[`Challenge.lean`](palomar/Kane2017/Challenge.lean) (the statements, in Mathlib's vocabulary, with the
definitions copied from [`Kane2017/Defs.lean`](Kane2017/Defs.lean)),
[`Solution.lean`](palomar/Kane2017/Solution.lean) (their proofs, from the library) and
[`comparator.json`](palomar/Kane2017/comparator.json). To compare them:

```sh
lake env lake comparator --config=palomar/Kane2017/comparator.json
```

## Building

```sh
lake exe cache get
lake build
lake build Phylogenetics PhyloSpeciesTree
lake env lean scripts/Audit.lean
python3 scripts/route_check.py check docs/Kane2017/paper_routes.tsv --accept docs/Kane2017/route_differences.tsv
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Holds |
| --- | --- |
| [`Kane2017/Section1/`](Kane2017/Section1) | Section 1: Theorems 1 and 2, Proposition 5, inequality (4) and its proof, Remarks 3, 4 and 6, the sharpness, the numerical values; and two other arguments, for (4) and for the sharpness, outside the chain of the paper's proofs |
| [`Kane2017/Section2/`](Kane2017/Section2) | Section 2: the additive energy, Theorem 7, Lemma 8, Remark 9, the numerical values |
| [`Kane2017/Basic/`](Kane2017/Basic) | Certified enclosures of logarithms ([README](Kane2017/Basic/README.md)) |
| [`Kane2017/External/`](Kane2017/External) | Young's convolution inequality ([README](Kane2017/External/README.md)) |
| [`Kane2017/Defs.lean`](Kane2017/Defs.lean) | The Challenge's definitions in Mathlib's vocabulary |
| [`palomar/Kane2017/`](palomar/Kane2017) | The Palomar submission |
| [`docs/Kane2017/`](docs/Kane2017) | The audit report, the credits, the routes of the paper's proofs, the generators of the numerical bounds |
| [`scripts/`](scripts) | The audit and its generator, the route check, the copy of the Challenge's definitions |

## Related work and credits

- P. Ivanisvili proved the bound for `k` parts in full by another argument (Electron. J. Combin. 24(2)
  (2017), #P2.43); later work generalizes Theorem 7 and Lemma 8. The paper's place in the literature,
  and what could come next: [REPORT.md](docs/Kane2017/REPORT.md), Sections 10 and 11.
- The formalization was written by AI agents (Claude Opus 5.5, in Claude Code), at the request of
  The-Anh Vu-Le, following the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper)
  procedure; no person has reviewed the proofs yet. How it was made:
  [CREDITS.md](docs/Kane2017/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
