# Audit of the paper and the formalization

Paper: Daniel Kane, Terence Tao, *A bound on partitioning clusters*, Electron. J. Combin. 24(2)
(2017), #P2.31, <https://doi.org/10.37236/6797>, arXiv:1702.00912v2. The audit was made against the
arXiv LaTeX source of v2, whose text is the published one. Section, result and equation numbers are
the paper's: Theorems 1, 2 and 7, Remarks 3, 4, 6, 9 and 10, Proposition 5, Lemma 8, equations (1)–(10).
Line numbers ("TeX l. …") refer to that source.

Status of the formalization:

- Every mathematical claim of the paper is stated and proved: its numbered results, its remarks
  (Remark 6 included, which the paper only sketches), the claims of its running text (the reduction of
  Theorem 1 to finite sets, the example that shows the exponent is sharp, the equality cases of (4),
  the bound on ASTRAL's pairs) and every decimal it prints.
- The results that the paper takes from elsewhere are proved too (Section 2): Young's convolution
  inequality in [`Kane2017/External/Young/`](../../Kane2017/External/Young) by Hölder's inequality; Stirling's formula,
  Cauchy-Schwarz and the arithmetic-geometric mean inequality from Mathlib. Nothing is assumed.
- `lake build` succeeds; the only `sorry`s are the Challenge's, by design. [`scripts/Audit.lean`](../../scripts/Audit.lean)
  checks that every declaration of the library and every theorem of the Solution depends only on
  [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). [`scripts/route_check.py`](../../scripts/route_check.py) checks that every proof uses
  the results that the paper's proof cites; the differences are recorded with their reasons
  (Section 8).
- The Challenge, [`palomar/Kane2017/Challenge.lean`](../../palomar/Kane2017/Challenge.lean), states the main results in Mathlib's vocabulary;
  Comparator accepts the Solution, with Lean's kernel and NanoDa.
- No statement of the paper had to change. The misprints in three statements (the equality cases of
  (4), Remark 6's bound on partitions, Remark 9's count) are read as the paper means them (E9).
- Every proof follows the paper's, except four steps where the paper's argument is wrong or has a gap
  (Section 7). Two other arguments for (4) and for the sharpness of Theorem 1 are kept in the library
  as theorems of their own, outside the chain of the paper's proofs (Section 11).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E2: near `(0, 1, 1)`, the "expression" of the left side of (4) is an upper bound, not an equality (argument unaffected). E3: the monotonicity of `x ↦ x + x^{1-p}` is stated backwards (conclusion holds). E4: `1 + (u/2)^{1/(p-1)}` is `1`, not `0`, at `u = 0`; with the printed value, the facts listed for (9) contradict its second solution. E5: Remark 6 states the interior region in the wrong variables (argument unaffected). E6: Remark 6's formula for `d²v/du²` is wrong for every `b`, and `v(u)` is not convex for `b ≥ 2`, so the sketch's count of critical points fails for `k ≥ 4`. E8: "`(2p-2)x ≤ px`" in the proof of Lemma 8 is false for every `x > 0` (the concavity it serves holds). |
| Gaps | E1: the reduction of Theorem 2 to `n = 1` assumes `f, g, h ≥ 0` with non-zero norms. E4: with the true value at `0`, the facts listed for (9) do not give its second solution. E7: Remark 6 uses `p_k ≤ p_{k-1}` and `p_k > k/(k-1)` without proof. |
| Missing hypotheses | None. |
| Redundant hypotheses | `n ≥ 1` in Theorem 2 and Remark 6, `n₁, n₂ ≥ 1` in Proposition 5, `k ≥ 3` in Remark 6 (Section 5). |
| Use of cited results | All correct (Section 2). |
| Typos | E9. |

Every result of the paper holds as stated.

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| Young's convolution inequality, trilinear form, exponents `3/2, 3/2, 3/2` | Remark 3 (TeX l. 164) | W. H. Young 1912; Hardy, Littlewood, Pólya, *Inequalities*, Thm 383 | [`External.Young.young_three_halves`](../../Kane2017/External/Young/Young.lean#L31) | Hölder's inequality, twice: the standard proof |

### Standard facts used without citation, or cited and in Mathlib

| Fact | Where | In the formalization |
| --- | --- | --- |
| Stirling's approximation `n! = nⁿ e^{-n+o(n)}` | sharpness of Theorem 1 (TeX l. 142) | [`Kane2017.stirling_log`](../../Kane2017/Section1/Stirling.lean#L29), from Mathlib's `Stirling.tendsto_stirlingSeq_sqrt_pi` |
| Cauchy-Schwarz | (5) (l. 226), Theorem 7 (l. 374), Remark 9 (l. 382) | `Real.sum_sqrt_mul_sqrt_le`; [`Kane2017.solutions4_le_sqrt`](../../Kane2017/Section2/Energy.lean#L271) and the weighted form [`Kane2017.en_cs`](../../Kane2017/Section2/Energy.lean#L255) |
| Arithmetic-geometric mean inequality | near `(0, 1, 1)` (l. 219) | [`Kane2017.corner_amgm`](../../Kane2017/Section1/OneDimBoundary.lean#L108), by `(α + γ)² ≥ 4αγ` |
| Concavity of `x ↦ x^{1/p}` | near `(0, 1, 1)` (l. 216) | [`Kane2017.corner_concave`](../../Kane2017/Section1/OneDimBoundary.lean#L89), by Bernoulli's inequality (`rpow_one_add_le_one_add_mul_self`) |
| Compactness: a continuous function on a compact set attains its minimum; at an interior minimum the derivative vanishes | (7) (l. 250), Lemma 8 (l. 345) | `IsCompact.exists_isMinOn`, `IsLocalMin.hasDerivAt_eq_zero` |
| Continuity transfers a strict inequality on a face to a neighbourhood ("by continuity") | (4) (l. 220, 232) | the tube lemma `IsCompact.eventually_forall_of_forall_eventually` |
| Additive energy (definition) | Section 2 (l. 320) | Tao, Vu, *Additive combinatorics*; [`Kane2017Challenge.energy`](../../palomar/Kane2017/Challenge.lean#L116) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Young's inequality | Remark 3 | Correct: `1/q + 1/r + 1/s = 2` with `q = r = s = 3/2`, and with indicator functions it gives (2). |
| Stirling's approximation | sharpness of Theorem 1 | Correct. |
| Cauchy-Schwarz | (5), Theorem 7, Remark 9 | Correct. |

The other citations give context and are not used in proofs: ASTRAL [mrbzsw], [mw], the median-tree
algorithms [hl], [bs], the NP-hardness of the weighted quartet consensus [ls], the Kunze-Stein
phenomenon [kunze], hypercontractivity [hyper], and compressions [bl].

## 3. Errors and gaps in the paper

### E1. The reduction of Theorem 2 to `n = 1` (TeX l. 194–208)

"We may normalize `‖f‖ = ‖g‖ = ‖h‖ = 1`, so that we may write `f(0) = a^{1/p}`, `f(1) = (1-a)^{1/p}`, …
for some `0 ≤ a, b, c ≤ 1`." Theorem 2 is stated for real-valued `f, g, h`; writing `f(0) = a^{1/p}`
takes `f ≥ 0`, and the normalization takes non-zero norms. The statement holds: `f * g * h (1)` is at
most `|f| * |g| * |h| (1)`, the norms of `|f|` and `f` agree, and a zero norm makes both sides vanish.
[`Kane2017.unit_bound`](../../Kane2017/Section1/Convolution.lean#L29) and [`Kane2017.convEstimate_unit`](../../Kane2017/Section1/Convolution.lean#L94) make the reduction so, and
[`Kane2017.convKEstimate_unit_of`](../../Kane2017/Section1/RemarkK/Conv.lean#L264) the same in Remark 6.

### E2. Near `(0, 1, 1)` (TeX l. 211–213)

"Writing `(a,b,c) = (α, 1-β, 1-γ)` … we can write the left-hand side of (4) as
`(αγ)^{1/p} + ((1-β)(1-γ)(1-α))^{1/p} + (αβ)^{1/p}`." The first and third terms of (4) there are
`(α(1-β)γ)^{1/p}` and `((1-γ)αβ)^{1/p}`: the printed expression is an upper bound, which is all the
argument uses ([`Kane2017.corner_le`](../../Kane2017/Section1/OneDimBoundary.lean#L62)).

### E3. The shape of `x ↦ x + x^{1-p}` (TeX l. 256)

"The function `x ↦ x + x^{1-p}` is increasing for `x < (p-1)^{1/p}` and decreasing for
`x > (p-1)^{1/p}`." Its derivative is `1 - (p-1)x^{-p}`, negative below `(p-1)^{1/p}` and positive above:
the function decreases, then increases. The conclusion, that it takes each value at most twice, holds
([`Kane2017.phi_strictAntiOn`](../../Kane2017/Section1/OneDimInterior.lean#L283), [`Kane2017.phi_strictMonoOn`](../../Kane2017/Section1/OneDimInterior.lean#L299), [`Kane2017.phi_two_of_three`](../../Kane2017/Section1/OneDimInterior.lean#L318)).

### E4. The solutions of (9) (TeX l. 269)

"The function `u ↦ 1 + (u/2)^{1/(p-1)}` is convex, equals 2 when `u = 2`, 0 when `u = 0`, and is larger
than `u` for sufficiently large `u`. As a consequence, the equation (9) has exactly two solutions, one at
`u = 2` and one with `u > 2`."

- The value at `u = 0` is `1` ([`Kane2017.gU_two_zero`](../../Kane2017/Section1/OneDimInterior.lean#L387)).
- With the printed value `0`, the listed facts contradict the conclusion: a convex function equal to
  `u` at `u = 0` and `u = 2` lies on or above `u` for `u ≥ 2`, so there would be no solution `u > 2`.
- With the true value `1`, the listed facts do not give a solution `u > 2`: `u + (u-2)²/4` is convex,
  equal to `1` at `0` and to `2` at `2`, and above `u` everywhere else. The paper reads the second
  solution off its Figure 2 and computes it, `u = 10.70297…`. The missing fact is the slope of `g - id` at `2`,
  `1/(2(p-1)) - 1 < 0` (since `p > 3/2`): `g < id` just after `2`, so a second solution exists, and with
  convexity there are no others. [`Kane2017.up_roots`](../../Kane2017/Section1/OneDimInterior.lean#L446) adds it; the value at `0` is not needed.

### E5. Remark 6, the interior region (TeX l. 299)

"One needs to show that `f(x₁) + ⋯ + f(x_k) - p log(x₁ + ⋯ + x_k) ≥ 0` for `ε ≤ x₁, …, x_k ≤ 1-ε`."
That is the range of the variables `aⱼ`; the `xⱼ = ((1-aⱼ)/aⱼ)^{1/p}` range over a box like (6) (for
`k = 3` the second critical point has `z = 2.48086…`). The argument is unaffected.

### E6. Remark 6, the second derivative of `v(u)` (TeX l. 310–313)

"Differentiating twice gives (after some algebra)
`d²v/du² = ((p-1)/vᵖ)(dv/du)(2-p)u/((b-1)vᵖ + (p-1)u) > 0`, so `v` is again a convex function of `u`,
and so as before the equation `u = a-1+bv` has at most two solutions."

- The formula is wrong for every `b`. Along the curve `uv^{1-p} = a + (b-1)v`,
  `d²v/du² = (p-1) v ((2-p)u - 2(b-1)vᵖ)/D³`, `D = (b-1)vᵖ + (p-1)u` (from
  `u(v) = (a + (b-1)v)v^{p-1}`, [`Kane2017.uCurve_second_deriv`](../../Kane2017/Section1/RemarkK/OneDim.lean#L371)). For `b = 1` the printed formula has
  `vᵖD` where `D²` belongs, and they agree only where `vᵖ = (p-1)u`: at `k = 3`, `a = 2`, `b = 1`, `v = 2`
  the second derivative is `0.08636…` and the printed formula gives `0.06375…`
  ([`Kane2017.uCurve_formula_false`](../../Kane2017/Section1/RemarkK/OneDim.lean#L392)).
- The sign, and so the convexity of `v(u)`, holds for `b = 1` ([`Kane2017.uCurve_concave_one`](../../Kane2017/Section1/RemarkK/OneDim.lean#L358)) and fails
  for `b ≥ 2`: for `k = 4`, `a = b = 2`, `u(v)` is not concave ([`Kane2017.uCurve_not_concave`](../../Kane2017/Section1/RemarkK/OneDim.lean#L449)). The
  count of critical points then fails as argued for the splits with `a, b ≥ 2`, which exist for
  `k ≥ 4`; a split with `a = 1` is one with `b = 1` after exchanging `x` and `z`, so for `k = 3` the
  sketch's argument stands (as in Section 1).
- Remark 6's statements hold: P. Ivanisvili proved them by another argument (Section 10), and the
  formalization proves them along the sketch with one added step: at a minimum inside the cube, the
  second-order condition along `eᵢ - eⱼ` forbids two coordinates above `(p-1)^{1/p}`, where `f'' < 0`, so
  one coordinate is apart from the others ([`Kane2017.critK_one_large`](../../Kane2017/Section1/RemarkK/OneDim.lean#L468)).

### E7. Remark 6, facts about `p_k` (TeX l. 298, 313, 315)

The sketch uses three facts about `p_k = log_k(k^k/(k-1)^{k-1})` that it does not prove: `1 < p_k < 2`
("since `1 < p < 2`"), `p_k > k/(k-1)` ("which in turn follows from the inequality `p > k/(k-1)`"), and,
in "an induction on `k` to handle boundary cases", `p_k ≤ p_{k-1}`: on a face `aⱼ = 1` the remaining
`k - 1` terms carry the exponent `1/p_k`, the induction hypothesis `1/p_{k-1}`. All three hold for
`k ≥ 3` ([`Kane2017.pK_bounds`](../../Kane2017/Section1/RemarkK/Basic.lean#L170), [`Kane2017.pK_lt_pred`](../../Kane2017/Section1/RemarkK/Basic.lean#L104), from bounds on `log(1 + 1/t)`).

### E8. Lemma 8, the concavity of the left side of (10) (TeX l. 355)

"Since `(2p-2)x^{p/2} ≤ (2p-2)x ≤ px` and `p < 4`, we conclude that `x^{p-1} + 2x^{(p-2)/2} - 2x^{p/2}` is
strictly concave." With `p = log₂ 6 = 2.58496…`, `2p - 2 = 3.16992… > p`, so `(2p-2)x ≤ px` is false for
every `x > 0` ([`Kane2017.elem_step_false`](../../Kane2017/Section2/Elementary.lean#L256)). The bracket of the second derivative is still negative on
`(0, 1]`: `(2p-2)x^{p/2} + p - 4 - px ≤ (p-2)x + p - 4 ≤ 2p - 6 < 0`, using `x^{p/2} ≤ x` and `p < 3`
([`Kane2017.elem_bracket_neg`](../../Kane2017/Section2/Elementary.lean#L262)). The concavity, and Lemma 8, hold.

### E9. Typos

- TeX l. 136: a full stop is missing after "the left-hand side of (1)".
- TeX l. 142: "`|S|`" for `|X|`.
- TeX l. 190: `\|f\|_{\ell^p(\{0,1\}^{n_1+n_2}}` lacks its closing parenthesis (three times).
- TeX l. 209: the equality cases of (4) list `(0, 1, 1)` twice; the third is `(1, 1, 0)`, as "four
  different locations" (l. 211) confirms. [`Kane2017.inequality4_eq`](../../Kane2017/Section1/OneDimPaper.lean#L125) states the four.
- TeX l. 240: the bounds of the box (6) carry the exponent `p` where the change of variables gives
  `1/p`; as printed the claim still holds (the box contains the image of `[ε, 1 - ε]`, and its faces
  correspond to points outside `[ε, 1 - ε]`), and [[`Kane2017.xOf_mem_six`](../../Kane2017/Section1/OneDimInterior.lean#L135)] states it so.
- TeX l. 297: "`X × X × X`" for `Xᵏ` in Remark 6's bound on `(A₁, …, A_{k-1}, A)`.
- TeX l. 372: "`A₀, A₁ ⊂ {0,1}ⁿ`" for `{0,1}^{n-1}`.
- TeX l. 384: "`A₁, A₂, A₃, A₄ ∈ {0,1}ⁿ`" for `⊆`.

## 4. Missing hypotheses

None: every statement holds as the paper means it; the three statements with misprints (E9) hold once
these are read as meant.

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Theorem 2 | `n ≥ 1` (the case `n = 0` holds: `f * g * h (1⁰) = f g h` at the one point, and the norms are `\|f\|`, `\|g\|`, `\|h\|`) | [`Kane2017.theorem2`](../../Kane2017/Section1/Convolution.lean#L225) holds for every finite set of coordinates; the Challenge keeps `n ≥ 1` |
| Proposition 5 | `n₁, n₂ ≥ 1` (the splitting holds for empty sets of coordinates) | [[`Kane2017.convEstimate_sum`](../../Kane2017/Section1/Convolution.lean#L167)] holds for any two finite sets of coordinates |
| Remark 6 | `k ≥ 3`: for `k = 2`, `p₂ = 2` and the bound is the Cauchy-Schwarz inequality | [[`Kane2017.inequalityK`](../../Kane2017/Section1/RemarkK/OneDim.lean#L1344)] and [[`Kane2017.convKEstimate_unit_of`](../../Kane2017/Section1/RemarkK/Conv.lean#L264)] take `k ≥ 2`; the bounds of record keep `k ≥ 3` |
| Remark 6, the convolution bound | `n ≥ 1`, inherited from Theorem 2 | [`Kane2017.remark6_conv`](../../Kane2017/Section1/RemarkK/Conv.lean#L323) has no such hypothesis |

## 6. How the formalization reads the paper

- A finite collection of sets is a `Finset (Set α)`: the sets themselves may be infinite, as in the
  paper (l. 111, 156). The library proves Theorem 1 first for finite sets ([`Kane2017.theorem1_finset`](../../Kane2017/Section1/Theorem1.lean#L177))
  and reduces to it by the paper's cells ([`Kane2017.collapse`](../../Kane2017/Section1/Clusters.lean#L55)).
- The cube `{0,1}ⁿ ⊂ ℤⁿ` is `Fin n → Fin 2` with sums in `ℤⁿ` in the Challenge, and the subsets of the
  coordinates in the library (`x + y + z = 1ⁿ` as a partition of the coordinates into three sets); the
  bijection [`Kane2017.cubeEquiv`](../../Kane2017/Section1/Cube.lean#L29) carries one to the other ([`Kane2017.conv_cube`](../../Kane2017/Section1/Cube.lean#L59), [`Kane2017.lpNorm_cube`](../../Kane2017/Section1/Cube.lean#L70)).
- `‖f‖_{ℓᵖ} = (∑ |f(x)|ᵖ)^{1/p}`, also for complex `f` (Remark 9). The "integral" of Remark 9 (l. 383)
  is the sum over the quadruples.
- The additive energy of a subset of `{0,1}ⁿ` is taken in `ℤⁿ` (in `(ℤ/2)ⁿ` it would differ: there
  `E({0,1}) = 8`).
- Remark 6's set bound counts the tuples `(A₁, …, A_{k-1}, A) ∈ Xᵏ` with the `Aⱼ` pairwise disjoint and
  union `A`.
- A decimal printed as `d…` with `k` decimals is read as `d ≤ v < d + 10^{-k}`. Two of Lemma 8's,
  `1.29634…` and `1.376738…`, are rounded (the values are `1.2963389…` and `1.3767377…`), and are stated
  as `|v - d| < 5 · 10^{-(k+1)}`.
- "Exactly two critical points" and "exactly two solutions" are stated as: a solution exists with the
  property, and every solution is one of the two.

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Theorem 2, the case `n = 1` ([`Kane2017.unit_bound`](../../Kane2017/Section1/Convolution.lean#L29)); likewise Remark 6 ([`Kane2017.convKEstimate_unit_of`](../../Kane2017/Section1/RemarkK/Conv.lean#L264)) | normalizes `f, g, h` and writes `f(0) = a^{1/p}` | passes to `\|f\|, \|g\|, \|h\|` and treats a zero norm apart, then the same normalization | the step has a gap: it needs `f ≥ 0` and non-zero norms | E1 |
| The solutions of (9) ([`Kane2017.up_roots`](../../Kane2017/Section1/OneDimInterior.lean#L446)) | convexity, `g(2) = 2`, the value at `0`, `g(u) > u` for large `u`, and the figure | the same convexity, with the slope `1/(2(p-1)) - 1 < 0` of `g - id` at `2` | the paper's facts do not give the second solution | E4 |
| Remark 6, the critical points inside the cube ([`Kane2017.critK_one_large`](../../Kane2017/Section1/RemarkK/OneDim.lean#L468), [`Kane2017.inequalityK`](../../Kane2017/Section1/RemarkK/OneDim.lean#L1344)) | `v(u)` is convex for every split `(a, b)`, so at most two solutions | at a minimum, the second-order condition leaves one coordinate apart, where `v(u)` is convex | the convexity is false for the splits with `a, b ≥ 2` (`k ≥ 4`) | E6 |
| Lemma 8, the concavity of the left side of (10) ([`Kane2017.elemL_strictConcaveOn`](../../Kane2017/Section2/Elementary.lean#L278)) | `(2p-2)x^{p/2} ≤ (2p-2)x ≤ px` | `(2p-2)x^{p/2} + p - 4 - px ≤ (p-2)x + p - 4 ≤ 2p - 6 < 0` | the paper's inequality is false | E8 |

## 8. What each result depends on

Every result depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). The table, from
[`scripts/Audit.lean`](../../scripts/Audit.lean), lists the results from prior work that each proof uses; the others use none.

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| main:sharp | [`Kane2017.theorem1_sharp`](../../Kane2017/Section1/Stirling.lean#L255) | [`Kane2017.stirling_log`](../../Kane2017/Section1/Stirling.lean#L29) |
| sharp:asym | [`Kane2017.sharp_asymptotics`](../../Kane2017/Section1/Stirling.lean#L165) | [`Kane2017.stirling_log`](../../Kane2017/Section1/Stirling.lean#L29) |
| rem:young | [`Kane2017.remark3`](../../Kane2017/Section1/Remark3.lean#L29) | [`External.Young.young_three_halves`](../../Kane2017/External/Young/Young.lean#L31) |
| rem:young:lt | [`Kane2017.remark3_le`](../../Kane2017/Section1/Remark3.lean#L42) | [`External.Young.young_three_halves`](../../Kane2017/External/Young/Young.lean#L31) |
| rem:young:triv | [`Kane2017.remark3_trivial`](../../Kane2017/Section1/Remark3.lean#L95) | [`External.Young.young_three_halves`](../../Kane2017/External/Young/Young.lean#L31) |

The labels are those of [`docs/Kane2017/paper_routes.tsv`](paper_routes.tsv), where each result's Lean name appears in its
docstring. The route check finds that every proof uses the results that the paper's proof cites,
except the differences recorded in [`docs/Kane2017/route_differences.tsv`](route_differences.tsv), each with its reason: the
departure of Lemma 8 (E8), which replaces a step of the paper's route; Remark 6's reuse of the
three-variable steps in `k` variables ("by repeating the above arguments"); and facts the paper uses
without citing them (the trivial case `n = 0` of Theorem 7, `1 < p_k < 2`). The other departures of
Section 7 add steps that are not results of the paper and leave the routes as they are; their
docstrings state them.

## 9. Not formalized

- The description of ASTRAL's dynamic program (l. 125–136) beyond the bound it needs: the
  formalization states the bound on the pairs of clusters ([`Kane2017.astral_pairs`](../../Kane2017/Section1/Clusters.lean#L306)), not the algorithm
  or its running time.
- Claims cited for context: the NP-hardness of the weighted quartet consensus [ls], the statistical
  consistency of ASTRAL [mrbzsw].
- The analogies with the Kunze-Stein phenomenon and hypercontractivity (Remark 3), and the heuristic
  that four equality cases "seem to rule out any quick proof … using convexity-based methods" (l. 211).
- Remark 10: a suggestion and a report of a failed attempt, not a claim (Section 11).
- The figures.

## 10. The paper in the literature

Searched on 2026-12-06: the arXiv API; the works citing the paper in OpenAlex and Semantic Scholar;
Crossref (corrections); the journal's page; zbMATH (Zbl 1432.05114); Tao's blog post of 5 February 2017
and its comments; GitHub code search and web search for formalizations. Works were chosen by whether
they prove or claim something about the paper's results or questions.

### Before the paper

- ASTRAL (S. Mirarab et al., Bioinformatics 30 (2014) i541–i548; S. Mirarab, T. Warnow, Bioinformatics
  31 (2015) i44–i52) bounds its dynamic program by the trivial `O(|X|²)`; the paper improves the count
  to `|X|^{1.72598…}`.

### Concurrent work

- P. Ivanisvili, *Convolution estimates and number of disjoint partitions*, Electron. J. Combin.
  24(2) (2017), #P2.43, <https://doi.org/10.37236/7042>, arXiv:1705.08529 (May 2017). Theorem 1: for
  `n, m ≥ 1` and `f₁, …, f_n : {0,1}^m → ℝ`, `f₁ * ⋯ * f_n(1^m) ≤ ∏ ‖fⱼ‖_{p_n}`, `p_n = log_n(n^n/(n-1)^{n-1})`,
  with the best exponent, and the bound on partitions into `n - 1` parts. This is Remark 6, proved in
  full; the base case is argued "in dual coordinates", not by the convexity of the sketch. Remark 6
  appears in the paper's v2 after Ivanisvili's comment on Tao's blog, and thanks him for it.

### Since the paper

- J. de Dios Pont, R. Greenfeld, P. Ivanisvili, J. Madrid, *Additive energies on discrete cubes*,
  Discrete Analysis 2023:13, arXiv:2112.09352: two extensions of Theorem 7 to subsets of `{0,1}ⁿ`, each
  with Theorem 7 as the case `k = 2`: the `k`-higher energies, with exponent `log₂(2^k + 2)`, for every
  `k` (Theorem 1), and the `k`-additive energies, with exponent `log₂ C(2k, k)`, for `2 ≤ k ≤ 10`
  (Theorem 3). For the second they need an inequality of Lemma 8's kind, and show by a graph that the
  function it involves is no longer concave for `k = 7`.
- V. Kovač, *On binomial sums, additive energies, and lazy random walks*, J. Math. Anal. Appl. 528
  (2023) 127510, <https://doi.org/10.1016/j.jmaa.2023.127510>: that inequality for every `k`, so the
  bound on `k`-additive energies for every `k`; for `k = 2` the inequality is Lemma 8.
- X. Shao, *Additive energies of subsets of discrete cubes*, Proc. Roy. Soc. Edinburgh A 156,
  944–965 (published online 2024), <https://doi.org/10.1017/prm.2024.126>, arXiv:2407.06944: bounds on the
  best exponent `t_n` of the additive energy for subsets of `{0, …, n-1}^d`; Theorem 7 gives `t_2 = log₂ 6`.
- A. Beker, T. Crmarić, V. Kovač, *Sharp estimates for Gowers norms on discrete cubes*, Proc. Roy. Soc.
  Edinburgh A (2025), <https://doi.org/10.1017/prm.2025.10015>: a family of sharp bounds containing
  Theorem 7.
- D. Beltran, P. Ivanisvili, J. Madrid, L. Patil, *Optimal Young's convolution inequality and its
  reverse form on the hypercube*, arXiv:2507.06115 (preprint): `‖f * g‖_r ≤ ‖f‖_{p_r}‖g‖_{p_r}` on the
  cube with the best `p_r`, for every `r` (the case `r = 2` is Remark 9's bound), and the exact range of
  the unequal exponents at `r = 2`.
- T. Crmarić, V. Kovač, S. Shiraki, *Inequalities in Fourier analysis on binary cubes*,
  arXiv:2507.01359 (preprint): bounds on additive energies of real order `κ ≥ 1`, with Theorem 7 as the
  case `κ = 2`; partly computer-assisted.
- B. Bedert, T.-V. Nakajima, K. Okrasa, S. Živný, *Strong sparsification for 1-in-3-SAT via polynomial
  Freiman-Ruzsa*, arXiv:2507.17878 (from its third version, January 2026; an extended abstract of part
  of the work is in FOCS 2025): they use the bound on partitions into `n` parts of Kane and Tao and
  Ivanisvili (their Corollary 34) to sparsify 1-in-3-SAT, and show that the exponent it gives is
  optimal (Theorem 35).
- No erratum, and no answer to Remark 10's questions, was found.

### Formalizations

Kane and Tao's Theorems 1 and 2, inequality (4) (by an entropy argument) and the sharpness of
Theorem 1 (by binomial bounds) were formalized in lean4-astral-iii (at its commit `cbf7652b`), and Theorem 1
in lean4-tob-qmc (at its commit `16fd18e`, by an argument of its own), both of the collection; this formalization started from lean4-astral-iii's modules. No other
formalization was found.

## 11. What's next

### Open directions

- Remark 10's questions: a proof of Theorem 7 by compressions; a sharper bound on `E(A)` when `|A|` is
  not a power of two; a proof of Theorem 1 by compressions. None has an answer in the literature found.
- The bound of Theorem 1 for the families that ASTRAL builds (sides of gene trees), which have more
  structure than an arbitrary `X`; the exponent `3/p` is sharp only for arbitrary families.

### Simpler proofs

- The second critical point of (7) (TeX l. 269–277). At a critical point `(x, x, z)` with `u = x^{-p}`,
  the left side of (7) is `(3 - p) log(1 + u) - log(2u)` ([`Kane2017.Fp_crit_eq`](../../Kane2017/Section1/OneDimInterior.lean#L578)), which vanishes at
  `u = 2` and `u = 8` and increases for `u > 1/(2 - p)`. So the paper's six-digit evaluation can be
  replaced by one comparison: the second solution of (9) exceeds `8` because `1 + 4^{1/(p-1)} < 8`,
  that is `4^{1/(p-1)} = 6.54… < 7`. Checked on paper.
- Inequality (4) without critical points: [`Kane2017.inequality4_entropy`](../../Kane2017/Section1/OneDimEntropy.lean#L127) proves it by Gibbs' inequality
  and an entropy inequality on the simplex, with no numerical evaluation. Checked in Lean, outside the
  chain of the paper's proofs.
- The sharpness of Theorem 1 without Stirling: [`Kane2017.theorem1_sharp_elementary`](../../Kane2017/Section1/Sharpness.lean#L96) compares the counts
  by `C(3m, m) ≤ (27/4)^m` and `C(2m, m) ≥ 4^m/(2m + 1)`. Checked in Lean, outside the chain.
- The interior of (4) without the ε-regions: on the closed cube, `L` attains its maximum; at an
  interior maximum, `F = -p log L` (in the coordinates `x = ((1-a)/a)^{1/p}`) has a local minimum, so the
  point is critical. With the faces, this replaces the estimates near `(0, 1, 1)` and the continuity
  steps, for `k = 3` and for Remark 6. Checked on paper.

### The formalization

- [`Kane2017/Basic/Numerics.lean`](../../Kane2017/Basic/Numerics.lean) gives certified enclosures of logarithms of rationals by the series of
  `log((1+y)/(1-y))`, with `log 2` and `log 3` to `10^{-17}`; it would fit Mathlib next to
  `Real.log_two_near_10`.
- [`Kane2017/External/Young/`](../../Kane2017/External/Young) proves Young's inequality for the trilinear form with exponents `3/2` on
  any abelian group; Mathlib has no convolution form of Young's inequality, only the endpoint case
  `eNorm_convolution_le` and the inequality `ab ≤ aᵖ/p + b^q/q`.
- Ivanisvili's proof of Remark 6, and the generalizations of Theorem 7 and Lemma 8 above, are not
  formalized.
