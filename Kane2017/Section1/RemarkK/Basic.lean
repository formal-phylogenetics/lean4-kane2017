module

public import Kane2017.Section1.Clusters
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Kane, Tao 2017: Remark 6, partitions into more parts

Remark 6: for `k ≥ 3` and `p = p_k = log_k(k^k/(k-1)^{k-1})`,
`f₁ * ⋯ * f_k (1ⁿ) ≤ ‖f₁‖_{ℓᵖ} ⋯ ‖f_k‖_{ℓᵖ}`, and so
`|{(A₁, …, A_{k-1}, A) ∈ Xᵏ : A = A₁ ⊎ ⋯ ⊎ A_{k-1}}| ≤ |X|^{k/p}` (the paper prints `X × X × X`). The
paper sketches the proof: as for `k = 3`, by tensorization it reduces to the one-dimensional
inequality `∑ⱼ ((1 - aⱼ) ∏_{i ≠ j} aᵢ)^{1/p} ≤ 1`; the boundary cases by induction on `k`; inside, at a
critical point of `F(x) = ∑ f(xⱼ) - p log ∑ xⱼ`, `f(z) = log(1 + zᵖ)`, the coordinates take two values
`x` (`a` times) and `z` (`b` times), and `u = x^{-p}`, `v = z/x` solve `u = a - 1 + bv`,
`uv^{1-p} = a + (b-1)v`.

The sketch says that `v` is a convex function of `u`, with
`d²v/du² = ((p-1)/vᵖ)(dv/du)(2-p)u/((b-1)vᵖ + (p-1)u) > 0`. The formula is wrong for every `b`: the
second derivative is `(p-1)v((2-p)u - 2(b-1)vᵖ)/D³`, `D = (b-1)vᵖ + (p-1)u` (`uCurve_formula_false`
for `b = 1`), and its sign, the convexity of `v`, holds for `b = 1` and fails for `b ≥ 2`: for
`k = 4`, `a = b = 2`, `v` is not convex (`uCurve_not_concave`). The sketch also asks for `F ≥ 0` "for
`ε ≤ x₁, …, x_k ≤ 1 - ε`", the range of the variables `aⱼ` rather than of `xⱼ = ((1 - aⱼ)/aⱼ)^{1/p}`
(for `k = 3` the second critical point has `z = 2.48…`). The proof here keeps the sketch and adds one
step: at a minimum of `F` in the interior, the second-order condition along
`eᵢ - eⱼ` forbids two coordinates equal to a value where `f'' < 0`, that is above `(p-1)^{1/p}`; so
`b = 1` (`critK_one_large`), where the sketch is right.
-/

@[expose] public noncomputable section

namespace Kane2017

open Finset Real

/-- `p_k = log_k(k^k/(k-1)^{k-1})`. -/
def pK (k : ℕ) : ℝ := Kane2017Challenge.pK k

/-- `p_3 = p`. -/
theorem pK_three : pK 3 = p := by
  sorry

/-- `p_2 = 2`. -/
theorem pK_two : pK 2 = 2 := by
  sorry

/-- `p_k < p_{k-1}` for `k ≥ 3`: the exponent `1/p` grows with `k`, which the induction on `k` of the
boundary cases uses. -/
theorem pK_lt_pred {k : ℕ} (hk : 3 ≤ k) : pK k < pK (k - 1) := by
  sorry

/-- (`rem:k:p`) For `k ≥ 3`, `1 < p_k < 2` ("since `1 < p < 2`") and `p_k > k/(k-1)`. -/
theorem pK_bounds {k : ℕ} (hk : 3 ≤ k) : 1 < pK k ∧ pK k < 2 ∧ (k : ℝ) / (k - 1) < pK k := by
  sorry

open Classical in
/-- The `k`-fold convolution at `1` on `{0,1}^ι`, read as the subsets of `ι`: the sum over the tuples
of `k` pairwise disjoint subsets covering `ι`. -/
def convK {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (f : Fin k → Finset ι → ℝ) : ℝ :=
  ∑ x : Fin k → Finset ι,
    if Pairwise (Function.onFun Disjoint x) ∧ univ.sup x = univ then ∏ j, f j (x j) else 0

/-- The `k`-fold convolution estimate on the coordinates `ι`, with exponent `q`. -/
def ConvKEstimate (k : ℕ) (q : ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ f : Fin k → Finset ι → ℝ, convK f ≤ ∏ j, lpNorm q (f j)

/-- The left-hand side of the one-dimensional inequality for `k` functions:
`∑ⱼ ((1 - aⱼ) ∏_{i ≠ j} aᵢ)^{1/p_k}`. For `k = 3` it is the left-hand side of (4). -/
def lhsK (k : ℕ) (a : Fin k → ℝ) : ℝ :=
  ∑ j, ((1 - a j) * ∏ i ∈ univ.erase j, a i) ^ (1 / pK k)

/-- `f(z) = log(1 + z^{p_k})`. -/
def fKk (k : ℕ) (z : ℝ) : ℝ := log (1 + z ^ pK k)

/-- `F(x) = ∑ⱼ f(xⱼ) - p_k log ∑ⱼ xⱼ`. -/
def FK (k : ℕ) (x : Fin k → ℝ) : ℝ := ∑ j, fKk k (x j) - pK k * log (∑ j, x j)

/-- `φ(t) = t + t^{1-p_k}`. -/
def phiK (k : ℕ) (t : ℝ) : ℝ := t + t ^ (1 - pK k)

/-- A critical point of `F`: `xⱼ + xⱼ^{1-p} = x₁ + ⋯ + x_k` for every `j`. -/
def IsCritK (k : ℕ) (x : Fin k → ℝ) : Prop := ∀ j, phiK k (x j) = ∑ i, x i

/-- `u` as a function of `v` on the curve `uv^{1-p} = a + (b-1)v`: `u = (a + (b-1)v) v^{p-1}`. -/
def uCurve (k a b : ℕ) (v : ℝ) : ℝ := (a + (b - 1) * v) * v ^ (pK k - 1)

/-- `G(x) = F` on the curve where the `x`-coordinates are critical, `b = 1`:
`G(x) = (k-1) f(x) + f(z(x)) - p log((k-1)x + z(x))`, `z(x) = x^{1-p} - (k-2)x`. -/
def GK (k : ℕ) (x : ℝ) : ℝ :=
  (k - 1) * fKk k x + fKk k (x ^ (1 - pK k) - (k - 2) * x) -
    pK k * log ((k - 1) * x + (x ^ (1 - pK k) - (k - 2) * x))

end Kane2017
