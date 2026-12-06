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

/-- (`rem:k:tensor`) Proposition 5 for `k` functions: the estimate for `ι` and for `κ` gives it for
`ι ⊕ κ`. -/
theorem convKEstimate_sum {k : ℕ} {q : ℝ} (hq : 0 < q) {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hι : ConvKEstimate k q ι) (hκ : ConvKEstimate k q κ) :
    ConvKEstimate k q (ι ⊕ κ) := by
  sorry

/-- The left-hand side of the one-dimensional inequality for `k` functions:
`∑ⱼ ((1 - aⱼ) ∏_{i ≠ j} aᵢ)^{1/p_k}`. For `k = 3` it is the left-hand side of (4). -/
def lhsK (k : ℕ) (a : Fin k → ℝ) : ℝ :=
  ∑ j, ((1 - a j) * ∏ i ∈ univ.erase j, a i) ^ (1 / pK k)

/-- (`rem:k:n1`) The case `n = 1`: normalizing the norms, the estimate for one coordinate is the
one-dimensional inequality. -/
theorem convKEstimate_unit_of {k : ℕ} (hk : 2 ≤ k)
    (h : ∀ a : Fin k → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) → lhsK k a ≤ 1) : ConvKEstimate k (pK k) Unit := by
  sorry

/-- (`rem:k:boundary`) The boundary cases by induction on `k`: if some `aⱼ` is `0` or `1`, the
inequality for `k - 1` (whose exponent `1/p_{k-1}` is smaller) gives it for `k`. -/
theorem lhsK_boundary {k : ℕ} (hk : 3 ≤ k)
    (ih : ∀ a : Fin (k - 1) → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) → lhsK (k - 1) a ≤ 1)
    (a : Fin k → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hj : ∃ j, a j = 0 ∨ a j = 1) : lhsK k a ≤ 1 := by
  sorry

/-- `f(z) = log(1 + z^{p_k})`. -/
def fKk (k : ℕ) (z : ℝ) : ℝ := log (1 + z ^ pK k)

/-- `F(x) = ∑ⱼ f(xⱼ) - p_k log ∑ⱼ xⱼ`. -/
def FK (k : ℕ) (x : Fin k → ℝ) : ℝ := ∑ j, fKk k (x j) - pK k * log (∑ j, x j)

/-- `φ(t) = t + t^{1-p_k}`. -/
def phiK (k : ℕ) (t : ℝ) : ℝ := t + t ^ (1 - pK k)

/-- A critical point of `F`: `xⱼ + xⱼ^{1-p} = x₁ + ⋯ + x_k` for every `j`. -/
def IsCritK (k : ℕ) (x : Fin k → ℝ) : Prop := ∀ j, phiK k (x j) = ∑ i, x i

/-- (`rem:k:rewrite`) Inside `(0, 1)ᵏ`, the one-dimensional inequality is `F ≥ 0` at
`xⱼ = ((1 - aⱼ)/aⱼ)^{1/p}`. -/
theorem lhsK_le_one_iff {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℝ) (ha : ∀ j, 0 < a j ∧ a j < 1) :
    lhsK k a ≤ 1 ↔ 0 ≤ FK k fun j => ((1 - a j) / a j) ^ (1 / pK k) := by
  sorry

/-- (`rem:k:crit`) At a local minimum of `F` in `(0, ∞)ᵏ`, the point is critical. -/
theorem isCritK_of_isLocalMin {k : ℕ} (hk : 2 ≤ k) (x : Fin k → ℝ) (hx : ∀ j, 0 < x j)
    (h : IsLocalMin (FK k) x) : IsCritK k x := by
  sorry

/-- (`rem:k:twovalues`) At a critical point the coordinates take at most two values ("as before"):
`φ` decreases then increases. -/
theorem isCritK_two_values {k : ℕ} (hk : 3 ≤ k) (x : Fin k → ℝ) (hx : ∀ j, 0 < x j)
    (h : IsCritK k x) : ∃ s t : ℝ, ∀ j, x j = s ∨ x j = t := by
  sorry

/-- (`rem:k:system`) With `a` coordinates `x` and `b` coordinates `z`, `u = x^{-p}` and `v = z/x` solve
`u = a - 1 + bv` and `uv^{1-p} = a + (b-1)v`. -/
theorem critK_system {k a b : ℕ} {x z : ℝ} (hx : 0 < x) (hz : 0 < z)
    (h₁ : phiK k x = a * x + b * z) (h₂ : phiK k z = a * x + b * z) :
    x ^ (-pK k) = a - 1 + b * (z / x) ∧
      x ^ (-pK k) * (z / x) ^ (1 - pK k) = a + (b - 1) * (z / x) := by
  sorry

/-- `u` as a function of `v` on the curve `uv^{1-p} = a + (b-1)v`: `u = (a + (b-1)v) v^{p-1}`. -/
def uCurve (k a b : ℕ) (v : ℝ) : ℝ := (a + (b - 1) * v) * v ^ (pK k - 1)

/-- (`rem:k:dvdu`) For `a, b ≥ 1`, `u` increases with `v`, so the curve is the graph of a function
`v(u)`, and `dv/du = v/((b-1)vᵖ + (p-1)u) > 0`. -/
theorem uCurve_deriv {k a b : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) {v : ℝ} (hv : 0 < v) :
    StrictMonoOn (uCurve k a b) (Set.Ioi 0) ∧
      ∃ u', HasDerivAt (uCurve k a b) u' v ∧ 0 < u' ∧
        1 / u' = v / ((b - 1) * v ^ pK k + (pK k - 1) * uCurve k a b v) := by
  sorry

/-- (`rem:k:d2vdu2`) The convexity of `v(u)` for `b = 1`: `u(v) = a v^{p-1}` is strictly concave, so
its inverse `v(u)` is convex, as the sketch says. -/
theorem uCurve_concave_one {k a : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a) :
    StrictConcaveOn ℝ (Set.Ioi 0) (uCurve k a 1) := by
  sorry

/-- The second derivative of `u(v)`: `u''(v) = (p-1) v^{p-3} (a(p-2) + (b-1)p v)`; then
`d²v/du² = -u''(v)/u'(v)³ = (p-1)v((2-p)u - 2(b-1)vᵖ)/D³`, `D = (b-1)vᵖ + (p-1)u`. -/
theorem uCurve_second_deriv {k a b : ℕ} {v : ℝ} (hv : 0 < v) :
    HasDerivAt (deriv (uCurve k a b))
      ((pK k - 1) * v ^ (pK k - 3) * (a * (pK k - 2) + (b - 1) * pK k * v)) v := by
  sorry

/-- **The sketch's formula is wrong** (`rem:k:d2vdu2:formula`), already for `b = 1`: at `k = 3`,
`a = 2`, `b = 1`, `v = 2`, `-u''(v)/u'(v)³` differs from the sketch's
`((p-1)/vᵖ)(dv/du)(2-p)u/((b-1)vᵖ + (p-1)u)` with `dv/du = 1/u'(v)`. -/
theorem uCurve_formula_false :
    -((pK 3 - 1) * (2 : ℝ) ^ (pK 3 - 3) * (2 * (pK 3 - 2))) /
        ((2 : ℝ) * (pK 3 - 1) * (2 : ℝ) ^ (pK 3 - 2)) ^ 3 ≠
      (pK 3 - 1) / (2 : ℝ) ^ pK 3 * (1 / ((2 : ℝ) * (pK 3 - 1) * (2 : ℝ) ^ (pK 3 - 2))) *
        ((2 - pK 3) * uCurve 3 2 1 2 / ((pK 3 - 1) * uCurve 3 2 1 2)) := by
  sorry

/-- **The step of the sketch that fails** (`rem:k:d2vdu2:false`): for `k = 4` and `a = b = 2`, `u(v)` is not
concave on `(0, ∞)`, so `v(u)` is not convex: the sign of `d²v/du²` is that of
`(2-p)u - 2(b-1)vᵖ`, negative for `v > 1/2` here. -/
theorem uCurve_not_concave : ¬ ConcaveOn ℝ (Set.Ioi 0) (uCurve 4 2 2) := by
  sorry

/-- **The second-order condition**, a step that the proof adds to the sketch: at a local minimum of `F` in `(0, ∞)ᵏ`, a
value above `(p-1)^{1/p}`, where `f'' < 0`, is taken by one coordinate at most; so at a minimum with
two values, `b = 1`. -/
theorem critK_one_large {k : ℕ} (hk : 3 ≤ k) (x : Fin k → ℝ) (hx : ∀ j, 0 < x j)
    (h : IsLocalMin (FK k) x) {i j : Fin k} (hij : i ≠ j) (hi : (pK k - 1) ^ (1 / pK k) < x i) :
    x j ≠ x i := by
  sorry

/-- (`rem:k:two`) For `b = 1`, `a = k - 1`: the system has at most two solutions `(u, v)`, one of them
`u = k - 1`, `v = 1`, since `v(u) = (u/(k-1))^{1/(p-1)}` is convex. -/
theorem system_one_roots {k : ℕ} (hk : 3 ≤ k) :
    ∃ u₁, ∀ u v : ℝ, 0 < u → 0 < v → u = k - 2 + v → u * v ^ (1 - pK k) = k - 1 →
      (u = k - 1 ∧ v = 1) ∨ u = u₁ := by
  sorry

/-- (`rem:k:zero`) At `x = z = (k-1)^{-1/p}` the point is critical and `F` vanishes, by the definition
of `p_k`. -/
theorem FK_symm {k : ℕ} (hk : 3 ≤ k) :
    IsCritK k (fun _ => ((k : ℝ) - 1) ^ (-(1 / pK k))) ∧
      FK k (fun _ => ((k : ℝ) - 1) ^ (-(1 / pK k))) = 0 := by
  sorry

/-- `G(x) = F` on the curve where the `x`-coordinates are critical, `b = 1`:
`G(x) = (k-1) f(x) + f(z(x)) - p log((k-1)x + z(x))`, `z(x) = x^{1-p} - (k-2)x`. -/
def GK (k : ℕ) (x : ℝ) : ℝ :=
  (k - 1) * fKk k x + fKk k (x ^ (1 - pK k) - (k - 2) * x) -
    pK k * log ((k - 1) * x + (x ^ (1 - pK k) - (k - 2) * x))

/-- (`rem:k:localmin`) `f''((k-1)^{-1/p}) > 0`, which follows from `p > k/(k-1)`, and the symmetric
critical point is a strict local minimum of `G`. -/
theorem GK_localMin {k : ℕ} (hk : 3 ≤ k) :
    (∃ f₂, HasDerivAt (deriv (fKk k)) f₂ (((k : ℝ) - 1) ^ (-(1 / pK k))) ∧ 0 < f₂) ∧
      ∀ᶠ x in nhdsWithin (((k : ℝ) - 1) ^ (-(1 / pK k))) {(((k : ℝ) - 1) ^ (-(1 / pK k)))}ᶜ,
        GK k (((k : ℝ) - 1) ^ (-(1 / pK k))) < GK k x := by
  sorry

/-- (`rem:k:pos`) `F > 0` at the other critical point with `b = 1`: otherwise `G`, which has a strict
local minimum `0` at the symmetric point, would have a third critical point between them. -/
theorem FK_pos_other {k : ℕ} (hk : 3 ≤ k) (x : Fin k → ℝ) (hx : ∀ j, 0 < x j) (hc : IsCritK k x)
    (s t : ℝ) (hst : s ≠ t) (j₀ : Fin k) (hj₀ : x j₀ = t) (hs : ∀ j, j ≠ j₀ → x j = s) :
    0 < FK k x := by
  sorry

/-- **The one-dimensional inequality for `k` functions** (`rem:k:onedim`): for `k ≥ 2` and
`a ∈ [0, 1]ᵏ`, `∑ⱼ ((1 - aⱼ) ∏_{i ≠ j} aᵢ)^{1/p_k} ≤ 1`. -/
theorem inequalityK {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) :
    lhsK k a ≤ 1 := by
  sorry

/-- **Remark 6**, the convolution bound (`rem:k`), in the paper's terms. -/
theorem remark6_conv {k n : ℕ} (hk : 3 ≤ k) (f : Fin k → Kane2017Challenge.Cube n → ℝ) :
    Kane2017Challenge.convK f (Kane2017Challenge.ones n) ≤
      ∏ j, Kane2017Challenge.lpNorm (pK k) (f j) := by
  sorry

/-- **Remark 6**, the partitions into `k - 1` parts (`rem:k:sets`): for `k ≥ 3` and a finite
collection `X` of sets, `|{(A₁, …, A_{k-1}, A) ∈ Xᵏ : A = A₁ ⊎ ⋯ ⊎ A_{k-1}}| ≤ |X|^{k/p_k}`. -/
theorem remark6_sets {α : Type*} {k : ℕ} (hk : 3 ≤ k) (X : Finset (Set α)) :
    (#(Kane2017Challenge.partitionTuples k X) : ℝ) ≤ (#X : ℝ) ^ ((k : ℝ) / pK k) := by
  sorry

end Kane2017
