module

public import Kane2017.Section1.RemarkK.Basic

/-!
# Kane, Tao 2017: Remark 6, the one-dimensional inequality for `k` functions

`∑ⱼ ((1 - aⱼ) ∏_{i ≠ j} aᵢ)^{1/p_k} ≤ 1` on `[0, 1]ᵏ`, by the sketch of Remark 6 and the step it needs
(`Kane2017.Section1.RemarkK.Basic`).
-/

@[expose] public noncomputable section

namespace Kane2017

open Finset Real

/-- (`rem:k:boundary`) The boundary cases by induction on `k`: if some `aⱼ` is `0` or `1`, the
inequality for `k - 1` (whose exponent `1/p_{k-1}` is smaller) gives it for `k`. -/
theorem lhsK_boundary {k : ℕ} (hk : 3 ≤ k)
    (ih : ∀ a : Fin (k - 1) → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) → lhsK (k - 1) a ≤ 1)
    (a : Fin k → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hj : ∃ j, a j = 0 ∨ a j = 1) : lhsK k a ≤ 1 := by
  sorry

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

end Kane2017
