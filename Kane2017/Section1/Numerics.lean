module

public import Kane2017.Section1.OneDimInterior

/-!
# Kane, Tao 2017: the numerical values of Section 1

Each value the paper gives with its first decimals, `d…`, is stated as `d ≤ v < d + 10^{-k}`, `k` the
number of decimals printed: `p = 1.73814…`, `3/p = 1.72598…`, the first critical point
`2^{-1/p} = 0.67113…`, the second solution of (9) `u = 10.70297…`, the second critical point
`(0.25568…, 0.25568…, 2.48086…)`, `f(x) = f(y) = 0.089321…`, `f(z) = 1.766695…`, and the value
`0.040307… > 0` of (7) there, on which the paper's proof of (4) rests.
-/

@[expose] public noncomputable section

namespace Kane2017

open Real

/-- `p = log₃(27/4) = 1.73814…` and `3/p = 1.72598…` (`p:value`). -/
theorem p_value : 1.73814 ≤ p ∧ p < 1.73815 ∧ 1.72598 ≤ 3 / p ∧ 3 / p < 1.72599 := by
  sorry

/-- The first critical point: `2^{-1/p} = 0.67113…` (`crit:first:value`). -/
theorem crit_first_value : 0.67113 ≤ (2 : ℝ) ^ (-(1 / p)) ∧ (2 : ℝ) ^ (-(1 / p)) < 0.67114 := by
  sorry

/-- The second solution of (9): `u = 10.70297…` (`up:value`). -/
theorem up_second_value {u : ℝ} (hu : 2 < u) (h : gU u = u) : 10.70297 ≤ u ∧ u < 10.70298 := by
  sorry

/-- **The second critical point** (`crit:second`): at a critical point `(x, x, z)` with `x ≠ z`,
`x = 0.25568…`, `z = 2.48086…`, `f(x) = 0.089321…`, `f(z) = 1.766695…`, and
`f(x) + f(y) + f(z) - p log(x + y + z) = 0.040307… > 0`. -/
theorem crit_second_values {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (hxz : x ≠ z) (h : IsCrit x x z) :
    (0.25568 ≤ x ∧ x < 0.25569) ∧ (2.48086 ≤ z ∧ z < 2.48087) ∧
      (0.089321 ≤ fK x ∧ fK x < 0.089322) ∧ (1.766695 ≤ fK z ∧ fK z < 1.766696) ∧
      (0.040307 ≤ Fp x x z ∧ Fp x x z < 0.040308) := by
  sorry

end Kane2017
