module

public import Kane2017.Section1.Numerics

/-!
# Kane, Tao 2017: inequality (4), by the paper's argument

Inequality (4): for `0 ≤ a, b, c ≤ 1`,
`(ab(1 - c))^{1/p} + (bc(1 - a))^{1/p} + (ca(1 - b))^{1/p} ≤ 1`, `p = log₃(27/4)`. The paper's proof:
outside `[ε, 1 - ε]³` by the faces and continuity (`Kane2017.Section1.OneDimBoundary`); inside, as
inequality (7) on the box (6), by compactness at the critical points (8), two of whose coordinates
agree, `x = y`; there `u = x^{-p}` solves (9), whose solutions `u = 2` and `u = 10.70297…` give the
critical points `(0.67113…, 0.67113…, 0.67113…)`, where (7) vanishes, and
`(0.25568…, 0.25568…, 2.48086…)`, where it is `0.040307… > 0`
(`Kane2017.Section1.OneDimInterior`, `Kane2017.Section1.Numerics`).
-/

@[expose] public noncomputable section

namespace Kane2017

open Real

/-- **(7) at the critical points** (`fpx:crit`, `crit:values`): `F ≥ 0` at every critical point of
`(0, ∞)³`; two of its coordinates agree (`phi_two_of_three`), and by symmetry `x = y`. -/
theorem Fp_nonneg_of_crit {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : IsCrit x y z) :
    0 ≤ Fp x y z := by
  sorry

/-- **Inequality (4)** (`abc`). For `0 ≤ a, b, c ≤ 1`,
`(ab(1 - c))^{1/p} + (bc(1 - a))^{1/p} + (ca(1 - b))^{1/p} ≤ 1`. -/
theorem inequality4 {a b c : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hc : 0 ≤ c)
    (hc1 : c ≤ 1) :
    (a * b * (1 - c)) ^ (1 / p) + (b * c * (1 - a)) ^ (1 / p) + (c * a * (1 - b)) ^ (1 / p) ≤ 1 := by
  sorry

/-- **Equality in (4)** (`abc:eq`) at `(0, 1, 1)`, `(1, 0, 1)`, `(1, 1, 0)` and `(2/3, 2/3, 2/3)`.
The paper lists `(0, 1, 1)` twice; the third point is `(1, 1, 0)`. -/
theorem inequality4_eq : lhs 0 1 1 = 1 ∧ lhs 1 0 1 = 1 ∧ lhs 1 1 0 = 1 ∧ lhs (2 / 3) (2 / 3) (2 / 3) = 1 := by
  sorry

/-- Equality at `(2/3, 2/3, 2/3)`. -/
theorem inequality4_eq_two_thirds : 3 * ((2 / 3 : ℝ) * (2 / 3) * (1 - 2 / 3)) ^ (1 / p) = 1 := by
  have h : (2 / 3 : ℝ) * (2 / 3) * (1 - 2 / 3) = ((3 : ℝ) ^ p)⁻¹ := by
    rw [three_rpow_p]; norm_num
  rw [h, inv_rpow (by positivity), ← rpow_mul (by norm_num), mul_one_div_cancel p_pos.ne',
    rpow_one]
  norm_num

/-- **The exponent of the inequality is the best** (`abc:sharp`, after
inequality (4): "the final case `(a,b,c) = (2/3,2/3,2/3)` also reveals that the inequality fails if `p`
is replaced by any quantity larger than `log₃(27/4)`"). -/
theorem inequality4_sharp {q : ℝ} (hq : p < q) :
    1 < 3 * ((2 / 3 : ℝ) * (2 / 3) * (1 - 2 / 3)) ^ (1 / q) := by
  have hp0 := p_pos
  -- `x ↦ (4/27)^x` decreases, and `1/q < 1/p`
  have hlt : ((2 / 3 : ℝ) * (2 / 3) * (1 - 2 / 3)) ^ (1 / p) <
      ((2 / 3 : ℝ) * (2 / 3) * (1 - 2 / 3)) ^ (1 / q) :=
    rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num)
      (one_div_lt_one_div_of_lt hp0 hq)
  linarith [inequality4_eq_two_thirds]

end Kane2017
