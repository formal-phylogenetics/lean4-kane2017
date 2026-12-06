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
  -- at a critical point `(a, a, b)`: the two critical points with `x = y` (`crit_xx`)
  have hxx : ∀ a b : ℝ, 0 < a → 0 < b → IsCrit a a b → 0 ≤ Fp a a b := by
    intro a b ha hb hc
    obtain ⟨u₂, hu₂, -, hiff⟩ := crit_xx
    rcases (hiff a b ha hb).1 hc with ⟨ha', hb'⟩ | ⟨ha', -⟩
    · -- the first critical point, where (7) vanishes
      rw [ha', hb', crit_first.2]
    · -- the second critical point, where (7) is `0.040307… > 0`; there `a ≠ b`, since at a
      -- critical point `(a, a, a)`, `a^{1-p} = a + a`, so `a^{-p} = 2`, while `a^{-p} = u₂ > 2`
      have hab : a ≠ b := by
        intro hab
        obtain ⟨e1, -, -, -, -⟩ := up_of_crit ha hb hc
        rw [← hab, sub_eq_add_neg, rpow_add ha, rpow_one] at e1
        have h2 : a ^ (-p) = 2 := mul_left_cancel₀ ha.ne' (by rw [e1]; ring)
        have hu : a ^ (-p) = u₂ := by
          rw [ha', ← rpow_mul (by linarith), show -(1 / p) * -p = 1 by field_simp [p_pos.ne'],
            rpow_one]
        linarith
      exact le_trans (by norm_num) (crit_second_values ha hb hab hc).2.2.2.2.1
  -- two of the coordinates agree (`phi_two_of_three`), and `F` and (8) are symmetric
  obtain ⟨h1, h2, h3⟩ := h
  rcases phi_two_of_three hx hy hz (h1.trans h2.symm) (h2.trans h3.symm) with hxy | hyz | hxz
  · subst hxy
    exact hxx x z hx hz ⟨h1, h2, h3⟩
  · subst hyz
    have hF : Fp x y y = Fp y y x := by unfold Fp; ring_nf
    rw [hF]
    exact hxx y x hy hx ⟨by rw [h2]; ring, by rw [h2]; ring, by rw [h1]; ring⟩
  · subst hxz
    have hF : Fp x y x = Fp x x y := by unfold Fp; ring_nf
    rw [hF]
    exact hxx x y hx hy ⟨by rw [h1]; ring, by rw [h1]; ring, by rw [h2]; ring⟩

/-- **Inequality (4)** (`abc`). For `0 ≤ a, b, c ≤ 1`,
`(ab(1 - c))^{1/p} + (bc(1 - a))^{1/p} + (ca(1 - b))^{1/p} ≤ 1`. -/
theorem inequality4 {a b c : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hc : 0 ≤ c)
    (hc1 : c ≤ 1) :
    (a * b * (1 - c)) ^ (1 / p) + (b * c * (1 - a)) ^ (1 / p) + (c * a * (1 - b)) ^ (1 / p) ≤ 1 := by
  -- outside `[ε, 1 - ε]³`, by the faces and continuity
  obtain ⟨ε, hε, hε2, hout⟩ := outside
  show lhs a b c ≤ 1
  by_cases hin : a < ε ∨ 1 - ε < a ∨ b < ε ∨ 1 - ε < b ∨ c < ε ∨ 1 - ε < c
  · exact hout a b c ha ha1 hb hb1 hc hc1 hin
  simp only [not_or, not_lt] at hin
  obtain ⟨ha2, ha3, hb2, hb3, hc2, hc3⟩ := hin
  -- inside: (4) is (7) at `(x, y, z)`, a point of the box (6)
  rw [rewrite_F (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)]
  have hε1 : 0 < 1 - ε := by linarith
  have hr0 : 0 < ε / (1 - ε) := div_pos hε hε1
  have hr1 : ε / (1 - ε) < 1 := by rw [div_lt_one hε1]; linarith
  have hR1 : 1 < (1 - ε) / ε := by rw [lt_div_iff₀ hε]; linarith
  have hpp : 1 / p < p := by rw [div_lt_iff₀ p_pos]; nlinarith [three_halves_lt_p]
  have hlo : 0 < (ε / (1 - ε)) ^ p := rpow_pos_of_pos hr0 p
  obtain ⟨hxa1, hxa2⟩ := xOf_mem_six hε hε2 ha2 ha3
  obtain ⟨hxb1, hxb2⟩ := xOf_mem_six hε hε2 hb2 hb3
  obtain ⟨hxc1, hxc2⟩ := xOf_mem_six hε hε2 hc2 hc3
  -- the image of `[ε, 1 - ε]`, `[(ε/(1-ε))^{1/p}, ((1-ε)/ε)^{1/p}]`, misses the faces of (6)
  have hlo' : (ε / (1 - ε)) ^ p < (ε / (1 - ε)) ^ (1 / p) :=
    rpow_lt_rpow_of_exponent_gt hr0 hr1 hpp
  have hhi' : ((1 - ε) / ε) ^ (1 / p) < ((1 - ε) / ε) ^ p := rpow_lt_rpow_of_exponent_lt hR1 hpp
  refine nonneg_of_crit hlo (hxa1.trans hxa2) ?_ ?_ _ _ _ ⟨hxa1, hxa2⟩ ⟨hxb1, hxb2⟩ ⟨hxc1, hxc2⟩
  · -- on the boundary of (6): the corresponding point of `(0, 1)³` has a coordinate outside
    -- `[ε, 1 - ε]`, where (4) is known
    intro x y z hx hy hz hbd
    obtain ⟨ha0', ha1', hxa'⟩ := xOf_surj (hlo.trans_le hx.1)
    obtain ⟨hb0', hb1', hyb'⟩ := xOf_surj (hlo.trans_le hy.1)
    obtain ⟨hc0', hc1', hzc'⟩ := xOf_surj (hlo.trans_le hz.1)
    have hout' : 1 / (1 + x ^ p) < ε ∨ 1 - ε < 1 / (1 + x ^ p) ∨ 1 / (1 + y ^ p) < ε ∨
        1 - ε < 1 / (1 + y ^ p) ∨ 1 / (1 + z ^ p) < ε ∨ 1 - ε < 1 / (1 + z ^ p) := by
      by_contra hcon
      simp only [not_or, not_lt] at hcon
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hcon
      have mx := xOf_mem hε hε2 g1 g2
      have my := xOf_mem hε hε2 g3 g4
      have mz := xOf_mem hε hε2 g5 g6
      rw [hxa'] at mx
      rw [hyb'] at my
      rw [hzc'] at mz
      rcases hbd with h | h | h | h | h | h <;>
        linarith [mx.1, mx.2, my.1, my.2, mz.1, mz.2]
    have := hout _ _ _ ha0'.le ha1'.le hb0'.le hb1'.le hc0'.le hc1'.le hout'
    rwa [rewrite_F ha0' ha1' hb0' hb1' hc0' hc1', hxa', hyb', hzc'] at this
  · -- at the critical points inside (6)
    intro x y z hx hy hz hc
    exact Fp_nonneg_of_crit (hlo.trans hx.1) (hlo.trans hy.1) (hlo.trans hz.1) hc

/-- Equality at `(2/3, 2/3, 2/3)`. -/
theorem inequality4_eq_two_thirds : 3 * ((2 / 3 : ℝ) * (2 / 3) * (1 - 2 / 3)) ^ (1 / p) = 1 := by
  have h : (2 / 3 : ℝ) * (2 / 3) * (1 - 2 / 3) = ((3 : ℝ) ^ p)⁻¹ := by
    rw [three_rpow_p]; norm_num
  rw [h, inv_rpow (by positivity), ← rpow_mul (by norm_num), mul_one_div_cancel p_pos.ne',
    rpow_one]
  norm_num

/-- **Equality in (4)** (`abc:eq`) at `(0, 1, 1)`, `(1, 0, 1)`, `(1, 1, 0)` and `(2/3, 2/3, 2/3)`.
The paper lists `(0, 1, 1)` twice; the third point is `(1, 1, 0)`. -/
theorem inequality4_eq : lhs 0 1 1 = 1 ∧ lhs 1 0 1 = 1 ∧ lhs 1 1 0 = 1 ∧ lhs (2 / 3) (2 / 3) (2 / 3) = 1 := by
  have hp : p⁻¹ ≠ 0 := inv_ne_zero p_pos.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lhs; simp [zero_rpow hp]
  · unfold lhs; simp [zero_rpow hp]
  · unfold lhs; simp [zero_rpow hp]
  · unfold lhs; linear_combination inequality4_eq_two_thirds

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
