module

public import Kane2017.Section1.OneDimInterior
public import Kane2017.Basic.Numerics
public import Mathlib.Analysis.Convex.Slope

/-!
# Kane, Tao 2017: the numerical values of Section 1

Each value the paper gives with its first decimals, `d…`, is stated as `d ≤ v < d + 10^{-k}`, `k` the
number of decimals printed: `p = 1.73814…`, `3/p = 1.72598…`, the first critical point
`2^{-1/p} = 0.67113…`, the second solution of (9) `u = 10.70297…`, the second critical point
`(0.25568…, 0.25568…, 2.48086…)`, `f(x) = f(y) = 0.089321…`, `f(z) = 1.766695…`, and the value
`0.040307… > 0` of (7) there, on which the paper's proof of (4) rests.

The values are certified evaluations. Each claim is reduced to inequalities between logarithms of
rationals (`x ≤ y^z ↔ log x ≤ z log y`), and these are bounded by the series of
`log((1 + y)/(1 - y))` (`Kane2017.Basic.Numerics`). With `p = 3 - 2 log 2/log 3`:

* the second solution `u₂` of (9) lies in `[10.70297, 10.7029705]`: with
  `g(u) = 1 + (u/2)^{1/(p-1)}`, `g(u) - u` is convex and vanishes at `2`, and it is negative at
  `10.70297` and positive at `10.7029705`;
* at a critical point `(x, x, z)` with `x ≠ z`, `u = x^{-p}` solves (9) and `u ≠ 2`, so `u = u₂`;
  then `log x = -(log u)/p`, `z = x(u - 1)`, `f(x) = log(1 + 1/u)`, `f(z) = log((u + 1)/2)` and
  `F(x, x, z) = (3 - p) log(1 + u) - log(2u)`, each bounded from the bounds on `u`.
-/

@[expose] public noncomputable section

namespace Kane2017

open Real

/-! ### Logarithms of rationals -/

/-- Bounds on `log 0.67113`, from `0.67113 = 2/3 · (1 + y)/(1 - y)`,
`y = 1339/401339`. -/
private lemma num_log_c1 :
    (-0.39879242009021425 : ℝ) ≤ log 0.67113 ∧ log 0.67113 ≤ -0.39879242009021419 :=
  Num.log_mem_of_eq 1 0 0 1 4 (y := 1339 / 401339) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log 0.67114`, from `0.67114 = 2/3 · (1 + y)/(1 - y)`,
`y = 671/200671`. -/
private lemma num_log_c2 :
    (-0.39877751995834781 : ℝ) ≤ log 0.67114 ∧ log 0.67114 ≤ -0.39877751995834775 :=
  Num.log_mem_of_eq 1 0 0 1 4 (y := 671 / 200671) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log (10.70297 / 2)`, from `10.70297 / 2 = 2⁴/3 · (1 + y)/(1 - y)`,
`y = 10891/6410891`. -/
private lemma num_log_ah :
    (1.67737409248592166 : ℝ) ≤ log (10.70297 / 2) ∧ log (10.70297 / 2) ≤ 1.67737409248592178 :=
  Num.log_mem_of_eq 4 0 0 1 3 (y := 10891 / 6410891) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log (10.70297 - 1)`, from `10.70297 - 1 = 3² · (1 + y)/(1 - y)`,
`y = 70297/1870297`. -/
private lemma num_log_am1 :
    (2.27243202421111276 : ℝ) ≤ log (10.70297 - 1) ∧ log (10.70297 - 1) ≤ 2.27243202421111283 :=
  Num.log_mem_of_eq 0 2 0 0 6 (y := 70297 / 1870297) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log (10.7029705 / 2)`, from `10.7029705 / 2 = 2⁴/3 · (1 + y)/(1 - y)`,
`y = 217823/128217823`. -/
private lemma num_log_bh :
    (1.67737413920192557 : ℝ) ≤ log (10.7029705 / 2) ∧ log (10.7029705 / 2) ≤ 1.67737413920192569 :=
  Num.log_mem_of_eq 4 0 0 1 3 (y := 217823 / 128217823) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log (10.7029705 - 1)`, from `10.7029705 - 1 = 3² · (1 + y)/(1 - y)`,
`y = 468647/12468647`. -/
private lemma num_log_bm1 :
    (2.27243207574172525 : ℝ) ≤ log (10.7029705 - 1) ∧ log (10.7029705 - 1) ≤ 2.27243207574172532 :=
  Num.log_mem_of_eq 0 2 0 0 6 (y := 468647 / 12468647) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log 10.70297`, from `10.70297 = 2⁵/3 · (1 + y)/(1 - y)`,
`y = 10891/6410891`. -/
private lemma num_log_a :
    (2.37052127304586696 : ℝ) ≤ log 10.70297 ∧ log 10.70297 ≤ 2.3705212730458671 :=
  Num.log_mem_of_eq 5 0 0 1 3 (y := 10891 / 6410891) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log 10.7029705`, from `10.7029705 = 2⁵/3 · (1 + y)/(1 - y)`,
`y = 217823/128217823`. -/
private lemma num_log_b :
    (2.37052131976187087 : ℝ) ≤ log 10.7029705 ∧ log 10.7029705 ≤ 2.37052131976187101 :=
  Num.log_mem_of_eq 5 0 0 1 3 (y := 217823 / 128217823) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log 0.2556806`, from `0.2556806 = 1/2² · (1 + y)/(1 - y)`,
`y = 28403/2528403`. -/
private lemma num_log_xlo :
    (-1.3638262697236265 : ℝ) ≤ log 0.2556806 ∧ log 0.2556806 ≤ -1.36382626972362645 :=
  Num.log_mem_of_eq 0 0 2 0 5 (y := 28403 / 2528403) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log 0.2556807`, from `0.2556807 = 1/2² · (1 + y)/(1 - y)`,
`y = 56807/5056807`. -/
private lemma num_log_xhi :
    (-1.36382587861072843 : ℝ) ≤ log 0.2556807 ∧ log 0.2556807 ≤ -1.36382587861072838 :=
  Num.log_mem_of_eq 0 0 2 0 5 (y := 56807 / 5056807) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log (1 + 10.70297⁻¹)`, from `1 + 10.70297⁻¹ = 1 · (1 + y)/(1 - y)`,
`y = 50000/1120297`. -/
private lemma num_log_ia :
    (0.08932138269820603 : ℝ) ≤ log (1 + 10.70297⁻¹) ∧ log (1 + 10.70297⁻¹) ≤ 0.08932138269820604 :=
  Num.log_mem_of_eq 0 0 0 0 7 (y := 50000 / 1120297) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log (1 + 10.7029705⁻¹)`, from `1 + 10.7029705⁻¹ = 1 · (1 + y)/(1 - y)`,
`y = 1000000/22405941`. -/
private lemma num_log_ib :
    (0.08932137870639858 : ℝ) ≤ log (1 + 10.7029705⁻¹) ∧
      log (1 + 10.7029705⁻¹) ≤ 0.08932137870639859 :=
  Num.log_mem_of_eq 0 0 0 0 7 (y := 1000000 / 22405941) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log (1 + (10.70297 - 1) / 2)`, from
`1 + (10.70297 - 1) / 2 = 3⁶/2⁷ · (1 + y)/(1 - y)`, `y = 6941/513191`. -/
private lemma num_log_za :
    (1.76669547518412762 : ℝ) ≤ log (1 + (10.70297 - 1) / 2) ∧
      log (1 + (10.70297 - 1) / 2) ≤ 1.76669547518412795 :=
  Num.log_mem_of_eq 0 6 7 0 5 (y := 6941 / 513191) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log (1 + (10.7029705 - 1) / 2)`, from
`1 + (10.7029705 - 1) / 2 = 3⁶/2⁷ · (1 + y)/(1 - y)`, `y = 624691/46187191`. -/
private lemma num_log_zb :
    (1.76669551790832407 : ℝ) ≤ log (1 + (10.7029705 - 1) / 2) ∧
      log (1 + (10.7029705 - 1) / 2) ≤ 1.7666955179083244 :=
  Num.log_mem_of_eq 0 6 7 0 5 (y := 624691 / 46187191) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log (1 + 10.70297)`, from `1 + 10.70297 = 3⁶/2⁶ · (1 + y)/(1 - y)`,
`y = 6941/513191`. -/
private lemma num_log_1a :
    (2.45984265574407294 : ℝ) ≤ log (1 + 10.70297) ∧ log (1 + 10.70297) ≤ 2.45984265574407325 :=
  Num.log_mem_of_eq 0 6 6 0 5 (y := 6941 / 513191) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log (1 + 10.7029705)`, from `1 + 10.7029705 = 3⁶/2⁶ · (1 + y)/(1 - y)`,
`y = 624691/46187191`. -/
private lemma num_log_1b :
    (2.45984269846826939 : ℝ) ≤ log (1 + 10.7029705) ∧ log (1 + 10.7029705) ≤ 2.4598426984682697 :=
  Num.log_mem_of_eq 0 6 6 0 5 (y := 624691 / 46187191) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log (2 * 10.70297)`, from `2 * 10.70297 = 2⁶/3 · (1 + y)/(1 - y)`,
`y = 10891/6410891`. -/
private lemma num_log_2a :
    (3.06366845360581226 : ℝ) ≤ log (2 * 10.70297) ∧ log (2 * 10.70297) ≤ 3.06366845360581242 :=
  Num.log_mem_of_eq 6 0 0 1 3 (y := 10891 / 6410891) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log (2 * 10.7029705)`, from `2 * 10.7029705 = 2⁶/3 · (1 + y)/(1 - y)`,
`y = 217823/128217823`. -/
private lemma num_log_2b :
    (3.06366850032181617 : ℝ) ≤ log (2 * 10.7029705) ∧ log (2 * 10.7029705) ≤ 3.06366850032181633 :=
  Num.log_mem_of_eq 6 0 0 1 3 (y := 217823 / 128217823) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-! ### The exponent -/

/-- `p = 1.738140492857085…`, from `p log 3 = 3 log 3 - 2 log 2`. -/
private lemma num_p_mem : (1.738140492857085 : ℝ) ≤ p ∧ p ≤ 1.738140492857086 := by
  have h27 : log (27 / 4 : ℝ) = 3 * log 3 - 2 * log 2 := by
    rw [log_div (by norm_num) (by norm_num), show (27 : ℝ) = 3 ^ 3 by norm_num,
      show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, log_pow]
    push_cast; ring
  obtain ⟨l2, u2⟩ := Num.log_two_mem
  obtain ⟨l3, u3⟩ := Num.log_three_mem
  rw [p_eq, le_div_iff₀ log_three_pos, div_le_iff₀ log_three_pos, h27]
  constructor <;> linarith

/-- `p = log₃(27/4) = 1.73814…` and `3/p = 1.72598…` (`p:value`). -/
theorem p_value : 1.73814 ≤ p ∧ p < 1.73815 ∧ 1.72598 ≤ 3 / p ∧ 3 / p < 1.72599 := by
  obtain ⟨h1, h2⟩ := num_p_mem
  have hp : 0 < p := p_pos
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

/-- The first critical point: `2^{-1/p} = 0.67113…` (`crit:first:value`). -/
theorem crit_first_value : 0.67113 ≤ (2 : ℝ) ^ (-(1 / p)) ∧ (2 : ℝ) ^ (-(1 / p)) < 0.67114 := by
  obtain ⟨hp1, hp2⟩ := num_p_mem
  have hp : 0 < p := p_pos
  obtain ⟨l2, u2⟩ := Num.log_two_mem
  obtain ⟨-, hc1⟩ := num_log_c1
  obtain ⟨lc2, -⟩ := num_log_c2
  have e : -(1 / p) * log 2 = -log 2 / p := by ring
  constructor
  · rw [le_rpow_iff_log_le (by norm_num) (by norm_num), e, le_div_iff₀ hp]
    have := mul_le_mul_of_nonneg_right hc1 hp.le
    linarith
  · rw [rpow_lt_iff_lt_log (by norm_num) (by norm_num), e, div_lt_iff₀ hp]
    have := mul_le_mul_of_nonneg_right lc2 hp.le
    linarith

/-! ### The second solution of (9) -/

/-- `g(10.70297) < 10.70297`: `log(10.70297/2) < (p - 1) log(9.70297)`. -/
private lemma num_gU_lt : gU 10.70297 < 10.70297 := by
  obtain ⟨hp1, -⟩ := num_p_mem
  obtain ⟨-, h1⟩ := num_log_ah
  obtain ⟨h2, -⟩ := num_log_am1
  have hp : 0 < p - 1 := by linarith
  have : (10.70297 / 2 : ℝ) ^ (1 / (p - 1)) < 10.70297 - 1 := by
    rw [rpow_lt_iff_lt_log (by norm_num) (by norm_num),
      show 1 / (p - 1) * log (10.70297 / 2) = log (10.70297 / 2) / (p - 1) by ring,
      div_lt_iff₀ hp]
    have := mul_le_mul_of_nonneg_right h2 hp.le
    linarith
  rw [gU]; linarith

/-- `g(10.7029705) > 10.7029705`: `(p - 1) log(9.7029705) < log(10.7029705/2)`. -/
private lemma num_gU_gt : 10.7029705 < gU 10.7029705 := by
  obtain ⟨-, hp2⟩ := num_p_mem
  obtain ⟨h1, -⟩ := num_log_bh
  obtain ⟨-, h2⟩ := num_log_bm1
  have hp : 0 < p - 1 := by linarith [three_halves_lt_p]
  have : 10.7029705 - 1 < (10.7029705 / 2 : ℝ) ^ (1 / (p - 1)) := by
    rw [lt_rpow_iff_log_lt (by norm_num) (by norm_num),
      show 1 / (p - 1) * log (10.7029705 / 2) = log (10.7029705 / 2) / (p - 1) by ring,
      lt_div_iff₀ hp]
    have h0 : 0 ≤ log (10.7029705 - 1 : ℝ) := log_nonneg (by norm_num)
    have := mul_le_mul_of_nonneg_left (show p - 1 ≤ 1.738140492857086 - 1 by linarith) h0
    linarith
  rw [gU]; linarith

/-- The solutions of (9) other than `2` lie in `[10.70297, 10.7029705]`: `g - id` is convex on
`[0, ∞)`, vanishes at `2`, and is negative at `10.70297` and positive at `10.7029705`. -/
private lemma num_up_mem {u : ℝ} (hu : 2 < u) (h : gU u = u) : 10.70297 ≤ u ∧ u ≤ 10.7029705 := by
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun v => gU v - v) :=
    gU_convexOn.sub (concaveOn_id (convex_Ici 0))
  have h2 : gU 2 = 2 := gU_two_zero.1
  have ha := num_gU_lt
  have hb := num_gU_gt
  constructor
  · refine le_of_not_gt fun hlt => ?_
    have key := ConvexOn.slope_mono_adjacent hconv (x := 2) (y := u) (z := 10.70297)
      (by norm_num) (by norm_num) hu hlt
    simp only [h, h2, sub_self, zero_div] at key
    have : (gU 10.70297 - 10.70297 - 0) / (10.70297 - u) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  · refine le_of_not_gt fun hlt => ?_
    have key := ConvexOn.slope_mono_adjacent hconv (x := 10.70297) (y := 10.7029705) (z := u)
      (by norm_num) (by simp only [Set.mem_Ici]; linarith) (by norm_num) hlt
    simp only [h, sub_self] at key
    have e1 : 0 < (gU 10.7029705 - 10.7029705 - (gU 10.70297 - 10.70297)) /
        (10.7029705 - 10.70297) := div_pos (by linarith) (by norm_num)
    have e2 : (0 - (gU 10.7029705 - 10.7029705)) / (u - 10.7029705) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith

/-- The second solution of (9): `u = 10.70297…` (`up:value`). -/
theorem up_second_value {u : ℝ} (hu : 2 < u) (h : gU u = u) : 10.70297 ≤ u ∧ u < 10.70298 := by
  obtain ⟨h1, h2⟩ := num_up_mem hu h
  exact ⟨h1, by linarith⟩

/-! ### The second critical point -/

/-- **The second critical point** (`crit:second`): at a critical point `(x, x, z)` with `x ≠ z`,
`x = 0.25568…`, `z = 2.48086…`, `f(x) = 0.089321…`, `f(z) = 1.766695…`, and
`f(x) + f(y) + f(z) - p log(x + y + z) = 0.040307… > 0`. -/
theorem crit_second_values {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (hxz : x ≠ z) (h : IsCrit x x z) :
    (0.25568 ≤ x ∧ x < 0.25569) ∧ (2.48086 ≤ z ∧ z < 2.48087) ∧
      (0.089321 ≤ fK x ∧ fK x < 0.089322) ∧ (1.766695 ≤ fK z ∧ fK z < 1.766696) ∧
      (0.040307 ≤ Fp x x z ∧ Fp x x z < 0.040308) := by
  obtain ⟨h1, h2, -, -, hg⟩ := up_of_crit hx hz h
  have hFp := Fp_crit_eq hx hz h
  obtain ⟨hp1, hp2⟩ := num_p_mem
  have hp : 0 < p := p_pos
  set u := x ^ (-p) with hu_def
  have hu0 : 0 < u := rpow_pos_of_pos hx _
  -- `z = x(u - 1)`, from `x^{1-p} = x + z`
  have hxu : x ^ (1 - p) = x * u := by rw [sub_eq_add_neg, rpow_add hx, rpow_one]
  have hz_eq : z = x * (u - 1) := by rw [mul_sub, mul_one, ← hxu, h1]; ring
  -- `u` is the second solution of (9)
  have hu2 : 2 < u := by
    obtain ⟨u₂, hu₂, -, huniq⟩ := up_roots
    rcases huniq u hu0.le hg with h' | h'
    · exact absurd (by rw [hz_eq, h']; ring) hxz
    · rw [h']; exact hu₂
  obtain ⟨ha, hb⟩ := num_up_mem hu2 hg
  have hlog : log u = -p * log x := log_rpow hx _
  -- the bounds on `x`
  have hx1 : (0.2556806 : ℝ) ≤ x := by
    rw [← log_le_log_iff (by norm_num) hx]
    obtain ⟨-, hX⟩ := num_log_xlo
    obtain ⟨-, hB⟩ := num_log_b
    have hlu : log u ≤ log 10.7029705 := log_le_log hu0 hb
    refine le_of_not_gt fun hcon => ?_
    have e1 := mul_lt_mul_of_pos_left hcon hp
    have e2 := mul_le_mul_of_nonneg_left hX hp.le
    linarith
  have hx2 : x ≤ 0.2556807 := by
    rw [← log_le_log_iff hx (by norm_num)]
    obtain ⟨hX, -⟩ := num_log_xhi
    obtain ⟨hA, -⟩ := num_log_a
    have hlu : log 10.70297 ≤ log u := log_le_log (by norm_num) ha
    refine le_of_not_gt fun hcon => ?_
    have e1 := mul_lt_mul_of_pos_left hcon hp
    have e2 := mul_le_mul_of_nonneg_left hX hp.le
    linarith
  -- `f(x) = log(1 + 1/u)` and `f(z) = log(1 + (u - 1)/2)`
  have hfx : fK x = log (1 + u⁻¹) := by rw [fK, hu_def, rpow_neg hx.le, inv_inv]
  have hzp : z ^ p = (u - 1) / 2 := by
    rw [show p = 1 - (1 - p) by ring, rpow_sub hz, rpow_one, h2, hz_eq]
    field_simp
  have hfz : fK z = log (1 + (u - 1) / 2) := by rw [fK, hzp]
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : (0.2556806 : ℝ) * (10.70297 - 1) ≤ x * (u - 1) :=
      mul_le_mul hx1 (by linarith) (by norm_num) hx.le
    rw [hz_eq]; linarith
  · have : x * (u - 1) ≤ (0.2556807 : ℝ) * (10.7029705 - 1) :=
      mul_le_mul hx2 (by linarith) (by linarith) (by norm_num)
    rw [hz_eq]; linarith
  · obtain ⟨h, -⟩ := num_log_ib
    have : log (1 + 10.7029705⁻¹) ≤ log (1 + u⁻¹) :=
      log_le_log (by norm_num) (by linarith [inv_anti₀ hu0 hb])
    rw [hfx]; linarith
  · obtain ⟨-, h⟩ := num_log_ia
    have : log (1 + u⁻¹) ≤ log (1 + 10.70297⁻¹) :=
      log_le_log (by positivity) (by linarith [inv_anti₀ (by norm_num) ha])
    rw [hfx]; linarith
  · obtain ⟨h, -⟩ := num_log_za
    have : log (1 + (10.70297 - 1) / 2) ≤ log (1 + (u - 1) / 2) :=
      log_le_log (by norm_num) (by linarith)
    rw [hfz]; linarith
  · obtain ⟨-, h⟩ := num_log_zb
    have : log (1 + (u - 1) / 2) ≤ log (1 + (10.7029705 - 1) / 2) :=
      log_le_log (by linarith) (by linarith)
    rw [hfz]; linarith
  · obtain ⟨h1a, -⟩ := num_log_1a
    obtain ⟨-, h2b⟩ := num_log_2b
    have e1 : log (1 + 10.70297) ≤ log (1 + u) := log_le_log (by norm_num) (by linarith)
    have e2 : log (2 * u) ≤ log (2 * 10.7029705) := log_le_log (by linarith) (by linarith)
    have e3 : (3 - 1.738140492857086) * 2.45984265574407294 ≤ (3 - p) * log (1 + u) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    rw [hFp]; linarith
  · obtain ⟨-, h1b⟩ := num_log_1b
    obtain ⟨h2a, -⟩ := num_log_2a
    have e1 : log (1 + u) ≤ log (1 + 10.7029705) := log_le_log (by linarith) (by linarith)
    have e2 : log (2 * 10.70297) ≤ log (2 * u) := log_le_log (by norm_num) (by linarith)
    have e0 : 0 ≤ log (1 + u) := log_nonneg (by linarith)
    have e3 : (3 - p) * log (1 + u) ≤ (3 - 1.738140492857085) * log (1 + 10.7029705) :=
      mul_le_mul (by linarith) e1 e0 (by norm_num)
    rw [hFp]; linarith

end Kane2017
