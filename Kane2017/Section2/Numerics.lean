module

public import Kane2017.Section2.Elementary
public import Kane2017.Basic.Numerics
public import Mathlib.Analysis.Convex.Slope

/-!
# Kane, Tao 2017: the numerical values of Section 2

`p = log₂ 6 = 2.58496…`; at `x = 1`, the second derivatives `p(p-1) + p(p-2) = 5.60917…` and
`p(p-1)2^{p-2} = 6.14560…`; the second solution of (10), `x = 0.131657…`, where the two sides of
Lemma 8's one-variable form are `1.29634…` and `1.376738…` (rounded in the paper).

The values are certified evaluations, from `p = 1 + log 3/log 2`, `2^p = 6` and bounds on
logarithms of rationals (`Kane2017.Basic.Numerics`). With `t = x^{(p-2)/2}`, the left side of (10)
is `L(x) = x t² + 2t - 2xt` and the left side of Lemma 8's one-variable form is
`N(x) = x² t² + 4xt + 1`:

* the second solution `x₂` of (10) lies in `(0.1316574, 0.1316575)`: `L` is concave on `[0, 1]`,
  `L(1) = 1`, `L(0.1316574) < 1` and `L(0.1316575) > 1`, from bounds on `t` at both points;
* at `x₂`, `t` is the positive root of `x t² + 2(1 - x)t = 1`, which lies in
  `[0.5526552, 0.5526553]`, and `N(x₂) = 1 + x₂ + 2x₂(1 + x₂)t`;
* `(1 + x₂)^p` is bounded through `p log(1 + x₂)`.
-/

@[expose] public noncomputable section

namespace Kane2017

open Real

/-! ### Logarithms of rationals -/

/-- Bounds on `log 0.1316574`, from `0.1316574 = 1/2³ · (1 + y)/(1 - y)`,
`y = 33287/1283287`. -/
private lemma num_log_xlo :
    (-2.02755218497273095 : ℝ) ≤ log 0.1316574 ∧ log 0.1316574 ≤ -2.02755218497273088 :=
  Num.log_mem_of_eq 0 0 3 0 6 (y := 33287 / 1283287) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log 0.1316575`, from `0.1316575 = 1/2³ · (1 + y)/(1 - y)`,
`y = 2663/102663`. -/
private lemma num_log_xhi :
    (-2.02755142542589178 : ℝ) ≤ log 0.1316575 ∧ log 0.1316575 ≤ -2.02755142542589171 :=
  Num.log_mem_of_eq 0 0 3 0 6 (y := 2663 / 102663) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log 0.5526552`, from `0.5526552 = 1/2 · (1 + y)/(1 - y)`,
`y = 65819/1315819`. -/
private lemma num_log_T1 :
    (-0.59302098005926982 : ℝ) ≤ log 0.5526552 ∧ log 0.5526552 ≤ -0.59302098005926979 :=
  Num.log_mem_of_eq 0 0 1 0 7 (y := 65819 / 1315819) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log 0.5526553`, from `0.5526553 = 1/2 · (1 + y)/(1 - y)`,
`y = 526553/10526553`. -/
private lemma num_log_T2 :
    (-0.59302079911463933 : ℝ) ≤ log 0.5526553 ∧ log 0.5526553 ≤ -0.5930207991146393 :=
  Num.log_mem_of_eq 0 0 1 0 7 (y := 526553 / 10526553) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log (1 + 0.1316574)`, from `1 + 0.1316574 = 3²/2³ · (1 + y)/(1 - y)`,
`y = 33287/11283287`. -/
private lemma num_log_1xlo :
    (0.12368328379650524 : ℝ) ≤ log (1 + 0.1316574) ∧ log (1 + 0.1316574) ≤ 0.12368328379650537 :=
  Num.log_mem_of_eq 0 2 3 0 4 (y := 33287 / 11283287) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log (1 + 0.1316575)`, from `1 + 0.1316575 = 3²/2³ · (1 + y)/(1 - y)`,
`y = 2663/902663`. -/
private lemma num_log_1xhi :
    (0.12368337216246792 : ℝ) ≤ log (1 + 0.1316575) ∧ log (1 + 0.1316575) ≤ 0.12368337216246805 :=
  Num.log_mem_of_eq 0 2 3 0 4 (y := 2663 / 902663) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log 1.3767375`, from `1.3767375 = 2²/3 · (1 + y)/(1 - y)`,
`y = 10417/650417`. -/
private lemma num_log_D1 :
    (0.31971656976568617 : ℝ) ≤ log 1.3767375 ∧ log 1.3767375 ≤ 0.31971656976568625 :=
  Num.log_mem_of_eq 2 0 0 1 5 (y := 10417 / 650417) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-- Bounds on `log 1.3767385`, from `1.3767385 = 2²/3 · (1 + y)/(1 - y)`,
`y = 260431/16260431`. -/
private lemma num_log_D2 :
    (0.31971729612030121 : ℝ) ≤ log 1.3767385 ∧ log 1.3767385 ≤ 0.31971729612030129 :=
  Num.log_mem_of_eq 2 0 0 1 5 (y := 260431 / 16260431) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])
    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])

/-! ### The exponent -/

/-- `p = log₂ 6 = 2.584962500721156…`, from `p log 2 = log 2 + log 3`. -/
private lemma num_pE_mem : (2.584962500721156 : ℝ) ≤ pE ∧ pE ≤ 2.584962500721157 := by
  have h6 : log (6 : ℝ) = log 2 + log 3 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  obtain ⟨l2, u2⟩ := Num.log_two_mem
  obtain ⟨l3, u3⟩ := Num.log_three_mem
  have hpE : pE = log 6 / log 2 := rfl
  rw [hpE, le_div_iff₀ hl2, div_le_iff₀ hl2, h6]
  constructor <;> linarith

/-- `log₂ 6 = 2.58496…` (`energy:p`). -/
theorem pE_value : 2.58496 ≤ pE ∧ pE < 2.58497 := by
  obtain ⟨h1, h2⟩ := num_pE_mem
  exact ⟨by linarith, by linarith⟩

/-- (`elem:one:values`) `p(p-1) + p(p-2) = 5.60917…` and `p(p-1)2^{p-2} = 6.14560…`. -/
theorem elem_at_one_values :
    (5.60917 ≤ pE * (pE - 1) + pE * (pE - 2) ∧ pE * (pE - 1) + pE * (pE - 2) < 5.60918) ∧
      (6.14560 ≤ pE * (pE - 1) * 2 ^ (pE - 2) ∧ pE * (pE - 1) * 2 ^ (pE - 2) < 6.14561) := by
  obtain ⟨h1, h2⟩ := num_pE_mem
  have h22 : (2 : ℝ) ^ (pE - 2) = 3 / 2 := by
    rw [rpow_sub (by norm_num), two_rpow_pE, rpow_two]; norm_num
  rw [h22]
  have hsq1 : (2.584962500721156 : ℝ) ^ 2 ≤ pE ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have hsq2 : pE ^ 2 ≤ (2.584962500721157 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-! ### The second solution of (10) -/

/-- With `t = x^{(p-2)/2}`, the left side of (10) is `x t² + 2t - 2xt`. -/
private lemma num_elemL_eq {x : ℝ} (hx : 0 < x) :
    elemL x = x * (x ^ ((pE - 2) / 2)) ^ 2 + 2 * x ^ ((pE - 2) / 2) -
      2 * (x * x ^ ((pE - 2) / 2)) := by
  rw [elemL, show pE - 1 = 1 + (pE - 2) / 2 * 2 by ring, rpow_add hx, rpow_one,
    rpow_mul hx.le, rpow_two, show pE / 2 = 1 + (pE - 2) / 2 by ring, rpow_add hx, rpow_one]

/-- With `t = x^{(p-2)/2}`, the left side of Lemma 8's one-variable form is `x² t² + 4xt + 1`. -/
private lemma num_elemN_eq {x : ℝ} (hx : 0 < x) :
    elemN x = x ^ 2 * (x ^ ((pE - 2) / 2)) ^ 2 + 4 * (x * x ^ ((pE - 2) / 2)) + 1 := by
  have e1 : x ^ pE = x ^ 2 * (x ^ ((pE - 2) / 2)) ^ 2 := by
    conv_lhs => rw [show pE = 2 + (pE - 2) / 2 * 2 by ring]
    rw [rpow_add hx, rpow_mul hx.le, rpow_two, rpow_two]
  have e2 : x ^ (pE / 2) = x * x ^ ((pE - 2) / 2) := by
    rw [show pE / 2 = 1 + (pE - 2) / 2 by ring, rpow_add hx, rpow_one]
  rw [elemN, e1, e2]

/-- `L(0.1316574) < 1`: `t = 0.1316574^{(p-2)/2} ≤ 0.5526552`. -/
private lemma num_elemL_lo : elemL 0.1316574 < 1 := by
  obtain ⟨hp1, -⟩ := num_pE_mem
  have hx : (0 : ℝ) < 0.1316574 := by norm_num
  rw [num_elemL_eq hx]
  have ht0 : 0 ≤ (0.1316574 : ℝ) ^ ((pE - 2) / 2) := rpow_nonneg hx.le _
  have ht : (0.1316574 : ℝ) ^ ((pE - 2) / 2) ≤ 0.5526552 := by
    rw [rpow_le_iff_le_log hx (by norm_num)]
    obtain ⟨-, hX⟩ := num_log_xlo
    obtain ⟨hT, -⟩ := num_log_T1
    have := mul_le_mul_of_nonneg_left hX (show 0 ≤ (pE - 2) / 2 by linarith)
    linarith
  have hsq := pow_le_pow_left₀ ht0 ht 2
  linarith

/-- `L(0.1316575) > 1`: `t = 0.1316575^{(p-2)/2} ≥ 0.5526553`. -/
private lemma num_elemL_hi : 1 < elemL 0.1316575 := by
  obtain ⟨hp1, hp2⟩ := num_pE_mem
  have hx : (0 : ℝ) < 0.1316575 := by norm_num
  rw [num_elemL_eq hx]
  have ht : (0.5526553 : ℝ) ≤ (0.1316575 : ℝ) ^ ((pE - 2) / 2) := by
    rw [le_rpow_iff_log_le (by norm_num) hx]
    obtain ⟨hX, -⟩ := num_log_xhi
    obtain ⟨-, hT⟩ := num_log_T2
    have hp : 0 ≤ (pE - 2) / 2 := by linarith
    have := mul_le_mul_of_nonneg_left hX hp
    linarith
  have hsq := pow_le_pow_left₀ (by norm_num) ht 2
  linarith

/-- The second solution of (10) lies in `(0.1316574, 0.1316575)`: `L` is concave on `[0, 1]`,
`L(1) = 1`, `L(0.1316574) < 1 < L(0.1316575)`. -/
private lemma num_elem_root_mem {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (h : elemL x = 1) :
    0.1316574 < x ∧ x < 0.1316575 := by
  have hconc : ConcaveOn ℝ (Set.Icc 0 1) elemL := elemL_strictConcaveOn.concaveOn
  have h1 : elemL 1 = 1 := elem_roots.2.1
  have hlo := num_elemL_lo
  have hhi := num_elemL_hi
  constructor
  · refine lt_of_not_ge fun hc => ?_
    rcases hc.lt_or_eq with hc | hc
    · have key := ConcaveOn.slope_anti_adjacent hconc (x := x) (y := 0.1316574) (z := 0.1316575)
        ⟨hx.le, hx1.le⟩ ⟨by norm_num, by norm_num⟩ hc (by norm_num)
      rw [h] at key
      have e1 : 0 < (elemL 0.1316575 - elemL 0.1316574) / (0.1316575 - 0.1316574) :=
        div_pos (by linarith) (by norm_num)
      have e2 : (elemL 0.1316574 - 1) / (0.1316574 - x) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
    · rw [hc] at h; linarith
  · refine lt_of_not_ge fun hc => ?_
    rcases hc.lt_or_eq with hc | hc
    · have key := ConcaveOn.slope_anti_adjacent hconc (x := 0.1316575) (y := x) (z := 1)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ hc hx1
      rw [h, h1, sub_self, zero_div] at key
      have e2 : (1 - elemL 0.1316575) / (x - 0.1316575) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
    · rw [← hc] at h; linarith

/-- (`elem:value`) The second solution of (10) is `x = 0.131657…`, where the two sides of the inequality
are `1.29634…` and `1.376738…` (both rounded in the paper: `1.2963389…`, `1.3767377…`). -/
theorem elem_root_values {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (h : elemL x = 1) :
    (0.131657 ≤ x ∧ x < 0.131658) ∧ |elemN x - 1.29634| < 0.000005 ∧
      |(1 + x) ^ pE - 1.376738| < 0.0000005 := by
  obtain ⟨hxlo, hxhi⟩ := num_elem_root_mem hx hx1 h
  obtain ⟨hp1, hp2⟩ := num_pE_mem
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · -- `t = x^{(p-2)/2}` solves `x t² + 2(1 - x)t = 1`
    have hL := num_elemL_eq hx
    rw [h] at hL
    rw [num_elemN_eq hx]
    set t := x ^ ((pE - 2) / 2)
    have ht0 : 0 < t := rpow_pos_of_pos hx _
    have htlo : 0.5526552 ≤ t := by
      refine le_of_not_gt fun hc => ?_
      have hpos : 0 < (0.5526552 - t) * (x * (0.5526552 + t) + 2 * (1 - x)) :=
        mul_pos (by linarith) (by nlinarith)
      nlinarith
    have hthi : t ≤ 0.5526553 := by
      refine le_of_not_gt fun hc => ?_
      have hpos : 0 < (t - 0.5526553) * (x * (t + 0.5526553) + 2 * (1 - x)) :=
        mul_pos (by linarith) (by nlinarith)
      nlinarith
    -- `N(x) = 1 + x + 2x(1 + x)t`
    have hN : x ^ 2 * t ^ 2 + 4 * (x * t) + 1 = 1 + x + 2 * (x * (1 + x) * t) := by
      linear_combination x * hL.symm
    rw [hN, abs_sub_lt_iff]
    have e1 : (0.1316574 : ℝ) * (1 + 0.1316574) * 0.5526552 ≤ x * (1 + x) * t :=
      mul_le_mul (mul_le_mul hxlo.le (by linarith) (by norm_num) hx.le) htlo (by norm_num)
        (by positivity)
    have e2 : x * (1 + x) * t ≤ (0.1316575 : ℝ) * (1 + 0.1316575) * 0.5526553 :=
      mul_le_mul (mul_le_mul hxhi.le (by linarith) (by positivity) (by norm_num)) hthi
        ht0.le (by norm_num)
    constructor <;> linarith
  · -- `(1 + x)^p` through `p log(1 + x)`
    have hx0 : 0 < 1 + x := by linarith
    rw [abs_sub_lt_iff]
    constructor
    · have : (1 + x) ^ pE < 1.3767385 := by
        rw [rpow_lt_iff_lt_log hx0 (by norm_num)]
        obtain ⟨-, h1⟩ := num_log_1xhi
        obtain ⟨h2, -⟩ := num_log_D2
        have e1 : log (1 + x) ≤ log (1 + 0.1316575) := log_le_log hx0 (by linarith)
        have e0 : 0 ≤ log (1 + x) := log_nonneg (by linarith)
        have := mul_le_mul hp2 e1 e0 (by linarith)
        linarith
      linarith
    · have : 1.3767375 < (1 + x) ^ pE := by
        rw [lt_rpow_iff_log_lt (by norm_num) hx0]
        obtain ⟨h1, -⟩ := num_log_1xlo
        obtain ⟨-, h2⟩ := num_log_D1
        have e1 : log (1 + 0.1316574) ≤ log (1 + x) := log_le_log (by norm_num) (by linarith)
        have := mul_le_mul hp1 (h1.trans e1) (by norm_num) (by linarith)
        linarith
      linarith

end Kane2017
