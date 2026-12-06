module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Certified rational bounds on logarithms

The series `log((1 + y)/(1 - y)) = 2 ∑ y^{2k+1}/(2k+1)` for `0 ≤ y < 1`: its partial sums are lower
bounds, and the tail after `n` terms is at most `2 y^{2n+1}/((2n+1)(1 - y²))`. With `y = 1/3` and
`y = 1/5` it gives `log 2` and `log(3/2)`, hence `log 3`, to `10⁻¹⁷`. The logarithm of a positive
rational `t` follows from a factorization `t = 2^a 3^b/(2^c 3^d) · (1 + y)/(1 - y)` with `y ≥ 0`
small (`log_mem_of_eq`); `norm_num` checks the factorization and evaluates the partial sum.

Bounds on real powers reduce to bounds on logarithms: for `x, y > 0`, `x ≤ y^z ↔ log x ≤ z log y`
(`Real.le_rpow_iff_log_le`).
-/

@[expose] public noncomputable section

namespace Kane2017.Num

open Real Finset

/-- The partial sum `2 ∑_{k < n} y^{2k+1}/(2k+1)` of the series of `log((1 + y)/(1 - y))`. -/
def atanhSum (y : ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, 2 * (1 / (2 * k + 1)) * y ^ (2 * k + 1)

/-- The bound `2 y^{2n+1}/((2n+1)(1 - y²))` on the tail of the series of `log((1 + y)/(1 - y))`
after `n` terms. -/
def atanhTail (y : ℝ) (n : ℕ) : ℝ := 2 * y ^ (2 * n + 1) / ((2 * n + 1) * (1 - y ^ 2))

/-- The partial sums of the series of `log((1 + y)/(1 - y))` are lower bounds, for `0 ≤ y < 1`. -/
theorem atanhSum_le_log {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (n : ℕ) :
    atanhSum y n ≤ log ((1 + y) / (1 - y)) := by
  rw [log_div (by linarith) (by linarith)]
  exact sum_le_hasSum (range n) (fun i _ => by positivity)
    (hasSum_log_sub_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, hy1⟩))

/-- The tail of the series of `log((1 + y)/(1 - y))` after `n` terms is at most
`2 y^{2n+1}/((2n+1)(1 - y²))`, for `0 ≤ y < 1`. -/
theorem log_le_atanhSum_add {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (n : ℕ) :
    log ((1 + y) / (1 - y)) ≤ atanhSum y n + atanhTail y n := by
  rw [log_div (by linarith) (by linarith)]
  have hs := hasSum_log_sub_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, hy1⟩)
  have htail := (hasSum_nat_add_iff' n).2 hs
  have hy2 : y ^ 2 < 1 := by nlinarith
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg y) hy2).mul_left
    (2 * (1 / (2 * (n : ℝ) + 1)) * y ^ (2 * n + 1))
  have hle := hasSum_le (fun k => ?_) htail hg
  · have h1 : 0 < 1 - y ^ 2 := by linarith
    have : atanhTail y n = 2 * (1 / (2 * (n : ℝ) + 1)) * y ^ (2 * n + 1) * (1 - y ^ 2)⁻¹ := by
      rw [atanhTail]; field_simp
    rw [this, atanhSum]
    linarith
  · show _ ≤ _
    have hpow : y ^ (2 * (k + n : ℕ) + 1) = y ^ (2 * n + 1) * (y ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [hpow]
    have h1 : 1 / (2 * ((k + n : ℕ) : ℝ) + 1) ≤ 1 / (2 * (n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have h2 : 0 ≤ y ^ (2 * n + 1) * (y ^ 2) ^ k := by positivity
    calc 2 * (1 / (2 * ((k + n : ℕ) : ℝ) + 1)) * (y ^ (2 * n + 1) * (y ^ 2) ^ k)
        ≤ 2 * (1 / (2 * (n : ℝ) + 1)) * (y ^ (2 * n + 1) * (y ^ 2) ^ k) := by gcongr
      _ = _ := by ring

/-- `log((1 + y)/(1 - y))` lies between the partial sum of its series and the partial sum plus the
bound on the tail, for `0 ≤ y < 1`. -/
theorem log_mem_atanh {y lo hi : ℝ} (n : ℕ) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hlo : lo ≤ atanhSum y n) (hhi : atanhSum y n + atanhTail y n ≤ hi) :
    lo ≤ log ((1 + y) / (1 - y)) ∧ log ((1 + y) / (1 - y)) ≤ hi :=
  ⟨hlo.trans (atanhSum_le_log hy0 hy1 n), (log_le_atanhSum_add hy0 hy1 n).trans hhi⟩

/-- `log 2 = 0.693147180559945309…`, from the series with `y = 1/3`. -/
theorem log_two_mem : (0.69314718055994530 : ℝ) ≤ log 2 ∧ log 2 ≤ 0.69314718055994532 := by
  have h := log_mem_atanh (y := 1 / 3) (lo := 0.69314718055994530) (hi := 0.69314718055994532) 17
    (by norm_num) (by norm_num) (by norm_num [atanhSum, Finset.sum_range_succ])
    (by norm_num [atanhSum, atanhTail, Finset.sum_range_succ])
  rwa [show ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 by norm_num] at h

/-- `log(3/2) = 0.405465108108164381…`, from the series with `y = 1/5`. -/
theorem log_three_halves_mem :
    (0.40546510810816438 : ℝ) ≤ log (3 / 2) ∧ log (3 / 2) ≤ 0.40546510810816439 := by
  have h := log_mem_atanh (y := 1 / 5) (lo := 0.40546510810816438) (hi := 0.40546510810816439) 13
    (by norm_num) (by norm_num) (by norm_num [atanhSum, Finset.sum_range_succ])
    (by norm_num [atanhSum, atanhTail, Finset.sum_range_succ])
  rwa [show ((1 : ℝ) + 1 / 5) / (1 - 1 / 5) = 3 / 2 by norm_num] at h

/-- `log 3 = log 2 + log(3/2) = 1.098612288668109691…`. -/
theorem log_three_mem : (1.09861228866810968 : ℝ) ≤ log 3 ∧ log 3 ≤ 1.09861228866810971 := by
  have h : log 3 = log 2 + log (3 / 2) := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 := log_two_mem
  have h3 := log_three_halves_mem
  constructor <;> linarith

/-- Bounds on `log t` from a factorization `t = 2^a 3^b/(2^c 3^d) · (1 + y)/(1 - y)` with
`0 ≤ y < 1`: the bounds on `log 2` and `log 3` and `n` terms of the series of
`log((1 + y)/(1 - y))`. -/
theorem log_mem_of_eq {t y lo hi : ℝ} (a b c d n : ℕ) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (ht : t = 2 ^ a * 3 ^ b / (2 ^ c * 3 ^ d) * ((1 + y) / (1 - y)))
    (hlo : lo ≤ a * 0.69314718055994530 + b * 1.09861228866810968 -
      (c * 0.69314718055994532 + d * 1.09861228866810971) + atanhSum y n)
    (hhi : a * 0.69314718055994532 + b * 1.09861228866810971 -
      (c * 0.69314718055994530 + d * 1.09861228866810968) + (atanhSum y n + atanhTail y n) ≤ hi) :
    lo ≤ log t ∧ log t ≤ hi := by
  have hy : 0 < (1 + y) / (1 - y) := div_pos (by linarith) (by linarith)
  have hlog : log t = a * log 2 + b * log 3 - (c * log 2 + d * log 3) +
      log ((1 + y) / (1 - y)) := by
    rw [ht, log_mul (by positivity) hy.ne', log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow, log_pow]
  have h1 := atanhSum_le_log hy0 hy1 n
  have h2 := log_le_atanhSum_add hy0 hy1 n
  obtain ⟨l2, u2⟩ := log_two_mem
  obtain ⟨l3, u3⟩ := log_three_mem
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  have hb : (0 : ℝ) ≤ b := b.cast_nonneg
  have hc : (0 : ℝ) ≤ c := c.cast_nonneg
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have e1 := mul_le_mul_of_nonneg_left l2 ha
  have e2 := mul_le_mul_of_nonneg_left u2 ha
  have e3 := mul_le_mul_of_nonneg_left l3 hb
  have e4 := mul_le_mul_of_nonneg_left u3 hb
  have e5 := mul_le_mul_of_nonneg_left l2 hc
  have e6 := mul_le_mul_of_nonneg_left u2 hc
  have e7 := mul_le_mul_of_nonneg_left l3 hd
  have e8 := mul_le_mul_of_nonneg_left u3 hd
  constructor <;> linarith

end Kane2017.Num
