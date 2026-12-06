module

public import Kane2017.Section1.Defs

/-!
# Kane, Tao 2017: the exponent `p = log₃(27/4)`

The identities and bounds on `p` that the proofs use: `3ᵖ = 27/4`, `3/2 < p < 2`,
`(p - 1) log 3 = 2 log(3/2)`.
-/

@[expose] public noncomputable section

namespace Kane2017

open Real

/-- `p = log(27/4) / log 3`. -/
theorem p_eq : p = log (27 / 4) / log 3 := rfl

/-- `log 3 > 0`. -/
theorem log_three_pos : 0 < log 3 := log_pos (by norm_num)

/-- `p log 3 = log(27/4)`. -/
theorem p_mul_log_three : p * log 3 = log (27 / 4) := by
  rw [p_eq, div_mul_cancel₀ _ log_three_pos.ne']

/-- `3^p = 27/4`. -/
theorem three_rpow_p : (3 : ℝ) ^ p = 27 / 4 :=
  rpow_logb (by norm_num) (by norm_num) (by norm_num)

/-- `p < 2`, as `27/4 < 9`. -/
theorem p_lt_two : p < 2 := by
  have h : log (27 / 4) < log 9 := log_lt_log (by norm_num) (by norm_num)
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow, ← p_mul_log_three] at h
  push_cast at h
  nlinarith [log_three_pos]

/-- `p > 3/2`, as `(27/4)² > 27`. -/
theorem three_halves_lt_p : 3 / 2 < p := by
  have h : log ((3 : ℝ) ^ 3) < log ((27 / 4) ^ 2) := log_lt_log (by norm_num) (by norm_num)
  rw [log_pow, log_pow, ← p_mul_log_three] at h
  push_cast at h
  nlinarith [log_three_pos]

/-- `p > 0`. -/
theorem p_pos : 0 < p := by linarith [three_halves_lt_p]

/-- `(p - 1) log 3 = 2 log(3/2)`, as `(27/4)/3 = (3/2)²`. -/
theorem p_sub_one_mul_log : (p - 1) * log 3 = 2 * log (3 / 2) := by
  rw [sub_mul, p_mul_log_three, one_mul, ← log_div (by norm_num) (by norm_num),
    show (27 / 4 / 3 : ℝ) = (3 / 2) ^ 2 by norm_num, log_pow]
  push_cast; ring


end Kane2017
