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
(for `k = 3` the second critical point has `z = 2.48…`). The error matters only for the splits with `a, b ≥ 2`, which exist for `k ≥ 4`: a split with `a = 1`
is a split with `b = 1` after exchanging `x` and `z`. The proof here keeps the sketch and adds one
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
  unfold pK Kane2017Challenge.pK p
  norm_num

/-- `p_2 = 2`. -/
theorem pK_two : pK 2 = 2 := by
  unfold pK Kane2017Challenge.pK
  norm_num
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]

/-- The definition of `p_k`: `p_k log k = k log k - (k - 1) log(k - 1)`. -/
theorem rk_pK_mul_log {k : ℕ} (hk : 2 ≤ k) :
    pK k * log k = k * log k - ((k : ℝ) - 1) * log ((k : ℝ) - 1) := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hlog : 0 < log (k : ℝ) := log_pos hk1
  unfold pK Kane2017Challenge.pK
  rw [Real.logb, div_mul_cancel₀ _ hlog.ne', log_div (by positivity) (by positivity), log_pow,
    log_pow]
  push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
  ring

/-- `2/(2t+1) ≤ log((t+1)/t) ≤ 2/(2t+1) + 1/(2t(t+1)(2t+1))` for `t > 0`: the first terms of the
series of `log((1 + x)/(1 - x))` at `x = 1/(2t+1)`. -/
private lemma rk_log_succ_div {t : ℝ} (ht : 0 < t) :
    2 / (2 * t + 1) ≤ log ((t + 1) / t) ∧
      log ((t + 1) / t) ≤ 2 / (2 * t + 1) + 1 / (2 * t * (t + 1) * (2 * t + 1)) := by
  have hx0 : (0 : ℝ) ≤ 1 / (2 * t + 1) := by positivity
  have hx1 : 1 / (2 * t + 1) < (1 : ℝ) := by rw [div_lt_one (by positivity)]; linarith
  have hq : (1 + 1 / (2 * t + 1)) / (1 - 1 / (2 * t + 1)) = (t + 1) / t := by
    field_simp; ring
  have h1 := Real.sum_range_le_log_div hx0 hx1 1
  have h2 := Real.log_div_le_sum_range_add hx0 hx1 1
  rw [hq] at h1 h2
  simp only [Finset.sum_range_one] at h1 h2
  norm_num at h1 h2
  have h3 : 2 / (2 * t + 1) = 2 * (2 * t + 1)⁻¹ := by field_simp
  constructor
  · linarith
  · have h5 : 1 - ((2 * t + 1) ^ 2)⁻¹ = (4 * t * (t + 1)) / ((2 * t + 1) ^ 2) := by
      field_simp; ring
    have : ((2 * t + 1) ^ 3)⁻¹ / (1 - ((2 * t + 1) ^ 2)⁻¹) =
        1 / (4 * t * (t + 1) * (2 * t + 1)) := by
      rw [h5]; field_simp
    rw [this] at h2
    have h4 : 1 / (2 * t * (t + 1) * (2 * t + 1)) = 2 * (1 / (4 * t * (t + 1) * (2 * t + 1))) := by
      field_simp; ring
    linarith

/-- `p_k` with `t = k - 1`: `p_k log(t + 1) = log(t + 1) + t log((t + 1)/t)`. -/
private lemma rk_pK_eq {k : ℕ} (hk : 2 ≤ k) :
    pK k * log ((k : ℝ) - 1 + 1) =
      log ((k : ℝ) - 1 + 1) + ((k : ℝ) - 1) * log (((k : ℝ) - 1 + 1) / ((k : ℝ) - 1)) := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  rw [sub_add_cancel, rk_pK_mul_log hk, log_div (by positivity) hk0.ne']
  ring

/-- `p_k < p_{k-1}` for `k ≥ 3`: the exponent `1/p` grows with `k`, which the induction on `k` of the
boundary cases uses. With `t = k - 1`, `A = t log((t+1)/t)` and `B = (t-1) log(t/(t-1))`, it says
`A log t < B log(t + 1)`. -/
theorem pK_lt_pred {k : ℕ} (hk : 3 ≤ k) : pK k < pK (k - 1) := by
  set t : ℝ := (k : ℝ) - 1 with ht_def
  have ht2 : (2 : ℝ) ≤ t := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hcast : ((k - 1 : ℕ) : ℝ) = t := by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; rfl
  have hP := rk_pK_eq (k := k) (by omega)
  have hP' := rk_pK_eq (k := k - 1) (by omega)
  rw [hcast] at hP'
  rw [← ht_def] at hP
  rw [show t - 1 + 1 = t by ring] at hP'
  set L1 := log (t + 1)
  set L0 := log t
  set D1 := log ((t + 1) / t)
  set Dm := log (t / (t - 1))
  have hL1 : 0 < L1 := log_pos (by linarith)
  have hL0 : 0 < L0 := log_pos (by linarith)
  have hL0' : L0 ≤ t - 1 := log_le_sub_one_of_pos (by linarith)
  obtain ⟨hD1, hD1'⟩ := rk_log_succ_div (t := t) (by linarith)
  have hDm := (rk_log_succ_div (t := t - 1) (by linarith)).1
  rw [show t - 1 + 1 = t by ring] at hDm
  have hL1e : L1 = L0 + D1 := by
    simp only [L1, L0, D1]; rw [log_div (by linarith) (by linarith)]; ring
  -- `p_k = (L1 + t D1)/L1`, `p_{k-1} = (L0 + (t-1) Dm)/L0`
  have hPk : pK k = (L1 + t * D1) / L1 := by rw [eq_div_iff hL1.ne']; exact hP
  have hPk' : pK (k - 1) = (L0 + (t - 1) * Dm) / L0 := by rw [eq_div_iff hL0.ne']; exact hP'
  rw [hPk, hPk', div_lt_div_iff₀ hL1 hL0, hL1e]
  -- `(t-1) Dm (L0 + D1) > t D1 L0`
  set β₀ := 2 / (2 * (t - 1) + 1)
  set δ₀ := 2 / (2 * t + 1)
  set ε₀ := 1 / (2 * t * (t + 1) * (2 * t + 1))
  have hβ : 0 < β₀ := div_pos (by norm_num) (by linarith)
  have hδ : 0 < δ₀ := div_pos (by norm_num) (by linarith)
  have hε : 0 < ε₀ := div_pos (by norm_num) (by positivity)
  set c := (t - 1) * β₀ - t * (δ₀ + ε₀)
  have hc : (t - 1) * β₀ * δ₀ + (t - 1) * c > 0 := by
    simp only [c, β₀, δ₀, ε₀]
    have ht1 : 0 < t - 1 := by linarith
    rw [gt_iff_lt, ← sub_pos]
    field_simp
    ring_nf
    nlinarith [mul_pos ht1 ht1, mul_pos (mul_pos ht1 ht1) ht1]
  have ht1 : 0 < t - 1 := by linarith
  have hc0 : c < 0 := by
    have : (t - 1) * β₀ - t * δ₀ < 0 := by
      simp only [β₀, δ₀]
      rw [← sub_pos]
      field_simp
      ring_nf
      linarith
    have : 0 < t * ε₀ := by positivity
    simp only [c]; linarith
  have e1 : (t - 1) * β₀ * (L0 + D1) ≤ (t - 1) * Dm * (L0 + D1) := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact mul_le_mul_of_nonneg_left hDm ht1.le
  have e2 : L0 * c ≤ L0 * ((t - 1) * β₀ - t * D1) := by
    apply mul_le_mul_of_nonneg_left _ hL0.le
    simp only [c]; nlinarith
  have e3 : (t - 1) * c ≤ L0 * c := by nlinarith
  have e4 : (t - 1) * β₀ * δ₀ ≤ (t - 1) * β₀ * D1 :=
    mul_le_mul_of_nonneg_left hD1 (by positivity)
  nlinarith

/-- (`rem:k:p`) For `k ≥ 3`, `1 < p_k < 2` ("since `1 < p < 2`") and `p_k > k/(k-1)`. With
`t = k - 1`, `p_k = 1 + t log((t+1)/t)/log(t+1)`, `t log((t+1)/t) ≤ 1 < log 3`, and
`t² log((t+1)/t) ≥ t - 1/2 > log(t + 1)`. -/
theorem pK_bounds {k : ℕ} (hk : 3 ≤ k) : 1 < pK k ∧ pK k < 2 ∧ (k : ℝ) / (k - 1) < pK k := by
  set t : ℝ := (k : ℝ) - 1 with ht_def
  have ht2 : (2 : ℝ) ≤ t := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hP := rk_pK_eq (k := k) (by omega)
  rw [← ht_def] at hP
  have hk' : (k : ℝ) = t + 1 := by rw [ht_def]; ring
  rw [hk']
  set L1 := log (t + 1)
  set D1 := log ((t + 1) / t)
  have hL3 : log 3 ≤ L1 := log_le_log (by norm_num) (by linarith)
  have h3 := Real.log_three_gt_d9
  have h3' := Real.log_three_lt_d9
  have hL1 : 0 < L1 := by linarith
  obtain ⟨hD1, -⟩ := rk_log_succ_div (t := t) (by linarith)
  have hD1' : D1 ≤ 1 / t := by
    have := log_le_sub_one_of_pos (x := (t + 1) / t) (by positivity)
    have e : (t + 1) / t - 1 = 1 / t := by field_simp; ring
    linarith
  have hPk : pK k = (L1 + t * D1) / L1 := by rw [eq_div_iff hL1.ne']; exact hP
  have htD : t * D1 ≤ 1 := by
    calc t * D1 ≤ t * (1 / t) := mul_le_mul_of_nonneg_left hD1' (by linarith)
      _ = 1 := by field_simp
  have hδ : 0 < 2 / (2 * t + 1) := div_pos (by norm_num) (by linarith)
  have htD0 : 0 < t * D1 := mul_pos (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [hPk, lt_div_iff₀ hL1]; linarith
  · rw [hPk, div_lt_iff₀ hL1]; linarith
  · rw [hPk, div_lt_div_iff₀ (by linarith) hL1]
    -- `L1 < t² D1`: `t² D1 ≥ 2t²/(2t+1) ≥ t - 1/2 > log 3 + (t - 2)/3 ≥ L1`
    have e1 : t - 1 / 2 ≤ t * t * D1 := by
      have : t * t * (2 / (2 * t + 1)) ≤ t * t * D1 :=
        mul_le_mul_of_nonneg_left hD1 (by positivity)
      have e : t * t * (2 / (2 * t + 1)) - (t - 1 / 2) = 1 / (2 * (2 * t + 1)) := by
        field_simp; ring
      have : 0 < 1 / (2 * (2 * t + 1)) := by positivity
      linarith
    have e2 : L1 ≤ log 3 + (t - 2) / 3 := by
      have := log_le_sub_one_of_pos (x := (t + 1) / 3) (by positivity)
      rw [log_div (by linarith) (by norm_num)] at this
      linarith
    nlinarith

/-- `1 < p_k` for `k ≥ 2`. -/
theorem rk_one_lt_pK {k : ℕ} (hk : 2 ≤ k) : 1 < pK k := by
  rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | hk3
  · rw [pK_two]; norm_num
  · exact (pK_bounds hk3).1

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
