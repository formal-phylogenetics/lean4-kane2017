module

public import Kane2017.Defs

/-!
# Kane, Tao 2017: Lemma 8, the analysis

Lemma 8: for `a₀, a₁ ≥ 0`, `a₀ᵖ + 4(a₀a₁)^{p/2} + a₁ᵖ ≤ (a₀ + a₁)ᵖ`, `p = log₂ 6 = 2.58496…`. The
paper's proof: by symmetry and scaling, `x^p + 4x^{p/2} + 1 ≤ (1 + x)^p` on `[0, 1]`; it holds near `0`
(the left side is `1 + O(x^{p/2})`, the right side at least `1 + px`) and near `1` (equal values `6`
and first derivatives `3p`, second derivatives `p(p-1) + p(p-2) = 5.60917…` against
`p(p-1)2^{p-2} = 6.14560…`); inside, at a critical point of the ratio, which solves (10)
`x^{p-1} + 2x^{(p-2)/2} - 2x^{p/2} = 1`. The left side of (10) is strictly concave, `0` at `0`, `1` at `1`,
with derivative `p - 3 < 0` at `1`, so (10) has exactly two solutions in `[0, 1]`, `x = 1` and
`x = 0.131657…`, where the two sides are `1.29634…` and `1.376738…`.

The paper's justification of the concavity, "`(2p-2)x^{p/2} ≤ (2p-2)x ≤ px`", is false for `x > 0`
(`2p - 2 = 3.17… > p`); the bracket of the second derivative is still negative:
`(2p-2)x^{p/2} + p - 4 - px ≤ (p-2)x + p - 4 ≤ 2p - 6 < 0` (`elem_bracket_neg`).
-/

@[expose] public noncomputable section

namespace Kane2017

open Real Filter Topology

/-- `p = log₂ 6` of Section 2. -/
def pE : ℝ := Kane2017Challenge.pE

/-- `2^p = 6`. -/
theorem two_rpow_pE : (2 : ℝ) ^ pE = 6 :=
  Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

/-- `2 < p`, since `2² = 4 < 6 = 2^p`. -/
theorem el_two_lt_pE : 2 < pE := by
  rw [← Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2), two_rpow_pE, Real.rpow_two]
  norm_num

/-- `p < 3`, since `2^p = 6 < 8 = 2³`. -/
theorem el_pE_lt_three : pE < 3 := by
  rw [← Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2), two_rpow_pE,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- The left side of the one-variable form: `x^p + 4x^{p/2} + 1`. -/
def elemN (x : ℝ) : ℝ := x ^ pE + 4 * x ^ (pE / 2) + 1

/-- The left side of (10): `L(x) = x^{p-1} + 2x^{(p-2)/2} - 2x^{p/2}`. -/
def elemL (x : ℝ) : ℝ := x ^ (pE - 1) + 2 * x ^ ((pE - 2) / 2) - 2 * x ^ (pE / 2)

/-- `x ↦ x^p + 4x^{p/2} + 1` is continuous (all exponents are positive). -/
theorem el_continuous_N : Continuous elemN := by
  have := el_two_lt_pE
  unfold elemN
  exact ((Real.continuous_rpow_const (by linarith)).add
    (continuous_const.mul (Real.continuous_rpow_const (by linarith)))).add continuous_const

/-- `L` is continuous (all exponents are positive). -/
theorem el_continuous_L : Continuous elemL := by
  have := el_two_lt_pE
  unfold elemL
  exact ((Real.continuous_rpow_const (by linarith)).add
    (continuous_const.mul (Real.continuous_rpow_const (by linarith)))).sub
    (continuous_const.mul (Real.continuous_rpow_const (by linarith)))

/-- `N'(x) = p x^{p-1} + 2p x^{(p-2)/2}` for `x > 0`. -/
theorem el_hasDerivAt_N {x : ℝ} (hx : 0 < x) :
    HasDerivAt elemN (pE * x ^ (pE - 1) + 2 * pE * x ^ ((pE - 2) / 2)) x := by
  have h1 := Real.hasDerivAt_rpow_const (x := x) (p := pE) (Or.inl hx.ne')
  have h2 := Real.hasDerivAt_rpow_const (x := x) (p := pE / 2) (Or.inl hx.ne')
  have h := ((h1.add (h2.const_mul 4)).add_const 1)
  rw [show pE / 2 - 1 = (pE - 2) / 2 by ring] at h
  exact h.congr_deriv (by ring)

/-- `N''(x) = p(p-1) x^{p-2} + p(p-2) x^{(p-4)/2}` for `x > 0`. -/
theorem el_hasDerivAt_dN {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => pE * y ^ (pE - 1) + 2 * pE * y ^ ((pE - 2) / 2))
      (pE * (pE - 1) * x ^ (pE - 2) + pE * (pE - 2) * x ^ ((pE - 4) / 2)) x := by
  have h1 := Real.hasDerivAt_rpow_const (x := x) (p := pE - 1) (Or.inl hx.ne')
  have h2 := Real.hasDerivAt_rpow_const (x := x) (p := (pE - 2) / 2) (Or.inl hx.ne')
  have h := (h1.const_mul pE).add (h2.const_mul (2 * pE))
  rw [show pE - 1 - 1 = pE - 2 by ring, show (pE - 2) / 2 - 1 = (pE - 4) / 2 by ring] at h
  exact h.congr_deriv (by ring)

/-- `(d/dx)(1 + x)^p = p(1 + x)^{p-1}` for `x > -1`. -/
theorem el_hasDerivAt_R {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun y : ℝ => (1 + y) ^ pE) (pE * (1 + x) ^ (pE - 1)) x := by
  have h := ((hasDerivAt_id x).const_add 1).rpow_const (p := pE) (Or.inl hx.ne')
  exact h.congr_deriv (by simp)

/-- `(d/dx) p(1 + x)^{p-1} = p(p-1)(1 + x)^{p-2}` for `x > -1`. -/
theorem el_hasDerivAt_dR {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun y : ℝ => pE * (1 + y) ^ (pE - 1)) (pE * (pE - 1) * (1 + x) ^ (pE - 2)) x := by
  have h := (((hasDerivAt_id x).const_add 1).rpow_const (p := pE - 1) (Or.inl hx.ne')).const_mul pE
  rw [show pE - 1 - 1 = pE - 2 by ring] at h
  exact h.congr_deriv (by simp; ring)

/-- `L'(x) = (p-1) x^{p-2} + (p-2) x^{(p-4)/2} - p x^{(p-2)/2}` for `x > 0`. -/
theorem el_hasDerivAt_L {x : ℝ} (hx : 0 < x) :
    HasDerivAt elemL
      ((pE - 1) * x ^ (pE - 2) + (pE - 2) * x ^ ((pE - 4) / 2) - pE * x ^ ((pE - 2) / 2)) x := by
  have h1 := Real.hasDerivAt_rpow_const (x := x) (p := pE - 1) (Or.inl hx.ne')
  have h2 := Real.hasDerivAt_rpow_const (x := x) (p := (pE - 2) / 2) (Or.inl hx.ne')
  have h3 := Real.hasDerivAt_rpow_const (x := x) (p := pE / 2) (Or.inl hx.ne')
  have h := (h1.add (h2.const_mul 2)).sub (h3.const_mul 2)
  rw [show pE - 1 - 1 = pE - 2 by ring, show (pE - 2) / 2 - 1 = (pE - 4) / 2 by ring,
    show pE / 2 - 1 = (pE - 2) / 2 by ring] at h
  exact h.congr_deriv (by ring)

/-- `L''(x) = (p-1)(p-2) x^{p-3} + (p-2)(p-4)/2 x^{(p-6)/2} - p(p-2)/2 x^{(p-4)/2}` for `x > 0`. -/
theorem el_hasDerivAt_dL {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun y => (pE - 1) * y ^ (pE - 2) + (pE - 2) * y ^ ((pE - 4) / 2) - pE * y ^ ((pE - 2) / 2))
      ((pE - 1) * (pE - 2) * x ^ (pE - 3) + (pE - 2) * ((pE - 4) / 2) * x ^ ((pE - 6) / 2)
        - pE * ((pE - 2) / 2) * x ^ ((pE - 4) / 2)) x := by
  have h1 := Real.hasDerivAt_rpow_const (x := x) (p := pE - 2) (Or.inl hx.ne')
  have h2 := Real.hasDerivAt_rpow_const (x := x) (p := (pE - 4) / 2) (Or.inl hx.ne')
  have h3 := Real.hasDerivAt_rpow_const (x := x) (p := (pE - 2) / 2) (Or.inl hx.ne')
  have h := ((h1.const_mul (pE - 1)).add (h2.const_mul (pE - 2))).sub (h3.const_mul pE)
  rw [show pE - 2 - 1 = pE - 3 by ring, show (pE - 4) / 2 - 1 = (pE - 6) / 2 by ring,
    show (pE - 2) / 2 - 1 = (pE - 4) / 2 by ring] at h
  exact h.congr_deriv (by ring)

/-- (`elem:zero`) Near `0`: the left side is `1 + O(x^{p/2})`, the right side at least `1 + px`, so the
inequality holds for `x` close to `0`. -/
theorem elem_near_zero : (∀ x, 0 ≤ x → 1 + pE * x ≤ (1 + x) ^ pE) ∧
    (∃ C, ∀ x, 0 ≤ x → x ≤ 1 → elemN x ≤ 1 + C * x ^ (pE / 2)) ∧
    ∃ δ > 0, ∀ x, 0 ≤ x → x ≤ δ → elemN x ≤ (1 + x) ^ pE := by
  have hp2 := el_two_lt_pE
  have hp3 := el_pE_lt_three
  -- the right side is at least `1 + px` (Bernoulli)
  have hR : ∀ x, 0 ≤ x → 1 + pE * x ≤ (1 + x) ^ pE := fun x hx =>
    one_add_mul_self_le_rpow_one_add (by linarith) (by linarith)
  -- the left side is `1 + O(x^{p/2})`: `x^p ≤ x^{p/2}` on `[0, 1]`
  have hN : ∀ x, 0 ≤ x → x ≤ 1 → elemN x ≤ 1 + 5 * x ^ (pE / 2) := fun x hx hx1 => by
    have : x ^ pE ≤ x ^ (pE / 2) :=
      Real.rpow_le_rpow_of_exponent_ge' hx hx1 (by linarith) (by linarith)
    unfold elemN
    linarith
  refine ⟨hR, ⟨5, hN⟩, ?_⟩
  -- since `p/2 > 1`, `5x^{p/2} = 5x · x^{p/2-1} ≤ px` for `x ≤ δ`, `δ^{p/2-1} = p/5`
  have he : 0 < pE / 2 - 1 := by linarith
  refine ⟨(pE / 5) ^ (pE / 2 - 1)⁻¹, Real.rpow_pos_of_pos (by linarith) _, fun x hx hxδ => ?_⟩
  have hδ1 : (pE / 5) ^ (pE / 2 - 1)⁻¹ < 1 :=
    Real.rpow_lt_one (by linarith) (by linarith) (inv_pos.2 he)
  have hpow : x ^ (pE / 2 - 1) ≤ pE / 5 := by
    calc x ^ (pE / 2 - 1) ≤ ((pE / 5) ^ (pE / 2 - 1)⁻¹) ^ (pE / 2 - 1) :=
          Real.rpow_le_rpow hx hxδ he.le
      _ = pE / 5 := Real.rpow_inv_rpow (by linarith) he.ne'
  have hsplit : x ^ (pE / 2) = x * x ^ (pE / 2 - 1) := by
    rw [← Real.rpow_one_add' hx (by linarith)]
    ring_nf
  have h5 : 5 * x ^ (pE / 2) ≤ pE * x := by
    rw [hsplit]
    nlinarith
  linarith [hN x hx (by linarith), hR x hx]

/-- (`elem:one:derivs`) At `x = 1`: both sides are `6`, both first derivatives `3p`; the second derivatives
are `p(p-1) + p(p-2)` and `p(p-1)2^{p-2}`. -/
theorem elem_at_one : elemN 1 = 6 ∧ (1 + 1 : ℝ) ^ pE = 6 ∧
    HasDerivAt elemN (3 * pE) 1 ∧ HasDerivAt (fun x : ℝ => (1 + x) ^ pE) (3 * pE) 1 ∧
    HasDerivAt (deriv elemN) (pE * (pE - 1) + pE * (pE - 2)) 1 ∧
    HasDerivAt (deriv fun x : ℝ => (1 + x) ^ pE) (pE * (pE - 1) * 2 ^ (pE - 2)) 1 := by
  have hdN : deriv elemN =ᶠ[𝓝 1] fun y => pE * y ^ (pE - 1) + 2 * pE * y ^ ((pE - 2) / 2) :=
    eventually_of_mem (Ioi_mem_nhds one_pos) fun y hy => (el_hasDerivAt_N hy).deriv
  have hdR : (deriv fun x : ℝ => (1 + x) ^ pE) =ᶠ[𝓝 1] fun y => pE * (1 + y) ^ (pE - 1) :=
    eventually_of_mem (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)) fun y hy =>
      (el_hasDerivAt_R (by simp only [Set.mem_Ioi] at hy; linarith)).deriv
  have h2 : (1 + 1 : ℝ) ^ pE = 6 := by norm_num [two_rpow_pE]
  refine ⟨?_, h2, ?_, ?_, ?_, ?_⟩
  · norm_num [elemN]
  · exact (el_hasDerivAt_N one_pos).congr_deriv (by simp; ring)
  · refine (el_hasDerivAt_R (by norm_num)).congr_deriv ?_
    -- `p 2^{p-1} = p · 2^p / 2 = 3p`
    rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.rpow_sub_one (by norm_num), two_rpow_pE]
    ring
  · exact ((el_hasDerivAt_dN one_pos).congr_of_eventuallyEq hdN).congr_deriv (by simp)
  · exact ((el_hasDerivAt_dR (by norm_num)).congr_of_eventuallyEq hdR).congr_deriv (by norm_num)

/-- (`elem:one`) Near `1` the inequality holds. -/
theorem elem_near_one : ∃ δ > 0, ∀ x, 1 - δ ≤ x → x ≤ 1 → elemN x ≤ (1 + x) ^ pE := by
  have hp2 := el_two_lt_pE
  have hp3 := el_pE_lt_three
  obtain ⟨hN0, hR0, hN1, hR1, hN2, hR2⟩ := elem_at_one
  -- the difference `g = (1 + x)^p - N(x)` vanishes at `1` with its first derivative, and its second
  -- derivative there is `p(p-1)2^{p-2} - p(p-1) - p(p-2) > 0`: `1` is a local minimum of `g`
  set g : ℝ → ℝ := fun x => (1 + x) ^ pE - elemN x with hg
  have hdg : deriv g =ᶠ[𝓝 1] fun x => deriv (fun x : ℝ => (1 + x) ^ pE) x - deriv elemN x :=
    eventually_of_mem (Ioi_mem_nhds one_pos) fun y hy =>
      deriv_sub (el_hasDerivAt_R (by simp only [Set.mem_Ioi] at hy; linarith)).differentiableAt
        (el_hasDerivAt_N hy).differentiableAt
  have hg2 := (hR2.sub hN2).congr_of_eventuallyEq hdg
  have h22 : (2 : ℝ) ^ (pE - 2) = 3 / 2 := by
    rw [Real.rpow_sub (by norm_num), two_rpow_pE, Real.rpow_two]
    norm_num
  -- `p(p-1) + p(p-2) < p(p-1)2^{p-2}`, i.e. `2p - 3 < (3/2)(p-1)`, i.e. `p < 3`
  have hpos : 0 < pE * (pE - 1) * 2 ^ (pE - 2) - (pE * (pE - 1) + pE * (pE - 2)) := by
    rw [h22]
    nlinarith
  have hg1 : HasDerivAt g (3 * pE - 3 * pE) 1 := hR1.sub hN1
  have hmin : IsLocalMin g 1 :=
    isLocalMin_of_deriv_deriv_pos (by rw [hg2.deriv]; exact hpos)
      (by rw [hg1.deriv]; ring) hg1.continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hmin
  refine ⟨ε / 2, by positivity, fun x hx1 hx2 => ?_⟩
  have hx : g 1 ≤ g x := hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  simp only [hg] at hx
  linarith

/-- (`x1`) A critical point of `x ↦ (x^p + 4x^{p/2} + 1)/(1 + x)^p` in `(0, 1)` solves (10). -/
theorem elem_crit {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (h : HasDerivAt (fun t => elemN t / (1 + t) ^ pE) 0 x) : elemL x = 1 := by
  have hp2 := el_two_lt_pE
  have h1x : 0 < 1 + x := by linarith
  have hD : 0 < (1 + x) ^ pE := Real.rpow_pos_of_pos h1x _
  -- the quotient rule: `0 = (N'(x)(1+x)^p - N(x) p(1+x)^{p-1}) / (1+x)^{2p}`
  have hq := h.unique ((el_hasDerivAt_N hx).div (el_hasDerivAt_R h1x) hD.ne')
  -- so `(p x^{p-1} + 2p x^{(p-2)/2})(1+x)^p = (x^p + 4x^{p/2} + 1) p (1+x)^{p-1}`
  have key : (pE * x ^ (pE - 1) + 2 * pE * x ^ ((pE - 2) / 2)) * (1 + x) ^ pE =
      elemN x * (pE * (1 + x) ^ (pE - 1)) := by
    rw [eq_comm, div_eq_zero_iff, sub_eq_zero] at hq
    exact hq.resolve_right (pow_ne_zero 2 hD.ne')
  -- which simplifies to (10), dividing by `p(1+x)^{p-1}`
  have e1 : x ^ pE = x ^ (pE - 1) * x := by
    rw [← Real.rpow_add_one hx.ne']; ring_nf
  have e2 : x ^ (pE / 2) = x ^ ((pE - 2) / 2) * x := by
    rw [← Real.rpow_add_one hx.ne']; ring_nf
  have e3 : (1 + x) ^ pE = (1 + x) ^ (pE - 1) * (1 + x) := by
    rw [← Real.rpow_add_one h1x.ne']; ring_nf
  have hE : 0 < pE * (1 + x) ^ (pE - 1) := mul_pos (by linarith) (Real.rpow_pos_of_pos h1x _)
  unfold elemN at key
  unfold elemL
  rw [e1, e2, e3] at key
  rw [e2]
  refine mul_left_cancel₀ hE.ne' ?_
  linear_combination key

/-- (`elem:d2`) The second derivative of `L` is
`((p-2)/2) x^{(p-6)/2} ((2p-2)x^{p/2} + p - 4 - px)`. -/
theorem elemL_second_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv elemL)
      ((pE - 2) / 2 * x ^ ((pE - 6) / 2) * ((2 * pE - 2) * x ^ (pE / 2) + pE - 4 - pE * x)) x := by
  have hdL : deriv elemL =ᶠ[𝓝 x] fun y =>
      (pE - 1) * y ^ (pE - 2) + (pE - 2) * y ^ ((pE - 4) / 2) - pE * y ^ ((pE - 2) / 2) :=
    eventually_of_mem (Ioi_mem_nhds hx) fun y hy => (el_hasDerivAt_L hy).deriv
  refine ((el_hasDerivAt_dL hx).congr_of_eventuallyEq hdL).congr_deriv ?_
  have e1 : x ^ (pE - 3) = x ^ ((pE - 6) / 2) * x ^ (pE / 2) := by
    rw [← Real.rpow_add hx]; ring_nf
  have e2 : x ^ ((pE - 4) / 2) = x ^ ((pE - 6) / 2) * x := by
    rw [← Real.rpow_add_one hx.ne']; ring_nf
  rw [e1, e2]
  ring

/-- **The false step** (`elem:false`): `(2p-2)x ≤ px` fails for every `x > 0`. -/
theorem elem_step_false {x : ℝ} (hx : 0 < x) : pE * x < (2 * pE - 2) * x := by
  have hp2 := el_two_lt_pE
  nlinarith

/-- (`elem:bracket`) The bracket of the second derivative is negative on `(0, 1]`:
`(2p-2)x^{p/2} + p - 4 - px ≤ (p-2)x + p - 4 ≤ 2p - 6 < 0`. -/
theorem elem_bracket_neg {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (2 * pE - 2) * x ^ (pE / 2) + pE - 4 - pE * x < 0 := by
  have hp2 := el_two_lt_pE
  have hp3 := el_pE_lt_three
  -- `x^{p/2} ≤ x` on `(0, 1]`, since `p/2 ≥ 1`
  have hxp : x ^ (pE / 2) ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hx hx1 (show (1 : ℝ) ≤ pE / 2 by linarith)
  -- so the bracket is at most `(p-2)x + p - 4 ≤ 2p - 6 < 0`
  have h1 : (2 * pE - 2) * x ^ (pE / 2) ≤ (2 * pE - 2) * x :=
    mul_le_mul_of_nonneg_left hxp (by linarith)
  nlinarith

/-- (`elem:concave`) `L` is strictly concave on `[0, 1]`.

Departure from the paper: the sign of the bracket of `L''` comes from `elem_bracket_neg`, since the
paper's bound `(2p-2)x^{p/2} ≤ (2p-2)x ≤ px` is false (`elem_step_false`). -/
theorem elemL_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc 0 1) elemL := by
  have hp2 := el_two_lt_pE
  -- `L` is continuous on `[0, 1]`, and `L'' < 0` on the interior `(0, 1)`
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) el_continuous_L.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  show deriv (deriv elemL) x < 0
  rw [(elemL_second_deriv hx.1).deriv]
  exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (Real.rpow_pos_of_pos hx.1 _))
    (elem_bracket_neg hx.1 hx.2.le)

/-- (`elem:roots`) `L(0) = 0`, `L(1) = 1`, `L'(1) = p - 3 < 0`, and (10) has exactly two solutions in
`[0, 1]`: `x = 1` and one `x₂ ∈ (0, 1)`. -/
theorem elem_roots : elemL 0 = 0 ∧ elemL 1 = 1 ∧ HasDerivAt elemL (pE - 3) 1 ∧ pE - 3 < 0 ∧
    ∃ x₂, 0 < x₂ ∧ x₂ < 1 ∧ elemL x₂ = 1 ∧ ∀ x, 0 ≤ x → x ≤ 1 → elemL x = 1 → x = 1 ∨ x = x₂ := by
  have hp2 := el_two_lt_pE
  have hp3 := el_pE_lt_three
  have hL0 : elemL 0 = 0 := by
    unfold elemL
    rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    ring
  have hL1 : elemL 1 = 1 := by norm_num [elemL]
  have hd1 : HasDerivAt elemL (pE - 3) 1 := (el_hasDerivAt_L one_pos).congr_deriv (by simp; ring)
  refine ⟨hL0, hL1, hd1, by linarith, ?_⟩
  -- since `L'(1) < 0`, `L > 1` just left of `1`
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg (f := fun x => elemL x - 1)
    (by rw [(hd1.sub_const 1).deriv]; linarith) (by simp [hL1] : elemL 1 - 1 = 0)
  have hleft : ∀ᶠ x in 𝓝[<] (1 : ℝ), 1 < elemL x := by
    filter_upwards [nhdsWithin_le_nhds hsign, self_mem_nhdsWithin] with x hx hx1
    rw [sign_pos (sub_pos.2 (show x < 1 from hx1)), sign_eq_one_iff] at hx
    linarith
  obtain ⟨x₀, hx₀L, hx₀0, hx₀1⟩ := (hleft.and (Ioo_mem_nhdsLT one_pos)).exists
  -- `L(0) = 0 < 1 < L(x₀)`: a solution `x₂ ∈ (0, x₀)` by the intermediate value theorem
  obtain ⟨x₂, ⟨hx₂0, hx₂x₀⟩, hx₂⟩ := intermediate_value_Ioo hx₀0.le el_continuous_L.continuousOn
    (show (1 : ℝ) ∈ Set.Ioo (elemL 0) (elemL x₀) from ⟨by rw [hL0]; norm_num, hx₀L⟩)
  have hx₂1 : x₂ < 1 := hx₂x₀.trans hx₀1
  refine ⟨x₂, hx₂0, hx₂1, hx₂, fun x hx0 hx1 hx => ?_⟩
  -- a strictly concave function takes the value `1` at most twice
  have hmem : ∀ y, 0 ≤ y → y ≤ 1 → y ∈ Set.Icc (0 : ℝ) 1 := fun y h0 h1 => ⟨h0, h1⟩
  rcases lt_trichotomy x x₂ with h | h | h
  · have := elemL_strictConcaveOn.lt_on_openSegment (hmem x hx0 hx1) (hmem 1 zero_le_one le_rfl)
      (h.trans hx₂1).ne (by rw [openSegment_eq_Ioo (h.trans hx₂1)]; exact ⟨h, hx₂1⟩)
    rw [hx, hL1, hx₂, min_self] at this
    exact absurd this (lt_irrefl 1)
  · exact Or.inr h
  · rcases hx1.lt_or_eq with h1 | h1
    · have := elemL_strictConcaveOn.lt_on_openSegment (hmem x₂ hx₂0.le hx₂1.le)
        (hmem 1 zero_le_one le_rfl) hx₂1.ne (by rw [openSegment_eq_Ioo hx₂1]; exact ⟨h, h1⟩)
      rw [hx, hL1, hx₂, min_self] at this
      exact absurd this (lt_irrefl 1)
    · exact Or.inl h1

end Kane2017
