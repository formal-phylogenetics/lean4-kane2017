module

public import Kane2017.Defs

/-!
# Kane, Tao 2017: Lemma 8, the elementary inequality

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

open Real

/-- `p = log₂ 6` of Section 2. -/
def pE : ℝ := Kane2017Challenge.pE

/-- `log₂ 6 = 2.58496…` (`energy:p`). -/
theorem pE_value : 2.58496 ≤ pE ∧ pE < 2.58497 := by
  sorry

/-- `2^p = 6`. -/
theorem two_rpow_pE : (2 : ℝ) ^ pE = 6 := by
  sorry

/-- The left side of the one-variable form: `x^p + 4x^{p/2} + 1`. -/
def elemN (x : ℝ) : ℝ := x ^ pE + 4 * x ^ (pE / 2) + 1

/-- The left side of (10): `L(x) = x^{p-1} + 2x^{(p-2)/2} - 2x^{p/2}`. -/
def elemL (x : ℝ) : ℝ := x ^ (pE - 1) + 2 * x ^ ((pE - 2) / 2) - 2 * x ^ (pE / 2)

/-- (`elem:scale`) By symmetry and scaling, Lemma 8 follows from `x^p + 4x^{p/2} + 1 ≤ (1 + x)^p` on
`[0, 1]`. -/
theorem lemma8_of_unit (h : ∀ x, 0 ≤ x → x ≤ 1 → elemN x ≤ (1 + x) ^ pE) {a₀ a₁ : ℝ}
    (h₀ : 0 ≤ a₀) (h₁ : 0 ≤ a₁) :
    a₀ ^ pE + 4 * (a₀ * a₁) ^ (pE / 2) + a₁ ^ pE ≤ (a₀ + a₁) ^ pE := by
  sorry

/-- (`elem:zero`) Near `0`: the left side is `1 + O(x^{p/2})`, the right side at least `1 + px`, so the
inequality holds for `x` close to `0`. -/
theorem elem_near_zero : (∀ x, 0 ≤ x → 1 + pE * x ≤ (1 + x) ^ pE) ∧
    (∃ C, ∀ x, 0 ≤ x → x ≤ 1 → elemN x ≤ 1 + C * x ^ (pE / 2)) ∧
    ∃ δ > 0, ∀ x, 0 ≤ x → x ≤ δ → elemN x ≤ (1 + x) ^ pE := by
  sorry

/-- (`elem:one:derivs`) At `x = 1`: both sides are `6`, both first derivatives `3p`; the second derivatives
are `p(p-1) + p(p-2)` and `p(p-1)2^{p-2}`. -/
theorem elem_at_one : elemN 1 = 6 ∧ (1 + 1 : ℝ) ^ pE = 6 ∧
    HasDerivAt elemN (3 * pE) 1 ∧ HasDerivAt (fun x : ℝ => (1 + x) ^ pE) (3 * pE) 1 ∧
    HasDerivAt (deriv elemN) (pE * (pE - 1) + pE * (pE - 2)) 1 ∧
    HasDerivAt (deriv fun x : ℝ => (1 + x) ^ pE) (pE * (pE - 1) * 2 ^ (pE - 2)) 1 := by
  sorry

/-- (`elem:one:values`) `p(p-1) + p(p-2) = 5.60917…` and `p(p-1)2^{p-2} = 6.14560…`. -/
theorem elem_at_one_values :
    (5.60917 ≤ pE * (pE - 1) + pE * (pE - 2) ∧ pE * (pE - 1) + pE * (pE - 2) < 5.60918) ∧
      (6.14560 ≤ pE * (pE - 1) * 2 ^ (pE - 2) ∧ pE * (pE - 1) * 2 ^ (pE - 2) < 6.14561) := by
  sorry

/-- (`elem:one`) Near `1` the inequality holds. -/
theorem elem_near_one : ∃ δ > 0, ∀ x, 1 - δ ≤ x → x ≤ 1 → elemN x ≤ (1 + x) ^ pE := by
  sorry

/-- (`x1`) A critical point of `x ↦ (x^p + 4x^{p/2} + 1)/(1 + x)^p` in `(0, 1)` solves (10). -/
theorem elem_crit {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (h : HasDerivAt (fun t => elemN t / (1 + t) ^ pE) 0 x) : elemL x = 1 := by
  sorry

/-- (`elem:d2`) The second derivative of `L` is
`((p-2)/2) x^{(p-6)/2} ((2p-2)x^{p/2} + p - 4 - px)`. -/
theorem elemL_second_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv elemL)
      ((pE - 2) / 2 * x ^ ((pE - 6) / 2) * ((2 * pE - 2) * x ^ (pE / 2) + pE - 4 - pE * x)) x := by
  sorry

/-- **The false step** (`elem:false`): `(2p-2)x ≤ px` fails for every `x > 0`. -/
theorem elem_step_false {x : ℝ} (hx : 0 < x) : pE * x < (2 * pE - 2) * x := by
  sorry

/-- (`elem:bracket`) The bracket of the second derivative is negative on `(0, 1]`:
`(2p-2)x^{p/2} + p - 4 - px ≤ (p-2)x + p - 4 ≤ 2p - 6 < 0`. -/
theorem elem_bracket_neg {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (2 * pE - 2) * x ^ (pE / 2) + pE - 4 - pE * x < 0 := by
  sorry

/-- (`elem:concave`) `L` is strictly concave on `[0, 1]`. -/
theorem elemL_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc 0 1) elemL := by
  sorry

/-- (`elem:roots`) `L(0) = 0`, `L(1) = 1`, `L'(1) = p - 3 < 0`, and (10) has exactly two solutions in
`[0, 1]`: `x = 1` and one `x₂ ∈ (0, 1)`. -/
theorem elem_roots : elemL 0 = 0 ∧ elemL 1 = 1 ∧ HasDerivAt elemL (pE - 3) 1 ∧ pE - 3 < 0 ∧
    ∃ x₂, 0 < x₂ ∧ x₂ < 1 ∧ elemL x₂ = 1 ∧ ∀ x, 0 ≤ x → x ≤ 1 → elemL x = 1 → x = 1 ∨ x = x₂ := by
  sorry

/-- (`elem:value`) The second solution of (10) is `x = 0.131657…`, where the two sides of the inequality
are `1.29634…` and `1.376738…` (both rounded in the paper: `1.2963389…`, `1.3767377…`). -/
theorem elem_root_values {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (h : elemL x = 1) :
    (0.131657 ≤ x ∧ x < 0.131658) ∧ |elemN x - 1.29634| < 0.000005 ∧
      |(1 + x) ^ pE - 1.376738| < 0.0000005 := by
  sorry

/-- **Lemma 8** (`elem`). For `a₀, a₁ ≥ 0`, `a₀ᵖ + 4(a₀a₁)^{p/2} + a₁ᵖ ≤ (a₀ + a₁)ᵖ`, `p = log₂ 6`. -/
theorem lemma8 {a₀ a₁ : ℝ} (h₀ : 0 ≤ a₀) (h₁ : 0 ≤ a₁) :
    a₀ ^ pE + 4 * (a₀ * a₁) ^ (pE / 2) + a₁ ^ pE ≤ (a₀ + a₁) ^ pE := by
  sorry

end Kane2017
