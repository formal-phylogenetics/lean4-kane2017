module

public import Kane2017.Section2.Numerics

/-!
# Kane, Tao 2017: Lemma 8, the elementary inequality

Lemma 8: for `a₀, a₁ ≥ 0`, `a₀ᵖ + 4(a₀a₁)^{p/2} + a₁ᵖ ≤ (a₀ + a₁)ᵖ`, `p = log₂ 6`, by the paper's proof
(`Kane2017.Section2.Elementary`, `Kane2017.Section2.Numerics`).
-/

@[expose] public noncomputable section

namespace Kane2017

open Real

/-- (`elem:scale`) By symmetry and scaling, Lemma 8 follows from `x^p + 4x^{p/2} + 1 ≤ (1 + x)^p` on
`[0, 1]`. -/
theorem lemma8_of_unit (h : ∀ x, 0 ≤ x → x ≤ 1 → elemN x ≤ (1 + x) ^ pE) {a₀ a₁ : ℝ}
    (h₀ : 0 ≤ a₀) (h₁ : 0 ≤ a₁) :
    a₀ ^ pE + 4 * (a₀ * a₁) ^ (pE / 2) + a₁ ^ pE ≤ (a₀ + a₁) ^ pE := by
  sorry

/-- **Lemma 8** (`elem`). For `a₀, a₁ ≥ 0`, `a₀ᵖ + 4(a₀a₁)^{p/2} + a₁ᵖ ≤ (a₀ + a₁)ᵖ`, `p = log₂ 6`. -/
theorem lemma8 {a₀ a₁ : ℝ} (h₀ : 0 ≤ a₀) (h₁ : 0 ≤ a₁) :
    a₀ ^ pE + 4 * (a₀ * a₁) ^ (pE / 2) + a₁ ^ pE ≤ (a₀ + a₁) ^ pE := by
  sorry

end Kane2017
