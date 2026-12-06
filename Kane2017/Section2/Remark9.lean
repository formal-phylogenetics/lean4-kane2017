module

public import Kane2017.Section2.Energy

/-!
# Kane, Tao 2017: Remark 9, the `ℓ²` norm of `f * f`

Remark 9: "the same argument" as Theorem 7 gives `‖f * f‖_{ℓ²} ≤ ‖f‖²_{ℓ^{4/p}}` for
`f : {0,1}ⁿ → ℂ`, `f * f` a function on `{0,1,2}ⁿ`, `p = log₂ 6`; by several applications of the
Cauchy-Schwarz inequality, `|∑_{a₁ + a₂ = a₃ + a₄} f₁(a₁)f₂(a₂)f₃(a₃)f₄(a₄)| ≤ ∏ ‖fᵢ‖_{ℓ^{4/p}}` (the paper
writes the sum as an integral); and so the number of solutions of `a₁ + a₂ = a₃ + a₄` with `aᵢ ∈ Aᵢ` is at
most `∏ |Aᵢ|^{p/4}` for `A₁, …, A₄ ⊆ {0,1}ⁿ` (the paper writes `Aᵢ ∈ {0,1}ⁿ`).
-/

@[expose] public noncomputable section

namespace Kane2017

open Finset Kane2017Challenge

/-- (`rem:l2:split`) The induction step of "the same argument": splitting `{0,1}^{n+1}` by the last
coordinate, `‖f * f‖² = ‖f₀ * f₀‖² + 4‖f₀ * f₁‖² + ‖f₁ * f₁‖²` for nonnegative `f`, with
`‖f₀ * f₁‖² ≤ ‖f₀ * f₀‖ ‖f₁ * f₁‖` (Cauchy-Schwarz); with Lemma 8, the bound for `n` gives it for
`n + 1`. -/
theorem remark9_step {n : ℕ}
    (ih : ∀ f : Cube n → ℂ, l2Norm3 (selfConv f) ≤ lpNormC (4 / pE) f ^ 2) (f : Cube (n + 1) → ℂ) :
    l2Norm3 (selfConv f) ≤ lpNormC (4 / pE) f ^ 2 := by
  sorry

/-- **Remark 9** (`rem:l2`): `‖f * f‖_{ℓ²} ≤ ‖f‖²_{ℓ^{4/p}}` for `f : {0,1}ⁿ → ℂ`. -/
theorem remark9_l2 {n : ℕ} (f : Cube n → ℂ) : l2Norm3 (selfConv f) ≤ lpNormC (4 / pE) f ^ 2 := by
  sorry

/-- **Remark 9** (`rem:l2:four`): `|∑_{a₁ + a₂ = a₃ + a₄} f₁(a₁)f₂(a₂)f₃(a₃)f₄(a₄)| ≤ ∏ ‖fᵢ‖_{ℓ^{4/p}}`. -/
theorem remark9_four {n : ℕ} (f₁ f₂ f₃ f₄ : Cube n → ℂ) :
    ‖quadSum f₁ f₂ f₃ f₄‖ ≤
      lpNormC (4 / pE) f₁ * lpNormC (4 / pE) f₂ * lpNormC (4 / pE) f₃ * lpNormC (4 / pE) f₄ := by
  sorry

/-- **Remark 9** (`rem:l2:count`): for `A₁, A₂, A₃, A₄ ⊆ {0,1}ⁿ`, the number of solutions of
`a₁ + a₂ = a₃ + a₄` with `aᵢ ∈ Aᵢ` is at most `|A₁|^{p/4} |A₂|^{p/4} |A₃|^{p/4} |A₄|^{p/4}`. -/
theorem remark9_count {n : ℕ} (A₁ A₂ A₃ A₄ : Finset (Fin n → ℤ)) (h₁ : InCube A₁)
    (h₂ : InCube A₂) (h₃ : InCube A₃) (h₄ : InCube A₄) :
    (solutions4 A₁ A₂ A₃ A₄ : ℝ) ≤
      (#A₁ : ℝ) ^ (pE / 4) * (#A₂ : ℝ) ^ (pE / 4) * (#A₃ : ℝ) ^ (pE / 4) * (#A₄ : ℝ) ^ (pE / 4) := by
  sorry

end Kane2017
