module

public import Kane2017.Section1.Exponent
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Kane, Tao 2017: inequality (4) near the boundary of the cube

The left-hand side of inequality (4),
`L(a, b, c) = (ab(1 - c))^{1/p} + (bc(1 - a))^{1/p} + (ca(1 - b))^{1/p}`, and the first part of the
paper's proof of `L ≤ 1` on `[0, 1]³` (Section 1, after (4)): the face `a = 0`; the estimates near
`(0, 1, 1)`; by continuity, the region `a ≤ ε`; the face `a = 1`, inequality (5), by the
Cauchy-Schwarz inequality; and, by continuity again, every point outside `[ε, 1 - ε]³`.
-/

@[expose] public noncomputable section

namespace Kane2017

open Real

/-- The left-hand side of inequality (4). -/
def lhs (a b c : ℝ) : ℝ :=
  (a * b * (1 - c)) ^ (1 / p) + (b * c * (1 - a)) ^ (1 / p) + (c * a * (1 - b)) ^ (1 / p)

/-- `L` is invariant under the cyclic shift `(a, b, c) ↦ (b, c, a)`: "similarly for `b` and `c`". -/
theorem lhs_cycle (a b c : ℝ) : lhs a b c = lhs b c a := by
  sorry

/-- `L` is continuous on `ℝ³`. -/
theorem continuous_lhs : Continuous fun t : ℝ × ℝ × ℝ => lhs t.1 t.2.1 t.2.2 := by
  sorry

/-- **The face `a = 0`** (`abc:face0`): `L(0, b, c) = (bc)^{1/p} ≤ 1`, with equality only at
`(0, 1, 1)`. -/
theorem face_zero {b c : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    lhs 0 b c = (b * c) ^ (1 / p) ∧ lhs 0 b c ≤ 1 ∧ (lhs 0 b c = 1 → b = 1 ∧ c = 1) := by
  sorry

/-- Near `(0, 1, 1)` (`abc:corner:le`): at `(α, 1 - β, 1 - γ)`, `L` is at most
`(αγ)^{1/p} + ((1 - β)(1 - γ)(1 - α))^{1/p} + (αβ)^{1/p}`. The paper writes "we can write the
left-hand side of (4) as" this expression: it is an upper bound, the terms of `L` being
`(α(1 - β)γ)^{1/p}` and `((1 - γ)αβ)^{1/p}`. -/
theorem corner_le {α β γ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) :
    lhs α (1 - β) (1 - γ) ≤
      (α * γ) ^ (1 / p) + ((1 - β) * (1 - γ) * (1 - α)) ^ (1 / p) + (α * β) ^ (1 / p) := by
  sorry

/-- (`abc:corner:prod`) For `α, β, γ` small enough, `(1 - β)(1 - γ)(1 - α) ≤ 1 - (α + β + γ)/2`: here, for
`α + β + γ ≤ 1`. -/
theorem corner_prod {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : α + β + γ ≤ 1) :
    (1 - β) * (1 - γ) * (1 - α) ≤ 1 - (α + β + γ) / 2 := by
  sorry

/-- (`abc:corner:concave`) By the concavity of `x ↦ x^{1/p}`:
`((1 - β)(1 - γ)(1 - α))^{1/p} ≤ 1 - (α + β + γ)/(2p)`, for `α + β + γ ≤ 1`. -/
theorem corner_concave {α β γ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hs : α + β + γ ≤ 1) :
    ((1 - β) * (1 - γ) * (1 - α)) ^ (1 / p) ≤ 1 - (α + β + γ) / (2 * p) := by
  sorry

/-- (`abc:corner:amgm`) By the arithmetic-geometric mean inequality:
`(αγ)^{1/p}, (αβ)^{1/p} ≤ (α + β + γ)^{2/p}`. -/
theorem corner_amgm {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    (α * γ) ^ (1 / p) ≤ (α + β + γ) ^ (2 / p) ∧ (α * β) ^ (1 / p) ≤ (α + β + γ) ^ (2 / p) := by
  sorry

/-- **Near `(0, 1, 1)`** (`abc:corner`): since `p < 2`, (4) holds when `α + β + γ` is small enough. -/
theorem corner : ∃ δ > 0, ∀ α β γ : ℝ, 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 → 0 ≤ γ → γ ≤ 1 →
    α + β + γ ≤ δ → lhs α (1 - β) (1 - γ) ≤ 1 := by
  sorry

/-- **The region `a ≤ ε`** (`abc:small`): by continuity, (4) holds when `a` is small enough. -/
theorem small : ∃ ε > 0, ∀ a b c : ℝ, 0 ≤ a → a ≤ ε → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
    lhs a b c ≤ 1 := by
  sorry

/-- The Cauchy-Schwarz inequality of the face `a = 1` (`bcp:cs`):
`(b(1 - c))^{1/2} + (c(1 - b))^{1/2} ≤ 1`. -/
theorem face_one_sqrt {b c : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (b * (1 - c)) ^ (1 / 2 : ℝ) + (c * (1 - b)) ^ (1 / 2 : ℝ) ≤ 1 := by
  sorry

/-- **Inequality (5)** (`bcp`): on the face `a = 1`, for `b, c > 0` (the paper: `b, c > ε`),
`(b(1 - c))^{1/p} + (c(1 - b))^{1/p} < 1`, since `1/p > 1/2`. -/
theorem face_one {b c : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1) :
    (b * (1 - c)) ^ (1 / p) + (c * (1 - b)) ^ (1 / p) < 1 := by
  sorry

/-- `L(1, b, c)` is the left-hand side of (5). -/
theorem lhs_one (b c : ℝ) : lhs 1 b c = (b * (1 - c)) ^ (1 / p) + (c * (1 - b)) ^ (1 / p) := by
  sorry

/-- **Outside `[ε, 1 - ε]³`** (`abc:large`): the faces `b = 1` and `c = 1` likewise, and by
continuity (4) holds at every point of `[0, 1]³` with a coordinate below `ε` or above `1 - ε`. -/
theorem outside : ∃ ε > 0, ε < 1 / 2 ∧ ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c →
    c ≤ 1 → (a < ε ∨ 1 - ε < a ∨ b < ε ∨ 1 - ε < b ∨ c < ε ∨ 1 - ε < c) → lhs a b c ≤ 1 := by
  sorry

end Kane2017
