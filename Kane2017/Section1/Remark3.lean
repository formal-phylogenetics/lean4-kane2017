module

public import Kane2017.Section1.Cube
public import Kane2017.External.Young.Young

/-!
# Kane, Tao 2017: Remark 3, Young's inequality

"Young's convolution inequality establishes (3) with `p` replaced by `3/2` (or any exponent less than
`3/2`). This corresponds to the trivial bound (2)."
-/

@[expose] public noncomputable section

namespace Kane2017

open Finset

/-- **Remark 3** (`rem:young`): by Young's inequality, (3) holds with `3/2` in place of `p`. -/
theorem remark3 {n : ℕ} (f g h : Kane2017Challenge.Cube n → ℝ) :
    Kane2017Challenge.conv f g h (Kane2017Challenge.ones n) ≤
      Kane2017Challenge.lpNorm (3 / 2) f * Kane2017Challenge.lpNorm (3 / 2) g *
        Kane2017Challenge.lpNorm (3 / 2) h := by
  sorry

/-- **Remark 3** (`rem:young:lt`): (3) holds with any exponent `q ∈ (0, 3/2]` in place of `p`. -/
theorem remark3_le {n : ℕ} {q : ℝ} (hq : 0 < q) (hq2 : q ≤ 3 / 2) (f g h : Kane2017Challenge.Cube n → ℝ) :
    Kane2017Challenge.conv f g h (Kane2017Challenge.ones n) ≤
      Kane2017Challenge.lpNorm q f * Kane2017Challenge.lpNorm q g * Kane2017Challenge.lpNorm q h := by
  sorry

/-- **Remark 3** (`rem:young:triv`): Young's inequality applied to the indicator functions of the
proof of Theorem 1 gives the trivial bound (2), `|X|^{3/(3/2)} = |X|²`. -/
theorem remark3_trivial {n : ℕ} (X : Finset (Finset (Fin n))) :
    (#(partitionTriples X) : ℝ) ≤ (#X : ℝ) ^ (3 / (3 / 2 : ℝ)) ∧ (#X : ℝ) ^ (3 / (3 / 2 : ℝ)) = (#X : ℝ) ^ 2 := by
  sorry

end Kane2017
