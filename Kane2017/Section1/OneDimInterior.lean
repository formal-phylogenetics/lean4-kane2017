module

public import Kane2017.Section1.OneDimBoundary
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Kane, Tao 2017: inequality (4) in the interior, the critical points

The second part of the paper's proof of (4) (Section 1): on `[ε, 1 - ε]³`, the change of variables
`x = ((1 - a)/a)^{1/p}` turns (4) into inequality (7),
`F(x, y, z) = f(x) + f(y) + f(z) - p log(x + y + z) ≥ 0`, `f(z) = log(1 + zᵖ)`, on a compact box
(6); by compactness it suffices to check (7) at the critical points (8),
`x + x^{1-p} = y + y^{1-p} = z + z^{1-p} = x + y + z`. The function `φ(x) = x + x^{1-p}` takes each value
at most twice, so two coordinates agree; with `x = y`, `u = x^{-p}` solves (9),
`u = 1 + (u/2)^{1/(p-1)}`, whose solutions are `u = 2` and one `u > 2`.
-/

@[expose] public noncomputable section

namespace Kane2017

open Real

/-- `f(z) = log(1 + zᵖ)` (Section 1, after (7)). -/
def fK (z : ℝ) : ℝ := log (1 + z ^ p)

/-- The left-hand side of (7): `F(x, y, z) = f(x) + f(y) + f(z) - p log(x + y + z)`. -/
def Fp (x y z : ℝ) : ℝ := fK x + fK y + fK z - p * log (x + y + z)

/-- `φ(x) = x + x^{1-p}` (Section 1, (8)). -/
def phi (x : ℝ) : ℝ := x + x ^ (1 - p)

/-- The right-hand side of (9): `g(u) = 1 + (u/2)^{1/(p-1)}`. -/
def gU (u : ℝ) : ℝ := 1 + (u / 2) ^ (1 / (p - 1))

/-- The change of variables `x = ((1 - a)/a)^{1/p}`. -/
def xOf (a : ℝ) : ℝ := ((1 - a) / a) ^ (1 / p)

/-- A critical point of `F`, condition (8). -/
def IsCrit (x y z : ℝ) : Prop :=
  phi x = x + y + z ∧ phi y = x + y + z ∧ phi z = x + y + z

/-- `f : (0, ∞) → (0, ∞)` (`f:pos`). -/
theorem fK_pos {z : ℝ} (hz : 0 < z) : 0 < fK z := by
  sorry

/-- The inverse of the change of variables: `a = 1/(1 + xᵖ)`, so `f(x) = -log a`. -/
theorem xOf_inv {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    0 < xOf a ∧ 1 / (1 + xOf a ^ p) = a ∧ fK (xOf a) = -log a := by
  sorry

/-- The change of variables is onto `(0, ∞)`. -/
theorem xOf_surj {x : ℝ} (hx : 0 < x) : 0 < 1 / (1 + x ^ p) ∧ 1 / (1 + x ^ p) < 1 ∧
    xOf (1 / (1 + x ^ p)) = x := by
  sorry

/-- **(4) rewritten** (`abc:rewrite`): for `a, b, c ∈ (0, 1)`, (4) is
`((1-c)/c)^{1/p} + ((1-a)/a)^{1/p} + ((1-b)/b)^{1/p} ≤ (abc)^{-1/p}`. -/
theorem rewrite_sum {a b c : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c)
    (hc1 : c < 1) :
    lhs a b c ≤ 1 ↔ xOf c + xOf a + xOf b ≤ (a * b * c) ^ (-(1 / p)) := by
  sorry

/-- **(4) as (7)** (`fpx:rewrite`): for `a, b, c ∈ (0, 1)`, (4) holds if and only if
`F(x, y, z) ≥ 0` at `x = ((1-a)/a)^{1/p}`, `y = ((1-b)/b)^{1/p}`, `z = ((1-c)/c)^{1/p}`. -/
theorem rewrite_F {a b c : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c)
    (hc1 : c < 1) : lhs a b c ≤ 1 ↔ 0 ≤ Fp (xOf a) (xOf b) (xOf c) := by
  sorry

/-- **The region (6)** (`xyz`): for `ε < 1/2` and `a ∈ [ε, 1 - ε]`, `x = ((1-a)/a)^{1/p}` lies between
`(ε/(1-ε))^p` and `((1-ε)/ε)^p`. -/
theorem xOf_mem_six {ε a : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (ha : ε ≤ a) (ha1 : a ≤ 1 - ε) :
    (ε / (1 - ε)) ^ p ≤ xOf a ∧ xOf a ≤ ((1 - ε) / ε) ^ p := by
  sorry

/-- The image of `[ε, 1 - ε]` under the change of variables is `[(ε/(1-ε))^{1/p}, ((1-ε)/ε)^{1/p}]`,
inside the box (6). -/
theorem xOf_mem {ε a : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (ha : ε ≤ a) (ha1 : a ≤ 1 - ε) :
    (ε / (1 - ε)) ^ (1 / p) ≤ xOf a ∧ xOf a ≤ ((1 - ε) / ε) ^ (1 / p) := by
  sorry

/-- `f'(z) = p z^{p-1}/(1 + zᵖ) = p/(z + z^{1-p})` (`xyo:deriv`). -/
theorem hasDerivAt_fK {z : ℝ} (hz : 0 < z) : HasDerivAt fK (p / (z + z ^ (1 - p))) z := by
  sorry

/-- **The critical points** (`xyo`): at a point of `(0, ∞)³` where each partial derivative of `F`
vanishes, `f'(x) = f'(y) = f'(z) = p/(x + y + z)`, which is (8). -/
theorem isCrit_of_partials {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h₁ : HasDerivAt (fun t => Fp t y z) 0 x) (h₂ : HasDerivAt (fun t => Fp x t z) 0 y)
    (h₃ : HasDerivAt (fun t => Fp x y t) 0 z) : IsCrit x y z := by
  sorry

/-- **Compactness** (`fpx`): on a box `[lo, hi]³` of `(0, ∞)³`, if `F ≥ 0` on the boundary of the
box and at every critical point inside it, then `F ≥ 0` on the box. -/
theorem nonneg_of_crit {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo ≤ hi)
    (hbd : ∀ x y z, x ∈ Set.Icc lo hi → y ∈ Set.Icc lo hi → z ∈ Set.Icc lo hi →
      (x = lo ∨ x = hi ∨ y = lo ∨ y = hi ∨ z = lo ∨ z = hi) → 0 ≤ Fp x y z)
    (hcrit : ∀ x y z, x ∈ Set.Ioo lo hi → y ∈ Set.Ioo lo hi → z ∈ Set.Ioo lo hi →
      IsCrit x y z → 0 ≤ Fp x y z) :
    ∀ x y z, x ∈ Set.Icc lo hi → y ∈ Set.Icc lo hi → z ∈ Set.Icc lo hi → 0 ≤ Fp x y z := by
  sorry

/-- **The shape of `φ`** (`phi:anti`): `φ(x) = x + x^{1-p}` decreases on `(0, (p-1)^{1/p}]` and
increases on `[(p-1)^{1/p}, ∞)`. The paper says the reverse ("increasing for `x < (p-1)^{1/p}` and
decreasing for `x > (p-1)^{1/p}`"); its conclusion, that `φ` takes each value at most twice, holds. -/
theorem phi_strictAntiOn : StrictAntiOn phi (Set.Ioc 0 ((p - 1) ^ (1 / p))) := by
  sorry

/-- (`phi:mono`) `φ` increases on `[(p-1)^{1/p}, ∞)`. -/
theorem phi_strictMonoOn : StrictMonoOn phi (Set.Ici ((p - 1) ^ (1 / p))) := by
  sorry

/-- (`phi:shape`) `φ` takes each value at most twice: by the pigeonhole principle, two of three
points of `(0, ∞)` with the same value of `φ` are equal. -/
theorem phi_two_of_three {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxy : phi x = phi y)
    (hyz : phi y = phi z) : x = y ∨ y = z ∨ x = z := by
  sorry

/-- **Equation (9)** (`up`): at a critical point `(x, x, z)`, `x^{1-p} = x + z`, `z^{1-p} = 2x`,
`x^{1-p} = x + (2x)^{1/(1-p)}`, `x^{-p} = 1 + 2^{1/(1-p)} x^{p/(1-p)}`, and `u = x^{-p}` solves
`u = 1 + (u/2)^{1/(p-1)}`. -/
theorem up_of_crit {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (h : IsCrit x x z) :
    x ^ (1 - p) = x + z ∧ z ^ (1 - p) = 2 * x ∧ x ^ (1 - p) = x + (2 * x) ^ (1 / (1 - p)) ∧
      x ^ (-p) = 1 + 2 ^ (1 / (1 - p)) * x ^ (p / (1 - p)) ∧ gU (x ^ (-p)) = x ^ (-p) := by
  sorry

/-- (`up:convex`) `u ↦ 1 + (u/2)^{1/(p-1)}` is convex on `[0, ∞)`. -/
theorem gU_convexOn : ConvexOn ℝ (Set.Ici 0) gU := by
  sorry

/-- (`up:values`) `g(2) = 2`, and `g(0) = 1`: the paper says `0` at `u = 0`. -/
theorem gU_two_zero : gU 2 = 2 ∧ gU 0 = 1 := by
  sorry

/-- (`up:large`) `g(u) > u` for `u` large enough. -/
theorem gU_large : ∃ U, ∀ u, U ≤ u → u < gU u := by
  sorry

/-- **The solutions of (9)** (`up:roots`): exactly two in `[0, ∞)`, `u = 2` and one `u > 2`. -/
theorem up_roots : ∃ u₂, 2 < u₂ ∧ gU u₂ = u₂ ∧ ∀ u, 0 ≤ u → gU u = u → u = 2 ∨ u = u₂ := by
  sorry

/-- **The critical points with `x = y`** (`crit:values`): two, `(2^{-1/p}, 2^{-1/p}, 2^{-1/p})` and
`(x₁, x₁, z₁)` with `x₁ = u₂^{-1/p}`, `z₁ = (2x₁)^{1/(1-p)}`, `u₂ > 2` the second solution of (9). -/
theorem crit_xx : ∃ u₂, 2 < u₂ ∧ gU u₂ = u₂ ∧ ∀ x z, 0 < x → 0 < z →
    (IsCrit x x z ↔ (x = 2 ^ (-(1 / p)) ∧ z = 2 ^ (-(1 / p))) ∨
      (x = u₂ ^ (-(1 / p)) ∧ z = (2 * u₂ ^ (-(1 / p))) ^ (1 / (1 - p)))) := by
  sorry

/-- **The first critical point** (`crit:first`): `f(2^{-1/p}) = log(3/2)`, and (7) vanishes there,
since `p = log(27/4)/log 3`. -/
theorem crit_first : fK (2 ^ (-(1 / p))) = log (3 / 2) ∧
    Fp (2 ^ (-(1 / p))) (2 ^ (-(1 / p))) (2 ^ (-(1 / p))) = 0 := by
  sorry

/-- At a critical point `(x, x, z)` with `u = x^{-p}`, (7) is `(3 - p) log(1 + u) - log(2u)`. -/
theorem Fp_crit_eq {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (h : IsCrit x x z) :
    Fp x x z = (3 - p) * log (1 + x ^ (-p)) - log (2 * x ^ (-p)) := by
  sorry

end Kane2017
