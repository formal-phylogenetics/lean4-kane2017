module

public import Kane2017.Section1.Exponent
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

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

open Real Filter Topology

/-- The left-hand side of inequality (4). -/
def lhs (a b c : ℝ) : ℝ :=
  (a * b * (1 - c)) ^ (1 / p) + (b * c * (1 - a)) ^ (1 / p) + (c * a * (1 - b)) ^ (1 / p)

/-- `L` is invariant under the cyclic shift `(a, b, c) ↦ (b, c, a)`: "similarly for `b` and `c`". -/
theorem lhs_cycle (a b c : ℝ) : lhs a b c = lhs b c a := by
  unfold lhs
  ring

/-- `L` is continuous on `ℝ³`. -/
theorem continuous_lhs : Continuous fun t : ℝ × ℝ × ℝ => lhs t.1 t.2.1 t.2.2 := by
  have hq : (0 : ℝ) ≤ 1 / p := by have := p_pos; positivity
  unfold lhs
  refine ((Continuous.rpow_const ?_ fun _ => Or.inr hq).add
    (Continuous.rpow_const ?_ fun _ => Or.inr hq)).add
    (Continuous.rpow_const ?_ fun _ => Or.inr hq) <;> fun_prop

/-- **The face `a = 0`** (`abc:face0`): `L(0, b, c) = (bc)^{1/p} ≤ 1`, with equality only at
`(0, 1, 1)`. -/
theorem face_zero {b c : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    lhs 0 b c = (b * c) ^ (1 / p) ∧ lhs 0 b c ≤ 1 ∧ (lhs 0 b c = 1 → b = 1 ∧ c = 1) := by
  have hp := p_pos
  have hq : 1 / p ≠ 0 := by positivity
  have hL : lhs 0 b c = (b * c) ^ (1 / p) := by simp [lhs, Real.zero_rpow (inv_ne_zero hp.ne')]
  have hbc : 0 ≤ b * c := mul_nonneg hb hc
  have hbc1 : b * c ≤ 1 := by nlinarith
  refine ⟨hL, hL ▸ Real.rpow_le_one hbc hbc1 (by positivity), fun h => ?_⟩
  rw [hL] at h
  have h1 : b * c = 1 := by
    by_contra hne
    exact (Real.rpow_lt_one hbc (lt_of_le_of_ne hbc1 hne) (by positivity)).ne h
  constructor <;> nlinarith

/-- Near `(0, 1, 1)` (`abc:corner:le`): at `(α, 1 - β, 1 - γ)`, `L` is at most
`(αγ)^{1/p} + ((1 - β)(1 - γ)(1 - α))^{1/p} + (αβ)^{1/p}`. The paper writes "we can write the
left-hand side of (4) as" this expression: it is an upper bound, the terms of `L` being
`(α(1 - β)γ)^{1/p}` and `((1 - γ)αβ)^{1/p}`. -/
theorem corner_le {α β γ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) :
    lhs α (1 - β) (1 - γ) ≤
      (α * γ) ^ (1 / p) + ((1 - β) * (1 - γ) * (1 - α)) ^ (1 / p) + (α * β) ^ (1 / p) := by
  have hq : (0 : ℝ) ≤ 1 / p := by have := p_pos; positivity
  have h1β : 0 ≤ 1 - β := by linarith
  have h1γ : 0 ≤ 1 - γ := by linarith
  unfold lhs
  rw [sub_sub_cancel, sub_sub_cancel]
  -- the terms `(α(1 - β)γ)^{1/p}` and `((1 - γ)αβ)^{1/p}` are at most `(αγ)^{1/p}` and `(αβ)^{1/p}`
  refine add_le_add (add_le_add ?_ le_rfl) ?_
  · exact Real.rpow_le_rpow (mul_nonneg (mul_nonneg hα h1β) hγ)
      (by nlinarith [mul_nonneg (mul_nonneg hα hβ) hγ]) hq
  · exact Real.rpow_le_rpow (mul_nonneg (mul_nonneg h1γ hα) hβ)
      (by nlinarith [mul_nonneg (mul_nonneg hα hβ) hγ]) hq

/-- (`abc:corner:prod`) For `α, β, γ` small enough, `(1 - β)(1 - γ)(1 - α) ≤ 1 - (α + β + γ)/2`: here, for
`α + β + γ ≤ 1`. -/
theorem corner_prod {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : α + β + γ ≤ 1) :
    (1 - β) * (1 - γ) * (1 - α) ≤ 1 - (α + β + γ) / 2 := by
  have hs0 : 0 ≤ α + β + γ := by linarith
  nlinarith [mul_nonneg hα hβ, mul_nonneg hβ hγ, mul_nonneg hα hγ,
    mul_nonneg (mul_nonneg hα hβ) hγ, mul_nonneg hs0 (sub_nonneg.2 hs), sq_nonneg α, sq_nonneg β,
    sq_nonneg γ]

/-- (`abc:corner:concave`) By the concavity of `x ↦ x^{1/p}`:
`((1 - β)(1 - γ)(1 - α))^{1/p} ≤ 1 - (α + β + γ)/(2p)`, for `α + β + γ ≤ 1`. -/
theorem corner_concave {α β γ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hs : α + β + γ ≤ 1) :
    ((1 - β) * (1 - γ) * (1 - α)) ^ (1 / p) ≤ 1 - (α + β + γ) / (2 * p) := by
  have hp := p_pos
  have hp1 : 1 ≤ p := by linarith [three_halves_lt_p]
  have hx0 : 0 ≤ (1 - β) * (1 - γ) * (1 - α) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  calc ((1 - β) * (1 - γ) * (1 - α)) ^ (1 / p) ≤ (1 + -((α + β + γ) / 2)) ^ (1 / p) := by
        refine Real.rpow_le_rpow hx0 ?_ (by positivity)
        have := corner_prod hα hβ hγ hs
        linarith
    -- the concavity of `x ↦ x^{1/p}`, `1/p ≤ 1`: its graph lies below its tangent at `x = 1`
    _ ≤ 1 + 1 / p * -((α + β + γ) / 2) :=
        rpow_one_add_le_one_add_mul_self (by linarith) (by positivity)
          ((div_le_one hp).2 hp1)
    _ = 1 - (α + β + γ) / (2 * p) := by field_simp; ring

/-- (`abc:corner:amgm`) By the arithmetic-geometric mean inequality:
`(αγ)^{1/p}, (αβ)^{1/p} ≤ (α + β + γ)^{2/p}`. -/
theorem corner_amgm {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    (α * γ) ^ (1 / p) ≤ (α + β + γ) ^ (2 / p) ∧ (α * β) ^ (1 / p) ≤ (α + β + γ) ^ (2 / p) := by
  have hp := p_pos
  have hs : 0 ≤ α + β + γ := by linarith
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ α + β + γ →
      (x * y) ^ (1 / p) ≤ (α + β + γ) ^ (2 / p) := by
    intro x y hx hy hxy
    rw [show 2 / p = 2 * (1 / p) by ring, Real.rpow_mul hs, Real.rpow_two]
    refine Real.rpow_le_rpow (mul_nonneg hx hy) ?_ (by positivity)
    -- the arithmetic-geometric mean inequality `xy ≤ ((x + y)/2)²`, and `x + y ≤ α + β + γ`
    have hamgm : x * y ≤ ((x + y) / 2) ^ 2 := by nlinarith [sq_nonneg (x - y)]
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (add_nonneg (add_nonneg hx hy) hs)]
  exact ⟨key α γ hα hγ (by linarith), key α β hα hβ (by linarith)⟩

/-- **Near `(0, 1, 1)`** (`abc:corner`): since `p < 2`, (4) holds when `α + β + γ` is small enough. -/
theorem corner : ∃ δ > 0, ∀ α β γ : ℝ, 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 → 0 ≤ γ → γ ≤ 1 →
    α + β + γ ≤ δ → lhs α (1 - β) (1 - γ) ≤ 1 := by
  have hp := p_pos
  have hp2 := p_lt_two
  -- `2/p = 1 + e` with `e > 0`, as `p < 2`; `δ = (1/8)^{1/e}`
  have he0 : 0 < 2 / p - 1 := by rw [sub_pos, lt_div_iff₀ hp]; linarith
  refine ⟨(1 / 8) ^ (1 / (2 / p - 1)), by positivity,
    fun α β γ hα hα1 hβ hβ1 hγ hγ1 hs => ?_⟩
  have hδ1 : (1 / 8 : ℝ) ^ (1 / (2 / p - 1)) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have hs1 : α + β + γ ≤ 1 := hs.trans hδ1
  have hs0 : 0 ≤ α + β + γ := by linarith
  have hse : (α + β + γ) ^ (2 / p - 1) ≤ 1 / 8 := by
    calc (α + β + γ) ^ (2 / p - 1) ≤ ((1 / 8 : ℝ) ^ (1 / (2 / p - 1))) ^ (2 / p - 1) :=
          Real.rpow_le_rpow hs0 hs he0.le
      _ = 1 / 8 := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel he0.ne', Real.rpow_one]
  -- `2 (α + β + γ)^{2/p} ≤ (α + β + γ)/4 ≤ (α + β + γ)/(2p)`
  have h2p : (α + β + γ) ^ (2 / p) ≤ (α + β + γ) / 8 := by
    rw [show 2 / p = 1 + (2 / p - 1) by ring, Real.rpow_add' hs0 (by linarith), Real.rpow_one]
    nlinarith
  have h4 : (α + β + γ) / 4 ≤ (α + β + γ) / (2 * p) :=
    div_le_div_of_nonneg_left hs0 (by positivity) (by linarith)
  have hA := corner_amgm hα hβ hγ
  have hC := corner_concave hα hα1 hβ hβ1 hγ hγ1 hs1
  have hL := corner_le hα hα1 hβ hβ1 hγ hγ1
  linarith [hA.1, hA.2]

/-- The continuity argument: if `L(x₀, y) < 1` for every `y` in a compact set `K ⊆ ℝ²`, then
`L(a, y) < 1` for every `y ∈ K` and every `a` close enough to `x₀`. -/
private theorem bd_tube {x₀ : ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (h : ∀ y ∈ K, lhs x₀ y.1 y.2 < 1) :
    ∃ ε > 0, ∀ a, |a - x₀| < ε → ∀ y ∈ K, lhs a y.1 y.2 < 1 := by
  have hU : IsOpen {z : ℝ × ℝ × ℝ | lhs z.1 z.2.1 z.2.2 < 1} :=
    isOpen_lt continuous_lhs continuous_const
  have hev : ∀ᶠ a in 𝓝 x₀, ∀ y ∈ K, lhs a y.1 y.2 < 1 :=
    hK.eventually_forall_of_forall_eventually (P := fun a y => lhs a y.1 y.2 < 1)
      fun y hy => hU.mem_nhds (h y hy)
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨ε, hε, fun a ha => hε' (by rwa [Real.dist_eq])⟩

/-- **The region `a ≤ ε`** (`abc:small`): by continuity, (4) holds when `a` is small enough. -/
theorem small : ∃ ε > 0, ∀ a b c : ℝ, 0 ≤ a → a ≤ ε → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
    lhs a b c ≤ 1 := by
  obtain ⟨δ, hδ, hcorner⟩ := corner
  -- the part `K` of the face `a = 0` away from `(0, 1, 1)`, where `L < 1` by `face_zero`
  have hK : IsCompact ((Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∩ {y : ℝ × ℝ | δ / 2 ≤ (1 - y.1) + (1 - y.2)}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const (by fun_prop))
  obtain ⟨ρ, hρ, hρ'⟩ := bd_tube hK (x₀ := 0) (by
    rintro ⟨b, c⟩ ⟨⟨⟨hb, hb1⟩, hc, hc1⟩, hbc⟩
    obtain ⟨-, hle, heq⟩ := face_zero hb hb1 hc hc1
    refine lt_of_le_of_ne hle fun h => ?_
    obtain ⟨rfl, rfl⟩ := heq h
    simp only [Set.mem_ofPred_eq, sub_self, add_zero] at hbc
    linarith)
  have hε : 0 < min (ρ / 2) (min (δ / 2) 1) := lt_min (by positivity) (lt_min (by positivity) one_pos)
  refine ⟨min (ρ / 2) (min (δ / 2) 1), hε, fun a b c ha haε hb hb1 hc hc1 => ?_⟩
  have h1 := min_le_left (ρ / 2) (min (δ / 2) 1)
  have h2 := (min_le_right (ρ / 2) (min (δ / 2) 1)).trans (min_le_left (δ / 2) 1)
  have h3 := (min_le_right (ρ / 2) (min (δ / 2) 1)).trans (min_le_right (δ / 2) 1)
  by_cases hbc : δ / 2 ≤ (1 - b) + (1 - c)
  · -- away from `(0, 1, 1)`: by continuity from the face `a = 0`
    refine (hρ' a ?_ (b, c) ⟨⟨⟨hb, hb1⟩, hc, hc1⟩, hbc⟩).le
    rw [sub_zero, abs_of_nonneg ha]
    linarith
  · -- near `(0, 1, 1)`: `corner` with `(α, β, γ) = (a, 1 - b, 1 - c)`
    push Not at hbc
    have := hcorner a (1 - b) (1 - c) ha (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
    simpa only [sub_sub_cancel] using this

/-- The Cauchy-Schwarz inequality of the face `a = 1` (`bcp:cs`):
`(b(1 - c))^{1/2} + (c(1 - b))^{1/2} ≤ 1`. -/
theorem face_one_sqrt {b c : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (b * (1 - c)) ^ (1 / 2 : ℝ) + (c * (1 - b)) ^ (1 / 2 : ℝ) ≤ 1 := by
  have h1b : 0 ≤ 1 - b := by linarith
  have h1c : 0 ≤ 1 - c := by linarith
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul hb, Real.sqrt_mul hc]
  -- Cauchy-Schwarz: `b^{1/2}(1 - c)^{1/2} + (1 - b)^{1/2}c^{1/2}`
  -- `≤ (b + (1 - b))^{1/2}((1 - c) + c)^{1/2} = 1`
  have hCS := Real.sum_sqrt_mul_sqrt_le Finset.univ (f := ![b, 1 - b]) (g := ![1 - c, c])
    (fun i => by fin_cases i <;> simp [hb, h1b]) (fun i => by fin_cases i <;> simp [hc, h1c])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel,
    sub_add_cancel, Real.sqrt_one, mul_one] at hCS
  rw [mul_comm √c]
  exact hCS

/-- **Inequality (5)** (`bcp`): on the face `a = 1`, for `b, c > 0` (the paper: `b, c > ε`),
`(b(1 - c))^{1/p} + (c(1 - b))^{1/p} < 1`, since `1/p > 1/2`. -/
theorem face_one {b c : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1) :
    (b * (1 - c)) ^ (1 / p) + (c * (1 - b)) ^ (1 / p) < 1 := by
  have hp := p_pos
  have hq : 1 / 2 < 1 / p := one_div_lt_one_div_of_lt hp p_lt_two
  have hCS := face_one_sqrt hb.le hb1 hc.le hc1
  -- each base lies in `[0, 1)`; there `z^{1/p} ≤ z^{1/2}`, strictly for `z > 0`, as `1/p > 1/2`
  have key : ∀ z : ℝ, 0 ≤ z → z < 1 →
      z ^ (1 / p) ≤ z ^ (1 / 2 : ℝ) ∧ (0 < z → z ^ (1 / p) < z ^ (1 / 2 : ℝ)) := fun z hz hz1 =>
    ⟨Real.rpow_le_rpow_of_exponent_ge' hz hz1.le (by norm_num) hq.le,
      fun hz0 => Real.rpow_lt_rpow_of_exponent_gt hz0 hz1 hq⟩
  have hx0 : 0 ≤ b * (1 - c) := mul_nonneg hb.le (by linarith)
  have hy0 : 0 ≤ c * (1 - b) := mul_nonneg hc.le (by linarith)
  have hx1 : b * (1 - c) < 1 := by nlinarith
  have hy1 : c * (1 - b) < 1 := by nlinarith
  rcases hx0.eq_or_lt with hx | hx
  · rcases hy0.eq_or_lt with hy | hy
    · rw [← hx, ← hy, Real.zero_rpow (by positivity)]
      norm_num
    · linarith [(key _ hx0 hx1).1, (key _ hy0 hy1).2 hy]
  · linarith [(key _ hx0 hx1).2 hx, (key _ hy0 hy1).1]

/-- `L(1, b, c)` is the left-hand side of (5). -/
theorem lhs_one (b c : ℝ) : lhs 1 b c = (b * (1 - c)) ^ (1 / p) + (c * (1 - b)) ^ (1 / p) := by
  have hp := p_pos
  simp [lhs, Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Near the face `a = 1`, by continuity from (5): for `ε₀ > 0`, `L(a, b, c) < 1` when `a` is close
enough to `1` and `b, c ∈ [ε₀, 1]`. -/
private theorem bd_near_one {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε₁ > 0, ∀ a b c : ℝ, 1 - ε₁ < a → a ≤ 1 → ε₀ ≤ b → b ≤ 1 → ε₀ ≤ c → c ≤ 1 →
      lhs a b c < 1 := by
  obtain ⟨ε₁, hε₁, h⟩ := bd_tube (isCompact_Icc.prod isCompact_Icc) (x₀ := 1)
    (K := Set.Icc ε₀ 1 ×ˢ Set.Icc ε₀ 1) (by
      rintro ⟨b, c⟩ ⟨⟨hb, hb1⟩, hc, hc1⟩
      rw [lhs_one]
      exact face_one (by linarith) hb1 (by linarith) hc1)
  refine ⟨ε₁, hε₁, fun a b c ha ha1 hb hb1 hc hc1 => h a ?_ (b, c) ⟨⟨hb, hb1⟩, hc, hc1⟩⟩
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- **Outside `[ε, 1 - ε]³`** (`abc:large`): the faces `b = 1` and `c = 1` likewise, and by
continuity (4) holds at every point of `[0, 1]³` with a coordinate below `ε` or above `1 - ε`. -/
theorem outside : ∃ ε > 0, ε < 1 / 2 ∧ ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c →
    c ≤ 1 → (a < ε ∨ 1 - ε < a ∨ b < ε ∨ 1 - ε < b ∨ c < ε ∨ 1 - ε < c) → lhs a b c ≤ 1 := by
  obtain ⟨ε₀, hε₀, hsmall⟩ := small
  -- `small` and, by `lhs_cycle`, the same for `b` and `c`
  have hsmall' : ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      (a ≤ ε₀ ∨ b ≤ ε₀ ∨ c ≤ ε₀) → lhs a b c ≤ 1 := by
    intro a b c ha ha1 hb hb1 hc hc1 h
    rcases h with h | h | h
    · exact hsmall a b c ha h hb hb1 hc hc1
    · rw [lhs_cycle]
      exact hsmall b c a hb h hc hc1 ha ha1
    · rw [lhs_cycle, lhs_cycle]
      exact hsmall c a b hc h ha ha1 hb hb1
  -- near the face `a = 1`, and by `lhs_cycle` near the faces `b = 1` and `c = 1`
  obtain ⟨ε₁, hε₁, hone⟩ := bd_near_one hε₀
  have hone' : ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      (1 - ε₁ < a ∨ 1 - ε₁ < b ∨ 1 - ε₁ < c) → lhs a b c ≤ 1 := by
    intro a b c ha ha1 hb hb1 hc hc1 h
    by_cases hsm : a ≤ ε₀ ∨ b ≤ ε₀ ∨ c ≤ ε₀
    · exact hsmall' a b c ha ha1 hb hb1 hc hc1 hsm
    push Not at hsm
    obtain ⟨ha0, hb0, hc0⟩ := hsm
    rcases h with h | h | h
    · exact (hone a b c h ha1 hb0.le hb1 hc0.le hc1).le
    · rw [lhs_cycle]
      exact (hone b c a h hb1 hc0.le hc1 ha0.le ha1).le
    · rw [lhs_cycle, lhs_cycle]
      exact (hone c a b h hc1 ha0.le ha1 hb0.le hb1).le
  have h1 := (min_le_left (min ε₀ ε₁) (1 / 4)).trans (min_le_left ε₀ ε₁)
  have h2 := (min_le_left (min ε₀ ε₁) (1 / 4)).trans (min_le_right ε₀ ε₁)
  have h3 := min_le_right (min ε₀ ε₁) (1 / 4)
  refine ⟨min (min ε₀ ε₁) (1 / 4), lt_min (lt_min hε₀ hε₁) (by norm_num), by linarith,
    fun a b c ha ha1 hb hb1 hc hc1 h => ?_⟩
  rcases h with h | h | h | h | h | h
  · exact hsmall' a b c ha ha1 hb hb1 hc hc1 (Or.inl (by linarith))
  · exact hone' a b c ha ha1 hb hb1 hc hc1 (Or.inl (by linarith))
  · exact hsmall' a b c ha ha1 hb hb1 hc hc1 (Or.inr (Or.inl (by linarith)))
  · exact hone' a b c ha ha1 hb hb1 hc hc1 (Or.inr (Or.inl (by linarith)))
  · exact hsmall' a b c ha ha1 hb hb1 hc hc1 (Or.inr (Or.inr (by linarith)))
  · exact hone' a b c ha ha1 hb hb1 hc hc1 (Or.inr (Or.inr (by linarith)))

end Kane2017
