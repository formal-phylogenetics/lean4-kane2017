module

public import Kane2017.Section2.Numerics

/-!
# Kane, Tao 2017: Lemma 8, the elementary inequality

Lemma 8: for `a₀, a₁ ≥ 0`, `a₀ᵖ + 4(a₀a₁)^{p/2} + a₁ᵖ ≤ (a₀ + a₁)ᵖ`, `p = log₂ 6`, by the paper's proof
(`Kane2017.Section2.Elementary`, `Kane2017.Section2.Numerics`).
-/

@[expose] public noncomputable section

namespace Kane2017

open Real Filter Topology

/-- (`elem:scale`) By symmetry and scaling, Lemma 8 follows from `x^p + 4x^{p/2} + 1 ≤ (1 + x)^p` on
`[0, 1]`. -/
theorem lemma8_of_unit (h : ∀ x, 0 ≤ x → x ≤ 1 → elemN x ≤ (1 + x) ^ pE) {a₀ a₁ : ℝ}
    (h₀ : 0 ≤ a₀) (h₁ : 0 ≤ a₁) :
    a₀ ^ pE + 4 * (a₀ * a₁) ^ (pE / 2) + a₁ ^ pE ≤ (a₀ + a₁) ^ pE := by
  have hp2 := el_two_lt_pE
  -- the case `a₀ ≤ a₁`
  have key : ∀ b₀ b₁ : ℝ, 0 ≤ b₀ → b₀ ≤ b₁ →
      b₀ ^ pE + 4 * (b₀ * b₁) ^ (pE / 2) + b₁ ^ pE ≤ (b₀ + b₁) ^ pE := by
    intro b₀ b₁ hb₀ hb
    rcases (hb₀.trans hb).lt_or_eq with hb₁ | hb₁
    · -- scaling: `b₀ = x b₁` with `x ∈ [0, 1]`, and both sides are homogeneous of degree `p`
      set x := b₀ / b₁ with hx
      have hb₀x : b₀ = x * b₁ := by rw [hx, div_mul_cancel₀ _ hb₁.ne']
      have hx0 : 0 ≤ x := div_nonneg hb₀ hb₁.le
      have hx1 : x ≤ 1 := (div_le_one hb₁).2 hb
      have hsq : (b₁ * b₁) ^ (pE / 2) = b₁ ^ pE := by
        rw [Real.mul_rpow hb₁.le hb₁.le, ← Real.rpow_add hb₁]
        ring_nf
      have hN : b₀ ^ pE + 4 * (b₀ * b₁) ^ (pE / 2) + b₁ ^ pE = b₁ ^ pE * elemN x := by
        rw [hb₀x, mul_assoc, Real.mul_rpow hx0 hb₁.le, Real.mul_rpow hx0 (by positivity), hsq,
          elemN]
        ring
      have hR : (b₀ + b₁) ^ pE = b₁ ^ pE * (1 + x) ^ pE := by
        rw [hb₀x, show x * b₁ + b₁ = b₁ * (1 + x) by ring, Real.mul_rpow hb₁.le (by linarith)]
      rw [hN, hR]
      exact mul_le_mul_of_nonneg_left (h x hx0 hx1) (by positivity)
    · -- the case `b₀ = b₁ = 0`
      subst hb₁
      have hb₀0 : b₀ = 0 := le_antisymm hb hb₀
      subst hb₀0
      rw [mul_zero, add_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
      norm_num
  -- by symmetry, `a₀ ≤ a₁` or `a₁ ≤ a₀`
  rcases le_total a₀ a₁ with h01 | h10
  · exact key a₀ a₁ h₀ h01
  · have := key a₁ a₀ h₁ h10
    rw [mul_comm a₁ a₀, add_comm a₁ a₀] at this
    linarith

/-- **Lemma 8** (`elem`). For `a₀, a₁ ≥ 0`, `a₀ᵖ + 4(a₀a₁)^{p/2} + a₁ᵖ ≤ (a₀ + a₁)ᵖ`, `p = log₂ 6`. -/
theorem lemma8 {a₀ a₁ : ℝ} (h₀ : 0 ≤ a₀) (h₁ : 0 ≤ a₁) :
    a₀ ^ pE + 4 * (a₀ * a₁) ^ (pE / 2) + a₁ ^ pE ≤ (a₀ + a₁) ^ pE := by
  refine lemma8_of_unit (fun x hx0 hx1 => ?_) h₀ h₁
  -- the inequality holds near `0` and near `1`
  obtain ⟨-, -, δ₀, hδ₀, hzero⟩ := elem_near_zero
  obtain ⟨δ₁, hδ₁, hone⟩ := elem_near_one
  -- the ratio `R(t) = N(t)/(1 + t)^p`; `R ≤ 1` is the claim, as `(1 + t)^p > 0`
  set R : ℝ → ℝ := fun t => elemN t / (1 + t) ^ pE with hR
  have hden : ∀ t : ℝ, 0 ≤ t → 0 < (1 + t) ^ pE := fun t ht =>
    Real.rpow_pos_of_pos (by linarith) _
  have hR1 : ∀ t, 0 ≤ t → (1 < R t ↔ (1 + t) ^ pE < elemN t) := fun t ht => one_lt_div (hden t ht)
  by_contra hlt
  have hRx : 1 < R x := (hR1 x hx0).2 (not_le.1 hlt)
  -- so `x` lies in the middle interval `(δ₀, 1 - δ₁)`
  have hxa : δ₀ < x := lt_of_not_ge fun h => hlt (hzero x hx0 h)
  have hxb : x < 1 - δ₁ := lt_of_not_ge fun h => hlt (hone x (by linarith) hx1)
  -- `R` is continuous on the compact middle interval and attains its maximum at some `c`
  have hcont : ContinuousOn R (Set.Icc δ₀ (1 - δ₁)) :=
    el_continuous_N.continuousOn.div
      ((continuous_const.add continuous_id).rpow_const fun t => Or.inr (by
        linarith [el_two_lt_pE])).continuousOn
      fun t ht => (hden t (hδ₀.le.trans ht.1)).ne'
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hxa.le, hxb.le⟩ hcont
  have hc0 : 0 < c := hδ₀.trans_le hc.1
  have hRc : 1 < R c := hRx.trans_le (hmax ⟨hxa.le, hxb.le⟩)
  -- `R ≤ 1` at the ends of the middle interval, so `c` is interior: a critical point of `R`
  have hca : δ₀ < c := lt_of_not_ge fun h => ((hR1 c hc0.le).1 hRc).not_ge (hzero c hc0.le h)
  have hcb : c < 1 - δ₁ :=
    lt_of_not_ge fun h => ((hR1 c hc0.le).1 hRc).not_ge (hone c h (by linarith [hc.2]))
  have hloc : IsLocalMax R c := hmax.isLocalMax (Icc_mem_nhds hca hcb)
  have hderiv := (el_hasDerivAt_N hc0).div (el_hasDerivAt_R (by linarith))
    (hden c hc0.le).ne'
  have h0 := hloc.hasDerivAt_eq_zero hderiv
  rw [h0] at hderiv
  -- a critical point solves (10), so it is the root `x₂ ∈ (0, 1)` of `elem_roots`
  have hc1 : c < 1 := by linarith [hc.2]
  have hLc : elemL c = 1 := elem_crit hc0 hc1 hderiv
  obtain ⟨-, -, -, -, x₂, -, -, -, huniq⟩ := elem_roots
  rcases huniq c hc0.le hc1.le hLc with rfl | rfl
  · exact lt_irrefl _ hc1
  -- where `N(x₂) < 1.296345 < 1.3767375 < (1 + x₂)^p`
  obtain ⟨-, hN, hD⟩ := elem_root_values hc0 hc1 hLc
  rw [abs_lt] at hN hD
  exact ((hR1 _ hc0.le).1 hRc).not_gt (by linarith [hN.2, hD.1])

end Kane2017
