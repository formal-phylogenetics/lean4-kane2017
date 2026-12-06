module

public import Kane2017.Section1.OneDimBoundary
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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

/-- `p - 1 > 0`. -/
private lemma int_p_sub_one_pos : 0 < p - 1 := by linarith [three_halves_lt_p]

/-- Two positive reals with the same logarithm are equal. -/
private lemma int_eq_of_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : log a = log b) : a = b :=
  log_injOn_pos ha hb h

/-- `f : (0, ∞) → (0, ∞)` (`f:pos`). -/
theorem fK_pos {z : ℝ} (hz : 0 < z) : 0 < fK z := by
  unfold fK
  exact log_pos (by linarith [rpow_pos_of_pos hz p])

/-- The inverse of the change of variables: `a = 1/(1 + xᵖ)`, so `f(x) = -log a`. -/
theorem xOf_inv {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    0 < xOf a ∧ 1 / (1 + xOf a ^ p) = a ∧ fK (xOf a) = -log a := by
  have hq : 0 < (1 - a) / a := div_pos (by linarith) ha
  have hxp : xOf a ^ p = (1 - a) / a := by
    unfold xOf; rw [one_div, rpow_inv_rpow hq.le p_pos.ne']
  have h1 : 1 + xOf a ^ p = 1 / a := by rw [hxp]; field_simp; ring
  refine ⟨rpow_pos_of_pos hq _, ?_, ?_⟩
  · rw [h1, one_div_one_div]
  · unfold fK; rw [h1, one_div, log_inv]

/-- The change of variables is onto `(0, ∞)`. -/
theorem xOf_surj {x : ℝ} (hx : 0 < x) : 0 < 1 / (1 + x ^ p) ∧ 1 / (1 + x ^ p) < 1 ∧
    xOf (1 / (1 + x ^ p)) = x := by
  have hxp : 0 < x ^ p := rpow_pos_of_pos hx p
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_lt_one (by linarith)]; linarith
  · unfold xOf
    have : (1 - 1 / (1 + x ^ p)) / (1 / (1 + x ^ p)) = x ^ p := by field_simp; ring
    rw [this, one_div, rpow_rpow_inv hx.le p_pos.ne']

/-- **(4) rewritten** (`abc:rewrite`): for `a, b, c ∈ (0, 1)`, (4) is
`((1-c)/c)^{1/p} + ((1-a)/a)^{1/p} + ((1-b)/b)^{1/p} ≤ (abc)^{-1/p}`. -/
theorem rewrite_sum {a b c : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c)
    (hc1 : c < 1) :
    lhs a b c ≤ 1 ↔ xOf c + xOf a + xOf b ≤ (a * b * c) ^ (-(1 / p)) := by
  have habc : 0 < a * b * c := by positivity
  have hK : 0 < (a * b * c) ^ (1 / p) := rpow_pos_of_pos habc _
  -- each term of `L` is `(abc)^{1/p}` times one of `x, y, z`
  have e1 : (a * b * (1 - c)) ^ (1 / p) = (a * b * c) ^ (1 / p) * xOf c := by
    unfold xOf; rw [← mul_rpow habc.le (div_pos (by linarith) hc).le]; congr 1; field_simp
  have e2 : (b * c * (1 - a)) ^ (1 / p) = (a * b * c) ^ (1 / p) * xOf a := by
    unfold xOf; rw [← mul_rpow habc.le (div_pos (by linarith) ha).le]; congr 1; field_simp
  have e3 : (c * a * (1 - b)) ^ (1 / p) = (a * b * c) ^ (1 / p) * xOf b := by
    unfold xOf; rw [← mul_rpow habc.le (div_pos (by linarith) hb).le]; congr 1; field_simp
  have hl : lhs a b c = (a * b * c) ^ (1 / p) * (xOf c + xOf a + xOf b) := by
    unfold lhs; rw [e1, e2, e3]; ring
  rw [hl, rpow_neg habc.le, ← one_div, le_div_iff₀ hK, mul_comm]

/-- **(4) as (7)** (`fpx:rewrite`): for `a, b, c ∈ (0, 1)`, (4) holds if and only if
`F(x, y, z) ≥ 0` at `x = ((1-a)/a)^{1/p}`, `y = ((1-b)/b)^{1/p}`, `z = ((1-c)/c)^{1/p}`. -/
theorem rewrite_F {a b c : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c)
    (hc1 : c < 1) : lhs a b c ≤ 1 ↔ 0 ≤ Fp (xOf a) (xOf b) (xOf c) := by
  obtain ⟨hxa, -, hfa⟩ := xOf_inv ha ha1
  obtain ⟨hxb, -, hfb⟩ := xOf_inv hb hb1
  obtain ⟨hxc, -, hfc⟩ := xOf_inv hc hc1
  have habc : 0 < a * b * c := by positivity
  have hS : 0 < xOf a + xOf b + xOf c := by positivity
  -- `x + y + z ≤ (abc)^{-1/p} = exp((f(x) + f(y) + f(z))/p)`, then take logarithms
  rw [rewrite_sum ha ha1 hb hb1 hc hc1,
    show xOf c + xOf a + xOf b = xOf a + xOf b + xOf c by ring,
    ← log_le_log_iff hS (rpow_pos_of_pos habc _), log_rpow habc,
    log_mul (by positivity) hc.ne', log_mul ha.ne' hb.ne',
    show -(1 / p) * (log a + log b + log c) = -(log a + log b + log c) / p by ring,
    le_div_iff₀ p_pos]
  unfold Fp
  rw [hfa, hfb, hfc]
  constructor <;> intro h <;> linarith

/-- For `a ∈ [ε, 1 - ε]`, `(1 - a)/a ∈ [ε/(1 - ε), (1 - ε)/ε]`, so
`x = ((1-a)/a)^{1/p} ∈ [(ε/(1-ε))^{1/p}, ((1-ε)/ε)^{1/p}]`. -/
private lemma int_xOf_mem {ε a : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (ha : ε ≤ a) (ha1 : a ≤ 1 - ε) :
    (ε / (1 - ε)) ^ (1 / p) ≤ xOf a ∧ xOf a ≤ ((1 - ε) / ε) ^ (1 / p) := by
  have ha0 : 0 < a := by linarith
  have hε1 : 0 < 1 - ε := by linarith
  have hq1 : ε / (1 - ε) ≤ (1 - a) / a := by
    rw [div_le_div_iff₀ hε1 ha0]; nlinarith
  have hq2 : (1 - a) / a ≤ (1 - ε) / ε := by
    rw [div_le_div_iff₀ ha0 hε]; nlinarith
  have hp' : 0 ≤ 1 / p := by have := p_pos; positivity
  exact ⟨rpow_le_rpow (div_pos hε hε1).le hq1 hp',
    rpow_le_rpow ((div_pos hε hε1).le.trans hq1) hq2 hp'⟩

/-- **The region (6)** (`xyz`): for `ε < 1/2` and `a ∈ [ε, 1 - ε]`, `x = ((1-a)/a)^{1/p}` lies between
`(ε/(1-ε))^p` and `((1-ε)/ε)^p`. -/
theorem xOf_mem_six {ε a : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (ha : ε ≤ a) (ha1 : a ≤ 1 - ε) :
    (ε / (1 - ε)) ^ p ≤ xOf a ∧ xOf a ≤ ((1 - ε) / ε) ^ p := by
  obtain ⟨h1, h2⟩ := int_xOf_mem hε hε2 ha ha1
  have hr0 : 0 < ε / (1 - ε) := div_pos hε (by linarith)
  have hr1 : ε / (1 - ε) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hR1 : 1 ≤ (1 - ε) / ε := by rw [le_div_iff₀ hε]; linarith
  -- `1/p < p`, as `p > 1`
  have hpp : 1 / p ≤ p := by
    rw [div_le_iff₀ p_pos]; nlinarith [three_halves_lt_p]
  exact ⟨(rpow_le_rpow_of_exponent_ge hr0 hr1 hpp).trans h1,
    h2.trans (rpow_le_rpow_of_exponent_le hR1 hpp)⟩

/-- The image of `[ε, 1 - ε]` under the change of variables is `[(ε/(1-ε))^{1/p}, ((1-ε)/ε)^{1/p}]`,
inside the box (6). -/
theorem xOf_mem {ε a : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (ha : ε ≤ a) (ha1 : a ≤ 1 - ε) :
    (ε / (1 - ε)) ^ (1 / p) ≤ xOf a ∧ xOf a ≤ ((1 - ε) / ε) ^ (1 / p) :=
  int_xOf_mem hε hε2 ha ha1

/-- `f'(z) = p z^{p-1}/(1 + zᵖ) = p/(z + z^{1-p})` (`xyo:deriv`). -/
theorem hasDerivAt_fK {z : ℝ} (hz : 0 < z) : HasDerivAt fK (p / (z + z ^ (1 - p))) z := by
  have hzp : 0 < z ^ p := rpow_pos_of_pos hz p
  have h := ((hasDerivAt_rpow_const (p := p) (Or.inl hz.ne')).const_add 1).log (by positivity)
  refine h.congr_deriv ?_
  rw [rpow_sub hz, rpow_one, rpow_sub hz, rpow_one]
  field_simp
  ring

/-- The partial derivative of `F` in its first variable. -/
private lemma int_hasDerivAt_F₁ {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    HasDerivAt (fun t => Fp t y z) (p / (x + x ^ (1 - p)) - p * (1 / (x + y + z))) x := by
  have hS : 0 < x + y + z := by positivity
  have := (((hasDerivAt_fK hx).add_const (fK y)).add_const (fK z)).sub
    (((((hasDerivAt_id' x).add_const y).add_const z).log hS.ne').const_mul p)
  exact this

/-- The partial derivative of `F` in its second variable. -/
private lemma int_hasDerivAt_F₂ {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    HasDerivAt (fun t => Fp x t z) (p / (y + y ^ (1 - p)) - p * (1 / (x + y + z))) y := by
  have hS : 0 < x + y + z := by positivity
  have := (((hasDerivAt_fK hy).const_add (fK x)).add_const (fK z)).sub
    (((((hasDerivAt_id' y).const_add x).add_const z).log hS.ne').const_mul p)
  exact this

/-- The partial derivative of `F` in its third variable. -/
private lemma int_hasDerivAt_F₃ {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    HasDerivAt (fun t => Fp x y t) (p / (z + z ^ (1 - p)) - p * (1 / (x + y + z))) z := by
  have hS : 0 < x + y + z := by positivity
  have := ((hasDerivAt_fK hz).const_add (fK x + fK y)).sub
    ((((hasDerivAt_id' z).const_add (x + y)).log hS.ne').const_mul p)
  exact this

/-- A vanishing partial derivative `p/φ(t) - p/(x + y + z) = 0` gives `φ(t) = x + y + z`. -/
private lemma int_phi_eq {t S : ℝ} (ht : 0 < t) (hS : 0 < S)
    (h : (0 : ℝ) = p / (t + t ^ (1 - p)) - p * (1 / S)) : phi t = S := by
  have hφ : 0 < t + t ^ (1 - p) := by have := rpow_pos_of_pos ht (1 - p); positivity
  have h' : p / (t + t ^ (1 - p)) = p / S := by rw [mul_one_div] at h; linarith
  rw [div_eq_div_iff hφ.ne' hS.ne'] at h'
  exact (mul_left_cancel₀ p_pos.ne' h').symm

/-- **The critical points** (`xyo`): at a point of `(0, ∞)³` where each partial derivative of `F`
vanishes, `f'(x) = f'(y) = f'(z) = p/(x + y + z)`, which is (8). -/
theorem isCrit_of_partials {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h₁ : HasDerivAt (fun t => Fp t y z) 0 x) (h₂ : HasDerivAt (fun t => Fp x t z) 0 y)
    (h₃ : HasDerivAt (fun t => Fp x y t) 0 z) : IsCrit x y z := by
  have hS : 0 < x + y + z := by positivity
  exact ⟨int_phi_eq hx hS (h₁.unique (int_hasDerivAt_F₁ hx hy hz)),
    int_phi_eq hy hS (h₂.unique (int_hasDerivAt_F₂ hx hy hz)),
    int_phi_eq hz hS (h₃.unique (int_hasDerivAt_F₃ hx hy hz))⟩

/-- **Compactness** (`fpx`): on a box `[lo, hi]³` of `(0, ∞)³`, if `F ≥ 0` on the boundary of the
box and at every critical point inside it, then `F ≥ 0` on the box. -/
theorem nonneg_of_crit {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo ≤ hi)
    (hbd : ∀ x y z, x ∈ Set.Icc lo hi → y ∈ Set.Icc lo hi → z ∈ Set.Icc lo hi →
      (x = lo ∨ x = hi ∨ y = lo ∨ y = hi ∨ z = lo ∨ z = hi) → 0 ≤ Fp x y z)
    (hcrit : ∀ x y z, x ∈ Set.Ioo lo hi → y ∈ Set.Ioo lo hi → z ∈ Set.Ioo lo hi →
      IsCrit x y z → 0 ≤ Fp x y z) :
    ∀ x y z, x ∈ Set.Icc lo hi → y ∈ Set.Icc lo hi → z ∈ Set.Icc lo hi → 0 ≤ Fp x y z := by
  set K : Set (ℝ × ℝ × ℝ) := Set.Icc lo hi ×ˢ Set.Icc lo hi ×ˢ Set.Icc lo hi with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hKne : K.Nonempty := ⟨(lo, lo, lo), by simp [K, hlohi]⟩
  have hpos : ∀ q ∈ K, 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2 := fun q hq =>
    ⟨hlo.trans_le hq.1.1, hlo.trans_le hq.2.1.1, hlo.trans_le hq.2.2.1⟩
  -- `F` is continuous on the box
  have hcont : ContinuousOn (fun q : ℝ × ℝ × ℝ => Fp q.1 q.2.1 q.2.2) K := by
    have hrp : ∀ {g : ℝ × ℝ × ℝ → ℝ}, Continuous g → Continuous fun q => g q ^ p :=
      fun hg => hg.rpow_const fun _ => Or.inr p_pos.le
    unfold Fp fK
    refine ContinuousOn.sub (ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_)
      (continuousOn_const.mul ?_)
    · exact (continuous_const.add (hrp continuous_fst)).continuousOn.log fun q hq => by
        show 1 + q.1 ^ p ≠ 0; have := rpow_pos_of_pos (hpos q hq).1 p; positivity
    · exact (continuous_const.add (hrp (continuous_fst.comp continuous_snd))).continuousOn.log
        fun q hq => by
          show 1 + q.2.1 ^ p ≠ 0; have := rpow_pos_of_pos (hpos q hq).2.1 p; positivity
    · exact (continuous_const.add (hrp (continuous_snd.comp continuous_snd))).continuousOn.log
        fun q hq => by
          show 1 + q.2.2 ^ p ≠ 0; have := rpow_pos_of_pos (hpos q hq).2.2 p; positivity
    · exact ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
        (continuous_snd.comp continuous_snd)).continuousOn.log fun q hq => by
          show q.1 + q.2.1 + q.2.2 ≠ 0; obtain ⟨h1, h2, h3⟩ := hpos q hq; positivity
  -- the minimum of `F` on the box is attained, at `m`
  obtain ⟨m, hmK, hmin⟩ := hKc.exists_isMinOn hKne hcont
  have hle : ∀ q ∈ K, Fp m.1 m.2.1 m.2.2 ≤ Fp q.1 q.2.1 q.2.2 := fun q hq => hmin hq
  obtain ⟨h1, h2, h3⟩ := hmK
  have hm : 0 ≤ Fp m.1 m.2.1 m.2.2 := by
    by_cases hb : m.1 = lo ∨ m.1 = hi ∨ m.2.1 = lo ∨ m.2.1 = hi ∨ m.2.2 = lo ∨ m.2.2 = hi
    · -- on the boundary of the box
      exact hbd _ _ _ h1 h2 h3 hb
    · -- inside the box: each partial derivative vanishes at the minimum
      simp only [not_or] at hb
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
      have i1 : m.1 ∈ Set.Ioo lo hi := ⟨lt_of_le_of_ne h1.1 (Ne.symm b1), lt_of_le_of_ne h1.2 b2⟩
      have i2 : m.2.1 ∈ Set.Ioo lo hi :=
        ⟨lt_of_le_of_ne h2.1 (Ne.symm b3), lt_of_le_of_ne h2.2 b4⟩
      have i3 : m.2.2 ∈ Set.Ioo lo hi :=
        ⟨lt_of_le_of_ne h3.1 (Ne.symm b5), lt_of_le_of_ne h3.2 b6⟩
      have p1 : 0 < m.1 := hlo.trans i1.1
      have p2 : 0 < m.2.1 := hlo.trans i2.1
      have p3 : 0 < m.2.2 := hlo.trans i3.1
      refine hcrit _ _ _ i1 i2 i3 (isCrit_of_partials p1 p2 p3 ?_ ?_ ?_)
      · have hd := int_hasDerivAt_F₁ p1 p2 p3
        have hlm : IsLocalMin (fun t => Fp t m.2.1 m.2.2) m.1 := by
          filter_upwards [Ioo_mem_nhds i1.1 i1.2] with t ht
          exact hle (t, m.2.1, m.2.2) ⟨Set.Ioo_subset_Icc_self ht, h2, h3⟩
        rwa [hlm.hasDerivAt_eq_zero hd] at hd
      · have hd := int_hasDerivAt_F₂ p1 p2 p3
        have hlm : IsLocalMin (fun t => Fp m.1 t m.2.2) m.2.1 := by
          filter_upwards [Ioo_mem_nhds i2.1 i2.2] with t ht
          exact hle (m.1, t, m.2.2) ⟨h1, Set.Ioo_subset_Icc_self ht, h3⟩
        rwa [hlm.hasDerivAt_eq_zero hd] at hd
      · have hd := int_hasDerivAt_F₃ p1 p2 p3
        have hlm : IsLocalMin (fun t => Fp m.1 m.2.1 t) m.2.2 := by
          filter_upwards [Ioo_mem_nhds i3.1 i3.2] with t ht
          exact hle (m.1, m.2.1, t) ⟨h1, h2, Set.Ioo_subset_Icc_self ht⟩
        rwa [hlm.hasDerivAt_eq_zero hd] at hd
  intro x y z hx hy hz
  exact hm.trans (hle (x, y, z) ⟨hx, hy, hz⟩)

/-- `φ'(x) = 1 + (1 - p) x^{-p} = 1 - (p - 1) x^{-p}`. -/
private lemma int_hasDerivAt_phi {x : ℝ} (hx : 0 < x) :
    HasDerivAt phi (1 + (1 - p) * x ^ (-p)) x := by
  have h := (hasDerivAt_id' x).add (hasDerivAt_rpow_const (p := 1 - p) (Or.inl hx.ne'))
  rw [show 1 - p - 1 = -p by ring] at h
  exact h

/-- **The shape of `φ`** (`phi:anti`): `φ(x) = x + x^{1-p}` decreases on `(0, (p-1)^{1/p}]` and
increases on `[(p-1)^{1/p}, ∞)`. The paper says the reverse ("increasing for `x < (p-1)^{1/p}` and
decreasing for `x > (p-1)^{1/p}`"); its conclusion, that `φ` takes each value at most twice, holds. -/
theorem phi_strictAntiOn : StrictAntiOn phi (Set.Ioc 0 ((p - 1) ^ (1 / p))) := by
  have hp1 := int_p_sub_one_pos
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · intro x hx; exact (int_hasDerivAt_phi hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(int_hasDerivAt_phi hx.1).deriv, rpow_neg hx.1.le]
    -- `x < (p-1)^{1/p}` gives `xᵖ < p - 1`, so `(p - 1) x^{-p} > 1`
    have h1 : x ^ p < p - 1 := by
      have := rpow_lt_rpow hx.1.le hx.2 p_pos
      rwa [← rpow_mul hp1.le, one_div_mul_cancel p_pos.ne', rpow_one] at this
    have h2 : 0 < x ^ p := rpow_pos_of_pos hx.1 p
    have : 1 < (p - 1) * (x ^ p)⁻¹ := by rw [← div_eq_mul_inv, one_lt_div h2]; exact h1
    linarith

/-- (`phi:mono`) `φ` increases on `[(p-1)^{1/p}, ∞)`. -/
theorem phi_strictMonoOn : StrictMonoOn phi (Set.Ici ((p - 1) ^ (1 / p))) := by
  have hp1 := int_p_sub_one_pos
  have hc : 0 < (p - 1) ^ (1 / p) := rpow_pos_of_pos hp1 _
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro x hx; exact (int_hasDerivAt_phi (hc.trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hc.trans hx
    rw [(int_hasDerivAt_phi hx0).deriv, rpow_neg hx0.le]
    -- `x > (p-1)^{1/p}` gives `xᵖ > p - 1`, so `(p - 1) x^{-p} < 1`
    have h1 : p - 1 < x ^ p := by
      have := rpow_lt_rpow hc.le hx p_pos
      rwa [← rpow_mul hp1.le, one_div_mul_cancel p_pos.ne', rpow_one] at this
    have h2 : 0 < x ^ p := rpow_pos_of_pos hx0 p
    have : (p - 1) * (x ^ p)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one h2]; exact h1
    linarith

/-- (`phi:shape`) `φ` takes each value at most twice: by the pigeonhole principle, two of three
points of `(0, ∞)` with the same value of `φ` are equal. -/
theorem phi_two_of_three {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxy : phi x = phi y)
    (hyz : phi y = phi z) : x = y ∨ y = z ∨ x = z := by
  have hA := phi_strictAntiOn.injOn
  have hM := phi_strictMonoOn.injOn
  -- each of `x, y, z` lies in `(0, c]` or in `[c, ∞)`, `c = (p-1)^{1/p}`; two lie in the same one
  rcases le_total x ((p - 1) ^ (1 / p)) with hxc | hxc <;>
    rcases le_total y ((p - 1) ^ (1 / p)) with hyc | hyc <;>
    rcases le_total z ((p - 1) ^ (1 / p)) with hzc | hzc
  · exact Or.inl (hA ⟨hx, hxc⟩ ⟨hy, hyc⟩ hxy)
  · exact Or.inl (hA ⟨hx, hxc⟩ ⟨hy, hyc⟩ hxy)
  · exact Or.inr (Or.inr (hA ⟨hx, hxc⟩ ⟨hz, hzc⟩ (hxy.trans hyz)))
  · exact Or.inr (Or.inl (hM hyc hzc hyz))
  · exact Or.inr (Or.inl (hA ⟨hy, hyc⟩ ⟨hz, hzc⟩ hyz))
  · exact Or.inr (Or.inr (hM hxc hzc (hxy.trans hyz)))
  · exact Or.inl (hM hxc hyc hxy)
  · exact Or.inl (hM hxc hyc hxy)

/-- **Equation (9)** (`up`): at a critical point `(x, x, z)`, `x^{1-p} = x + z`, `z^{1-p} = 2x`,
`x^{1-p} = x + (2x)^{1/(1-p)}`, `x^{-p} = 1 + 2^{1/(1-p)} x^{p/(1-p)}`, and `u = x^{-p}` solves
`u = 1 + (u/2)^{1/(p-1)}`. -/
theorem up_of_crit {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (h : IsCrit x x z) :
    x ^ (1 - p) = x + z ∧ z ^ (1 - p) = 2 * x ∧ x ^ (1 - p) = x + (2 * x) ^ (1 / (1 - p)) ∧
      x ^ (-p) = 1 + 2 ^ (1 / (1 - p)) * x ^ (p / (1 - p)) ∧ gU (x ^ (-p)) = x ^ (-p) := by
  obtain ⟨h1, -, h3⟩ := h
  unfold phi at h1 h3
  have hp1 := int_p_sub_one_pos
  have hq : 1 - p ≠ 0 := by linarith
  have hq' : p - 1 ≠ 0 := hp1.ne'
  have e1 : x ^ (1 - p) = x + z := by linarith
  have e2 : z ^ (1 - p) = 2 * x := by linarith
  -- `z = (2x)^{1/(1-p)}`
  have hz' : z = (2 * x) ^ (1 / (1 - p)) := by rw [← e2, one_div, rpow_rpow_inv hz.le hq]
  have e3 : x ^ (1 - p) = x + (2 * x) ^ (1 / (1 - p)) := by rw [← hz']; exact e1
  -- dividing by `x`
  have e4 : x ^ (-p) = 1 + 2 ^ (1 / (1 - p)) * x ^ (p / (1 - p)) := by
    have hd1 : x ^ (1 - p) = x * x ^ (-p) := by rw [sub_eq_add_neg, rpow_add hx, rpow_one]
    have hd2 : (2 * x) ^ (1 / (1 - p)) = x * (2 ^ (1 / (1 - p)) * x ^ (p / (1 - p))) := by
      apply int_eq_of_log (by positivity) (by positivity)
      rw [log_rpow (by positivity), log_mul (by norm_num) hx.ne', log_mul hx.ne' (by positivity),
        log_mul (by positivity) (by positivity), log_rpow (by norm_num), log_rpow hx]
      field_simp
      ring
    rw [hd1, hd2] at e3
    exact mul_left_cancel₀ hx.ne' (by rw [e3]; ring)
  -- `u = x^{-p}`: `(u/2)^{1/(p-1)} = 2^{1/(1-p)} x^{p/(1-p)}`
  have e5 : gU (x ^ (-p)) = x ^ (-p) := by
    have h : (x ^ (-p) / 2) ^ (1 / (p - 1)) = 2 ^ (1 / (1 - p)) * x ^ (p / (1 - p)) := by
      apply int_eq_of_log (by positivity) (by positivity)
      rw [log_rpow (by positivity), log_div (by positivity) (by norm_num), log_rpow hx,
        log_mul (by positivity) (by positivity), log_rpow (by norm_num), log_rpow hx]
      field_simp
      ring
    unfold gU
    rw [h, ← e4]
  exact ⟨e1, e2, e3, e4, e5⟩

/-- (`up:convex`) `u ↦ 1 + (u/2)^{1/(p-1)}` is convex on `[0, ∞)`. -/
theorem gU_convexOn : ConvexOn ℝ (Set.Ici 0) gU := by
  have hp1 := int_p_sub_one_pos
  -- `1/(p-1) ≥ 1`, as `p < 2`; `g(u) = (1/2)^{1/(p-1)} u^{1/(p-1)} + 1`
  have hr : 1 ≤ 1 / (p - 1) := by rw [le_div_iff₀ hp1]; linarith [p_lt_two]
  refine (((convexOn_rpow hr).smul (c := (1 / 2 : ℝ) ^ (1 / (p - 1))) (by positivity)).add_const
    1).congr ?_
  intro u hu
  simp only [Pi.add_apply, smul_eq_mul, gU]
  rw [div_eq_mul_one_div u 2, mul_rpow (Set.mem_Ici.1 hu) (by norm_num)]
  ring

/-- (`up:values`) `g(2) = 2`, and `g(0) = 1`: the paper says `0` at `u = 0`. -/
theorem gU_two_zero : gU 2 = 2 ∧ gU 0 = 1 := by
  have hp1 := int_p_sub_one_pos
  unfold gU
  refine ⟨?_, ?_⟩
  · rw [div_self two_ne_zero, one_rpow]; norm_num
  · rw [zero_div, zero_rpow (by positivity)]; norm_num

/-- (`up:large`) `g(u) > u` for `u` large enough. -/
theorem gU_large : ∃ U, ∀ u, U ≤ u → u < gU u := by
  have hp1 := int_p_sub_one_pos
  set r := 1 / (p - 1) with hr
  have hr1 : 0 < r - 1 := by rw [hr, sub_pos, lt_div_iff₀ hp1]; linarith [p_lt_two]
  -- for `u/2 ≥ 2^{1/(r-1)}`: `(u/2)^r = (u/2) (u/2)^{r-1} ≥ (u/2) · 2 = u`
  refine ⟨2 * 2 ^ (1 / (r - 1)), fun u hu => ?_⟩
  have hc : 1 ≤ (2 : ℝ) ^ (1 / (r - 1)) := one_le_rpow (by norm_num) (by positivity)
  have hu2 : (2 : ℝ) ^ (1 / (r - 1)) ≤ u / 2 := by linarith
  have hu1 : 0 < u / 2 := by linarith
  have h2 : 2 ≤ (u / 2) ^ (r - 1) := by
    calc (2 : ℝ) = (2 ^ (1 / (r - 1))) ^ (r - 1) := by
          rw [← rpow_mul (by norm_num), one_div_mul_cancel hr1.ne', rpow_one]
      _ ≤ (u / 2) ^ (r - 1) := rpow_le_rpow (by positivity) hu2 hr1.le
  have hsplit : (u / 2) ^ r = u / 2 * (u / 2) ^ (r - 1) := by
    conv_lhs => rw [show r = 1 + (r - 1) by ring]
    rw [rpow_add hu1, rpow_one]
  unfold gU
  rw [← hr, hsplit]
  nlinarith

/-- By convexity: if `g ≤ id` at `a < b`, strictly at one of them, then `g < id` between them. -/
private lemma int_gU_neg_mid {a m b : ℝ} (ha : 0 ≤ a) (ham : a < m) (hmb : m < b)
    (hga : gU a ≤ a) (hgb : gU b ≤ b) (hs : gU a < a ∨ gU b < b) : gU m < m := by
  have hba : 0 < b - a := by linarith
  have hs0 : 0 < (b - m) / (b - a) := div_pos (by linarith) hba
  have ht0 : 0 < (m - a) / (b - a) := div_pos (by linarith) hba
  have hst : (b - m) / (b - a) + (m - a) / (b - a) = 1 := by field_simp; ring
  have hm : (b - m) / (b - a) * a + (m - a) / (b - a) * b = m := by field_simp; ring
  have hb : (0 : ℝ) ≤ b := by linarith
  have hconv := gU_convexOn.2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb) hs0.le ht0.le hst
  simp only [smul_eq_mul] at hconv
  rw [hm] at hconv
  rcases hs with h | h
  · nlinarith [mul_lt_mul_of_pos_left h hs0, mul_le_mul_of_nonneg_left hgb ht0.le]
  · nlinarith [mul_le_mul_of_nonneg_left hga hs0.le, mul_lt_mul_of_pos_left h ht0]

/-- The slope of `g - id` at `u = 2`: `g'(2) - 1 = 1/(2(p-1)) - 1`. -/
private lemma int_hasDerivAt_gU_sub : HasDerivAt (fun u => gU u - u) (1 / (p - 1) / 2 - 1) 2 := by
  have h := ((((hasDerivAt_id' (2 : ℝ)).div_const 2).rpow_const (p := 1 / (p - 1))
    (Or.inl (by norm_num))).const_add 1).sub (hasDerivAt_id' 2)
  refine h.congr_deriv ?_
  norm_num
  ring

/-- **The solutions of (9)** (`up:roots`): exactly two in `[0, ∞)`, `u = 2` and one `u > 2`. The facts
the paper lists (`g` convex, `g(2) = 2`, its value at `0`, `g(u) > u` for large `u`) do not give the second
solution, which the paper reads off its Figure 2 and computes numerically. The proof adds the slope of
`g - id` at `2`, `1/(2(p-1)) - 1 < 0`: `g < id` just after `2`, so a second solution exists, and with the
convexity of `g - id` there are no others; the value at `0` is not needed. (The sign change of `g - id`
at the paper's root `10.70297…`, proved in `Kane2017.Section1.Numerics`, would also give the second
solution, but that module builds on this one.) -/
theorem up_roots : ∃ u₂, 2 < u₂ ∧ gU u₂ = u₂ ∧ ∀ u, 0 ≤ u → gU u = u → u = 2 ∨ u = u₂ := by
  have hp1 := int_p_sub_one_pos
  obtain ⟨hg2, -⟩ := gU_two_zero
  -- the slope of `g - id` at `2` is `1/(2(p-1)) - 1 < 0`: `g(t₀) < t₀` for some `t₀ > 2`
  have hslope : 1 / (p - 1) / 2 - 1 < 0 := by
    rw [sub_neg, div_lt_one (by norm_num), div_lt_iff₀ hp1]; linarith [three_halves_lt_p]
  obtain ⟨t₀, ht₀s, ht₀⟩ : ∃ t₀, slope (fun u => gU u - u) 2 t₀ < 0 ∧ t₀ ∈ Set.Ioi 2 :=
    ((int_hasDerivAt_gU_sub.hasDerivWithinAt (s := Set.Ici 2)).liminf_right_slope_le hslope
      |>.and_eventually self_mem_nhdsWithin).exists
  have ht₀2 : 0 < t₀ - 2 := sub_pos.2 ht₀
  have hgt₀ : gU t₀ < t₀ := by
    rw [slope_def_field] at ht₀s
    have h := mul_neg_of_neg_of_pos ht₀s ht₀2
    rw [div_mul_cancel₀ _ ht₀2.ne', hg2] at h
    linarith
  -- `g(U) > U` for `U` large, and the intermediate value theorem on `[t₀, U]`
  obtain ⟨U₀, hU₀⟩ := gU_large
  have hU : max U₀ (t₀ + 1) < gU (max U₀ (t₀ + 1)) := hU₀ _ (le_max_left _ _)
  have htU : t₀ ≤ max U₀ (t₀ + 1) := by linarith [le_max_right U₀ (t₀ + 1)]
  have hcont : ContinuousOn (fun u => gU u - u) (Set.Icc t₀ (max U₀ (t₀ + 1))) := by
    unfold gU
    exact ((continuous_const.add ((continuous_id.div_const 2).rpow_const
      fun _ => Or.inr (by positivity))).sub continuous_id).continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun u => gU u - u) t₀) ((fun u => gU u - u) (max U₀ (t₀ + 1))) :=
    ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  obtain ⟨u₂, ⟨hu₂1, -⟩, hu₂⟩ := intermediate_value_Icc htU hcont h0
  dsimp only at hu₂
  refine ⟨u₂, by linarith, by linarith, fun u hu hgu => ?_⟩
  -- uniqueness: by convexity, a third solution would force `g(m) < m` at another solution `m`
  have key : ∀ s t, 2 < s → s < t → gU s = s → gU t = t → False := by
    intro s t h2s hst hgs hgt
    rcases lt_trichotomy t₀ s with h | h | h
    · have := int_gU_neg_mid (by linarith) h hst hgt₀.le hgt.le (Or.inl hgt₀)
      linarith
    · rw [h] at hgt₀; linarith
    · have := int_gU_neg_mid (by norm_num) h2s h hg2.le hgt₀.le (Or.inr hgt₀)
      linarith
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨hne2, hneu₂⟩ := hne
  rcases lt_or_gt_of_ne hne2 with hlt | hgt
  · have := int_gU_neg_mid hu hlt ht₀ hgu.le hgt₀.le (Or.inr hgt₀)
    linarith
  · rcases lt_or_gt_of_ne hneu₂ with h' | h'
    · exact key u u₂ hgt h' hgu (by linarith)
    · exact key u₂ u (by linarith) h' (by linarith) hgu

/-- At `(x, x, z)`, (8) holds if and only if `u = x^{-p}` solves (9) and `z = (2x)^{1/(1-p)}`. -/
private lemma int_crit_iff {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    IsCrit x x z ↔ gU (x ^ (-p)) = x ^ (-p) ∧ z = (2 * x) ^ (1 / (1 - p)) := by
  have hp1 := int_p_sub_one_pos
  have hq : 1 - p ≠ 0 := by linarith
  have hq' : p - 1 ≠ 0 := hp1.ne'
  constructor
  · intro h
    obtain ⟨-, e2, -, -, e5⟩ := up_of_crit hx hz h
    exact ⟨e5, by rw [← e2, one_div, rpow_rpow_inv hz.le hq]⟩
  · rintro ⟨hg, hzx⟩
    have e2 : z ^ (1 - p) = 2 * x := by rw [hzx, one_div, rpow_inv_rpow (by positivity) hq]
    -- `x^{1-p} = x g(x^{-p}) = x + x (x^{-p}/2)^{1/(p-1)} = x + z`
    have hd1 : x ^ (1 - p) = x * x ^ (-p) := by rw [sub_eq_add_neg, rpow_add hx, rpow_one]
    have hxz : x * (x ^ (-p) / 2) ^ (1 / (p - 1)) = z := by
      rw [hzx]
      apply int_eq_of_log (by positivity) (by positivity)
      rw [log_mul hx.ne' (by positivity), log_rpow (by positivity),
        log_div (by positivity) (by norm_num), log_rpow hx, log_rpow (by positivity),
        log_mul (by norm_num) hx.ne']
      field_simp
      ring
    have e1 : x ^ (1 - p) = x + z := by
      rw [hd1, ← hg]; unfold gU; rw [← hxz]; ring
    refine ⟨?_, ?_, ?_⟩ <;> unfold phi <;> linarith

/-- **The critical points with `x = y`** (`crit:values`): two, `(2^{-1/p}, 2^{-1/p}, 2^{-1/p})` and
`(x₁, x₁, z₁)` with `x₁ = u₂^{-1/p}`, `z₁ = (2x₁)^{1/(1-p)}`, `u₂ > 2` the second solution of (9). -/
theorem crit_xx : ∃ u₂, 2 < u₂ ∧ gU u₂ = u₂ ∧ ∀ x z, 0 < x → 0 < z →
    (IsCrit x x z ↔ (x = 2 ^ (-(1 / p)) ∧ z = 2 ^ (-(1 / p))) ∨
      (x = u₂ ^ (-(1 / p)) ∧ z = (2 * u₂ ^ (-(1 / p))) ^ (1 / (1 - p)))) := by
  obtain ⟨u₂, hu₂, hg, huniq⟩ := up_roots
  have hp0 := p_pos
  have hp1 := int_p_sub_one_pos
  have hq : 1 - p ≠ 0 := by linarith
  -- `x = (x^{-p})^{-1/p}` and `(u^{-1/p})^{-p} = u`
  have hinv : ∀ x : ℝ, 0 < x → x = (x ^ (-p)) ^ (-(1 / p)) := fun x hx => by
    rw [← rpow_mul hx.le, show -p * -(1 / p) = 1 by field_simp, rpow_one]
  have hinv' : ∀ u : ℝ, 0 < u → (u ^ (-(1 / p))) ^ (-p) = u := fun u hu => by
    rw [← rpow_mul hu.le, show -(1 / p) * -p = 1 by field_simp, rpow_one]
  -- at the first critical point, `z = (2 · 2^{-1/p})^{1/(1-p)} = 2^{-1/p}`
  have hz₀ : (2 * (2 : ℝ) ^ (-(1 / p))) ^ (1 / (1 - p)) = 2 ^ (-(1 / p)) := by
    apply int_eq_of_log (by positivity) (by positivity)
    rw [log_rpow (by positivity), log_mul (by norm_num) (by positivity), log_rpow (by norm_num)]
    field_simp
    ring
  refine ⟨u₂, hu₂, hg, fun x z hx hz => ?_⟩
  rw [int_crit_iff hx hz]
  constructor
  · rintro ⟨hgx, hzx⟩
    rcases huniq _ (rpow_nonneg hx.le _) hgx with h2 | h2
    · have hx' : x = 2 ^ (-(1 / p)) := by rw [hinv x hx, h2]
      exact Or.inl ⟨hx', by rw [hzx, hx', hz₀]⟩
    · have hx' : x = u₂ ^ (-(1 / p)) := by rw [hinv x hx, h2]
      exact Or.inr ⟨hx', by rw [hzx, hx']⟩
  · rintro (⟨hx', hz'⟩ | ⟨hx', hz'⟩)
    · have h2 : x ^ (-p) = 2 := by rw [hx', hinv' 2 (by norm_num)]
      exact ⟨by rw [h2, gU_two_zero.1], by rw [hz', hx', hz₀]⟩
    · have h2 : x ^ (-p) = u₂ := by rw [hx', hinv' u₂ (by linarith)]
      exact ⟨by rw [h2, hg], by rw [hz', hx']⟩

/-- **The first critical point** (`crit:first`): `f(2^{-1/p}) = log(3/2)`, and (7) vanishes there,
since `p = log(27/4)/log 3`. -/
theorem crit_first : fK (2 ^ (-(1 / p))) = log (3 / 2) ∧
    Fp (2 ^ (-(1 / p))) (2 ^ (-(1 / p))) (2 ^ (-(1 / p))) = 0 := by
  have hp0 := p_pos
  -- `(2^{-1/p})^p = 1/2`
  have hf : fK (2 ^ (-(1 / p))) = log (3 / 2) := by
    unfold fK
    rw [← rpow_mul (by norm_num), show -(1 / p) * p = -1 by field_simp, rpow_neg_one]
    norm_num
  refine ⟨hf, ?_⟩
  -- `3 log(3/2) = p log 3 - log 2 = p log(3 · 2^{-1/p})`, as `p log 3 = log(27/4)`
  have h27 : log (27 / 4 : ℝ) = 3 * log 3 - 2 * log 2 := by
    rw [log_div (by norm_num) (by norm_num), show (27 : ℝ) = 3 ^ 3 by norm_num,
      show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, log_pow]
    push_cast; ring
  unfold Fp
  rw [hf, show (2 : ℝ) ^ (-(1 / p)) + 2 ^ (-(1 / p)) + 2 ^ (-(1 / p)) = 3 * 2 ^ (-(1 / p)) by ring,
    log_mul (by norm_num) (by positivity), log_rpow (by norm_num),
    log_div (by norm_num) (by norm_num), mul_add,
    show p * (-(1 / p) * log 2) = -log 2 by field_simp]
  linarith [p_mul_log_three]

/-- At a critical point `(x, x, z)` with `u = x^{-p}`, (7) is `(3 - p) log(1 + u) - log(2u)`. -/
theorem Fp_crit_eq {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (h : IsCrit x x z) :
    Fp x x z = (3 - p) * log (1 + x ^ (-p)) - log (2 * x ^ (-p)) := by
  obtain ⟨h1, h2, -, -, -⟩ := up_of_crit hx hz h
  have hu : 0 < x ^ (-p) := rpow_pos_of_pos hx _
  -- `xᵖ = 1/u`, `x^{1-p} = x u`
  have hxp : x ^ p = 1 / x ^ (-p) := by rw [rpow_neg hx.le, one_div, inv_inv]
  have hx1 : x ^ (1 - p) = x * x ^ (-p) := by rw [sub_eq_add_neg, rpow_add hx, rpow_one]
  -- `z/x = u - 1`
  have hzx : z = x * (x ^ (-p) - 1) := by rw [hx1] at h1; linarith
  -- `zᵖ = (u - 1)/2`, from `z^{1-p} = z/zᵖ = 2x`
  have hzp : z ^ p = (x ^ (-p) - 1) / 2 := by
    have hzp0 : 0 < z ^ p := rpow_pos_of_pos hz p
    rw [rpow_sub hz, rpow_one, div_eq_iff hzp0.ne'] at h2
    rw [eq_div_iff two_ne_zero]
    apply mul_left_cancel₀ hx.ne'
    rw [← hzx]; linarith
  -- `x + x + z = x(1 + u)`
  have hsum : x + x + z = x * (1 + x ^ (-p)) := by rw [hzx]; ring
  have hlogu : log (x ^ (-p)) = -p * log x := log_rpow hx _
  unfold Fp fK
  rw [hxp, hzp, hsum, log_mul hx.ne' (by positivity), log_mul (by norm_num) hu.ne',
    show 1 + 1 / x ^ (-p) = (1 + x ^ (-p)) / x ^ (-p) by field_simp; ring,
    show 1 + (x ^ (-p) - 1) / 2 = (1 + x ^ (-p)) / 2 by ring,
    log_div (by positivity) hu.ne', log_div (by positivity) (by norm_num)]
  linear_combination (-1 : ℝ) * hlogu

end Kane2017
