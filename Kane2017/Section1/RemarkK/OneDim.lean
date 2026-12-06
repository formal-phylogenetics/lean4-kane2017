module

public import Kane2017.Section1.RemarkK.Basic

/-!
# Kane, Tao 2017: Remark 6, the one-dimensional inequality for `k` functions

`∑ⱼ ((1 - aⱼ) ∏_{i ≠ j} aᵢ)^{1/p_k} ≤ 1` on `[0, 1]ᵏ`, by the sketch of Remark 6 and the step it needs
(`Kane2017.Section1.RemarkK.Basic`).
-/

@[expose] public noncomputable section

namespace Kane2017

open Finset Real Filter Topology

/-! ### Calculus of `φ` and `f` -/

/-- `φ'(t) = 1 + (1 - p) t^{-p}`. -/
private lemma rk_phi_hasDerivAt (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (phiK k) (1 + (1 - pK k) * t ^ (-pK k)) t := by
  have h := Real.hasDerivAt_rpow_const (p := 1 - pK k) (Or.inl ht.ne')
  rw [show 1 - pK k - 1 = -pK k by ring] at h
  exact (hasDerivAt_id t).add h

/-- `φ > 0` on `(0, ∞)`. -/
private lemma rk_phi_pos (k : ℕ) {t : ℝ} (ht : 0 < t) : 0 < phiK k t := by
  unfold phiK; positivity

/-- `f'(z) = p z^{p-1}/(1 + z^p) = p/φ(z)`. -/
private lemma rk_fK_hasDerivAt (k : ℕ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fKk k) (pK k / phiK k z) z := by
  have h1 := Real.hasDerivAt_rpow_const (p := pK k) (Or.inl hz.ne')
  have h2 := (h1.const_add 1).log (by positivity)
  show HasDerivAt (fun y => log (1 + y ^ pK k)) _ z
  convert h2 using 1
  have e1 : z ^ (pK k - 1) * z = z ^ pK k := by
    rw [← rpow_add_one hz.ne']; ring_nf
  have e2 : z ^ (pK k - 1) * z ^ (1 - pK k) = 1 := by
    rw [← rpow_add hz]; simp
  have hφ := rk_phi_pos k hz
  unfold phiK at hφ ⊢
  rw [div_eq_div_iff hφ.ne' (by positivity)]
  linear_combination (-(pK k)) * e1 - pK k * e2

/-- `f'(z) = p/φ(z)`, as a value of `deriv`. -/
private lemma rk_deriv_fK (k : ℕ) {z : ℝ} (hz : 0 < z) : deriv (fKk k) z = pK k / phiK k z :=
  (rk_fK_hasDerivAt k hz).deriv

/-- `t* = (p - 1)^{1/p}` satisfies `t*^p = p - 1`. -/
private lemma rk_tstar_pow {k : ℕ} (hq : 1 < pK k) :
    ((pK k - 1) ^ (1 / pK k)) ^ pK k = pK k - 1 := by
  rw [one_div, Real.rpow_inv_rpow (by linarith) (by linarith)]

/-- `(p - 1)^{1/p} > 0`. -/
private lemma rk_tstar_pos {k : ℕ} (hq : 1 < pK k) : 0 < (pK k - 1) ^ (1 / pK k) :=
  rpow_pos_of_pos (by linarith) _

/-- `φ` decreases on `(0, (p-1)^{1/p}]`, as `phi_strictAntiOn` for `k = 3`: there
`φ'(t) = 1 - (p-1)t^{-p} < 0`. -/
private lemma rk_phi_strictAntiOn {k : ℕ} (hq : 1 < pK k) :
    StrictAntiOn (phiK k) (Set.Ioc 0 ((pK k - 1) ^ (1 / pK k))) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · intro x hx
    exact (rk_phi_hasDerivAt k hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(rk_phi_hasDerivAt k hx.1).deriv]
    have h1 : x ^ pK k < pK k - 1 := by
      rw [← rk_tstar_pow hq]
      exact rpow_lt_rpow hx.1.le hx.2 (by linarith)
    have h2 : 0 < x ^ pK k := rpow_pos_of_pos hx.1 _
    rw [rpow_neg hx.1.le]
    have : 1 < (pK k - 1) * (x ^ pK k)⁻¹ := by
      rw [← div_eq_mul_inv, one_lt_div h2]; exact h1
    nlinarith

/-- `φ` increases on `[(p-1)^{1/p}, ∞)`, as `phi_strictMonoOn` for `k = 3`. -/
private lemma rk_phi_strictMonoOn {k : ℕ} (hq : 1 < pK k) :
    StrictMonoOn (phiK k) (Set.Ici ((pK k - 1) ^ (1 / pK k))) := by
  have h0 := rk_tstar_pos hq
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro x hx
    exact (rk_phi_hasDerivAt k (h0.trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := h0.trans hx
    rw [(rk_phi_hasDerivAt k hx0).deriv]
    have h1 : pK k - 1 < x ^ pK k := by
      rw [← rk_tstar_pow hq]
      exact rpow_lt_rpow h0.le hx (by linarith)
    have h2 : 0 < x ^ pK k := rpow_pos_of_pos hx0 _
    rw [rpow_neg hx0.le]
    have : (pK k - 1) * (x ^ pK k)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one h2]; exact h1
    nlinarith

/-- `f` is strictly concave on `[(p-1)^{1/p}, ∞)`: there `f' = p/φ` decreases, as `φ` increases. -/
private lemma rk_fK_strictConcaveOn {k : ℕ} (hq : 1 < pK k) :
    StrictConcaveOn ℝ (Set.Ici ((pK k - 1) ^ (1 / pK k))) (fKk k) := by
  have h0 := rk_tstar_pos hq
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici _)
  · intro x hx
    exact (rk_fK_hasDerivAt k (h0.trans_le hx)).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    have hx0 : 0 < x := h0.trans hx
    have hy0 : 0 < y := h0.trans hy
    rw [rk_deriv_fK k hx0, rk_deriv_fK k hy0]
    have := rk_phi_strictMonoOn hq (Set.mem_Ici.2 hx.le) (Set.mem_Ici.2 hy.le) hxy
    exact div_lt_div_of_pos_left (by linarith) (rk_phi_pos k hx0) this

/-- Changing one coordinate changes a sum by the difference of the two terms. -/
private lemma rk_sum_update {k : ℕ} (g : ℝ → ℝ) (x : Fin k → ℝ) (j : Fin k) (c : ℝ) :
    ∑ l, g (Function.update x j c l) = ∑ l, g (x l) - g (x j) + g c := by
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ (fun l => g (x l)) (mem_univ j)]
  simp only [Function.update_self]
  rw [sum_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]]
  ring

/-- `rk_sum_update` for the sum of the coordinates. -/
private lemma rk_sum_update_id {k : ℕ} (x : Fin k → ℝ) (j : Fin k) (c : ℝ) :
    ∑ l, Function.update x j c l = ∑ l, x l - x j + c := by
  simpa using rk_sum_update id x j c

/-! ### The boundary of the cube -/

/-- A product over the coordinates other than `x`, as a product with a condition. -/
private lemma rk_prod_erase_eq {n : ℕ} (a : Fin n → ℝ) (x : Fin n) :
    ∏ i ∈ univ.erase x, a i = ∏ i, if i ≠ x then a i else 1 := by
  rw [← filter_ne' univ x, prod_filter]

/-- Without the coordinate `j.succAbove l`, the product is `a j` times the product without `l` of
the other coordinates. -/
private lemma rk_prod_erase_succAbove {m : ℕ} (a : Fin (m + 1) → ℝ) (j : Fin (m + 1)) (l : Fin m) :
    ∏ i ∈ univ.erase (j.succAbove l), a i = a j * ∏ i ∈ univ.erase l, a (j.succAbove i) := by
  rw [rk_prod_erase_eq, rk_prod_erase_eq, Fin.prod_univ_succAbove _ j,
    ite_eq_left (Fin.ne_succAbove j l)]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  simp only [ne_eq, Fin.succAbove_right_inj]

/-- `lhsK` split at the coordinate `j`: the term of `j`, and the terms of the other coordinates. -/
private lemma rk_lhsK_succAbove {m : ℕ} (a : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    lhsK (m + 1) a = ((1 - a j) * ∏ i ∈ univ.erase j, a i) ^ (1 / pK (m + 1)) +
      ∑ l : Fin m, ((1 - a (j.succAbove l)) *
        (a j * ∏ i ∈ univ.erase l, a (j.succAbove i))) ^ (1 / pK (m + 1)) := by
  unfold lhsK
  rw [Fin.sum_univ_succAbove _ j]
  congr 1
  exact sum_congr rfl fun l _ => by rw [rk_prod_erase_succAbove]

/-- A product of numbers of `[0, 1]` lies in `[0, 1]`. -/
private lemma rk_prod_mem {n : ℕ} (s : Finset (Fin n)) (a : Fin n → ℝ)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) : 0 ≤ ∏ i ∈ s, a i ∧ ∏ i ∈ s, a i ≤ 1 :=
  ⟨prod_nonneg fun i _ => (ha i).1, prod_le_one₀ (fun i _ => (ha i).1) fun i _ => (ha i).2⟩

/-- (`rem:k:boundary`) The boundary cases by induction on `k`: if some `aⱼ` is `0` or `1`, the
inequality for `k - 1` (whose exponent `1/p_{k-1}` is smaller) gives it for `k`. -/
theorem lhsK_boundary {k : ℕ} (hk : 3 ≤ k)
    (ih : ∀ a : Fin (k - 1) → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) → lhsK (k - 1) a ≤ 1)
    (a : Fin k → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hj : ∃ j, a j = 0 ∨ a j = 1) : lhsK k a ≤ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have ih' : ∀ a : Fin m → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) → lhsK m a ≤ 1 := ih
  obtain ⟨hq1, -, -⟩ := pK_bounds hk
  have hr : 0 < 1 / pK (m + 1) := by positivity
  obtain ⟨j, hj⟩ := hj
  rw [rk_lhsK_succAbove a j]
  rcases hj with h0 | h1
  · -- `a j = 0`: one term, `(∏_{i ≠ j} aᵢ)^{1/p} ≤ 1`
    rw [h0]
    simp only [zero_mul, mul_zero, zero_rpow hr.ne', sum_const_zero, add_zero, sub_zero, one_mul]
    obtain ⟨h0', h1'⟩ := rk_prod_mem (univ.erase j) a ha
    exact rpow_le_one h0' h1' hr.le
  · -- `a j = 1`: the inequality for `k - 1`, whose exponent `1/p_{k-1}` is smaller
    rw [h1]
    simp only [sub_self, zero_mul, zero_rpow hr.ne', zero_add, one_mul]
    have hq' : pK (m + 1) < pK m := pK_lt_pred hk
    have hr' : 1 / pK m ≤ 1 / pK (m + 1) := one_div_le_one_div_of_le (by linarith) hq'.le
    have hq'' : 0 < 1 / pK m := by
      have := rk_one_lt_pK (k := m) (by omega); positivity
    refine le_trans ?_ (ih' (fun i => a (j.succAbove i)) fun i => ha _)
    unfold lhsK
    refine sum_le_sum fun l _ => ?_
    obtain ⟨hp0, hp1⟩ := rk_prod_mem (univ.erase l) (fun i => a (j.succAbove i)) fun i => ha _
    have hb0 : 0 ≤ 1 - a (j.succAbove l) := by linarith [(ha (j.succAbove l)).2]
    have hb1 : 1 - a (j.succAbove l) ≤ 1 := by linarith [(ha (j.succAbove l)).1]
    exact rpow_le_rpow_of_exponent_ge' (mul_nonneg hb0 hp0)
      (by nlinarith) hq''.le hr'

/-! ### Inside the cube: the critical points of `F` -/

/-- (`rem:k:rewrite`) Inside `(0, 1)ᵏ`, the one-dimensional inequality is `F ≥ 0` at
`xⱼ = ((1 - aⱼ)/aⱼ)^{1/p}`. -/
theorem lhsK_le_one_iff {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℝ) (ha : ∀ j, 0 < a j ∧ a j < 1) :
    lhsK k a ≤ 1 ↔ 0 ≤ FK k fun j => ((1 - a j) / a j) ^ (1 / pK k) := by
  have hq := rk_one_lt_pK hk
  have hq0 : pK k ≠ 0 := by linarith
  set x : Fin k → ℝ := fun j => ((1 - a j) / a j) ^ (1 / pK k) with hx
  set P := ∏ i, a i with hPdef
  have hP : 0 < P := prod_pos fun i _ => (ha i).1
  have hb : ∀ j, 0 ≤ (1 - a j) / a j := fun j => div_nonneg (by linarith [(ha j).2]) (ha j).1.le
  have hxpos : ∀ j, 0 < x j := fun j =>
    rpow_pos_of_pos (div_pos (by linarith [(ha j).2]) (ha j).1) _
  have hS : 0 < ∑ j, x j :=
    sum_pos (fun j _ => hxpos j) ⟨⟨0, by omega⟩, mem_univ _⟩
  have hlhs : lhsK k a = P ^ (1 / pK k) * ∑ j, x j := by
    unfold lhsK
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have : (1 - a j) * ∏ i ∈ univ.erase j, a i = (1 - a j) / a j * P := by
      rw [hPdef, ← mul_prod_erase univ a (mem_univ j)]
      field_simp [(ha j).1.ne']
    rw [this, mul_rpow (hb j) hP.le, mul_comm]
  have hf : ∑ j, fKk k (x j) = -log P := by
    have : ∀ j, fKk k (x j) = -log (a j) := by
      intro j
      unfold fKk
      simp only [hx]
      rw [← rpow_mul (hb j), one_div_mul_cancel hq0, rpow_one]
      have : 1 + (1 - a j) / a j = (a j)⁻¹ := by field_simp [(ha j).1.ne']; ring
      rw [this, log_inv]
    simp only [this, sum_neg_distrib]
    rw [log_prod]
    intro i _
    exact (ha i).1.ne'
  unfold FK
  rw [hf, hlhs, ← log_le_log_iff (by positivity) one_pos, log_one,
    log_mul (by positivity) hS.ne', log_rpow hP]
  have e : 1 / pK k * log P + log (∑ j, x j) = (log P + pK k * log (∑ j, x j)) / pK k := by
    field_simp
  rw [e, div_le_iff₀ (by linarith), zero_mul]
  constructor <;> intro h <;> linarith

/-- (`rem:k:crit`) At a local minimum of `F` in `(0, ∞)ᵏ`, the point is critical. -/
theorem isCritK_of_isLocalMin {k : ℕ} (hk : 2 ≤ k) (x : Fin k → ℝ) (hx : ∀ j, 0 < x j)
    (h : IsLocalMin (FK k) x) : IsCritK k x := by
  intro j
  have hq := rk_one_lt_pK hk
  set S := ∑ i, x i with hSdef
  have hS : 0 < S := sum_pos (fun i _ => hx i) ⟨j, mem_univ j⟩
  have hloc : IsLocalMin (fun t => FK k (Function.update x j t)) (x j) := by
    have h' : IsLocalMin (FK k) ((fun t => Function.update x j t) (x j)) := by
      simpa using h
    exact h'.comp_continuous (continuous_const.update j continuous_id).continuousAt
  have hfun : (fun t => FK k (Function.update x j t)) =
      fun t => (∑ l, fKk k (x l) - fKk k (x j) + fKk k t) - pK k * log (S - x j + t) := by
    funext t
    unfold FK
    rw [rk_sum_update (fKk k), rk_sum_update_id]
  rw [hfun] at hloc
  have hd : HasDerivAt
      (fun t => (∑ l, fKk k (x l) - fKk k (x j) + fKk k t) - pK k * log (S - x j + t))
      (pK k / phiK k (x j) - pK k * (1 / S)) (x j) := by
    have h1 := (rk_fK_hasDerivAt k (hx j)).const_add (∑ l, fKk k (x l) - fKk k (x j))
    have h2 := (((hasDerivAt_id (x j)).const_add (S - x j)).log
      (by simp only [id]; linarith)).const_mul (pK k)
    refine (h1.sub h2).congr_deriv ?_
    simp
  have h0 := hloc.hasDerivAt_eq_zero hd
  have hφ := rk_phi_pos k (hx j)
  have key : pK k / phiK k (x j) = pK k / S := by rw [mul_one_div] at h0; linarith
  rw [div_eq_div_iff hφ.ne' hS.ne'] at key
  exact (mul_left_cancel₀ (by linarith) key).symm

/-- (`rem:k:twovalues`) At a critical point the coordinates take at most two values ("as before"):
`φ` decreases then increases. -/
theorem isCritK_two_values {k : ℕ} (hk : 3 ≤ k) (x : Fin k → ℝ) (hx : ∀ j, 0 < x j)
    (h : IsCritK k x) : ∃ s t : ℝ, ∀ j, x j = s ∨ x j = t := by
  have hq := (pK_bounds hk).1
  set ts := (pK k - 1) ^ (1 / pK k)
  by_cases h1 : ∃ j, x j ≤ ts
  · obtain ⟨j₁, hj₁⟩ := h1
    by_cases h2 : ∃ j, ts ≤ x j
    · obtain ⟨j₂, hj₂⟩ := h2
      refine ⟨x j₁, x j₂, fun j => ?_⟩
      rcases le_total (x j) ts with hj | hj
      · exact Or.inl ((rk_phi_strictAntiOn hq).injOn ⟨hx j, hj⟩ ⟨hx j₁, hj₁⟩
          (by rw [h j, h j₁]))
      · exact Or.inr ((rk_phi_strictMonoOn hq).injOn hj hj₂ (by rw [h j, h j₂]))
    · push Not at h2
      refine ⟨x j₁, x j₁, fun j => Or.inl ?_⟩
      exact (rk_phi_strictAntiOn hq).injOn ⟨hx j, (h2 j).le⟩ ⟨hx j₁, hj₁⟩ (by rw [h j, h j₁])
  · push Not at h1
    let j₀ : Fin k := ⟨0, by omega⟩
    refine ⟨x j₀, x j₀, fun j => Or.inl ?_⟩
    exact (rk_phi_strictMonoOn hq).injOn (h1 j).le (h1 j₀).le (by rw [h j, h j₀])

/-- (`rem:k:system`) With `a` coordinates `x` and `b` coordinates `z`, `u = x^{-p}` and `v = z/x` solve
`u = a - 1 + bv` and `uv^{1-p} = a + (b-1)v`. -/
theorem critK_system {k a b : ℕ} {x z : ℝ} (hx : 0 < x) (hz : 0 < z)
    (h₁ : phiK k x = a * x + b * z) (h₂ : phiK k z = a * x + b * z) :
    x ^ (-pK k) = a - 1 + b * (z / x) ∧
      x ^ (-pK k) * (z / x) ^ (1 - pK k) = a + (b - 1) * (z / x) := by
  unfold phiK at h₁ h₂
  have ex : x ^ (1 - pK k) = x * x ^ (-pK k) := by
    rw [show 1 - pK k = 1 + -pK k by ring, rpow_add hx, rpow_one]
  have e2 : x ^ (-pK k) * (z / x) ^ (1 - pK k) = z ^ (1 - pK k) / x := by
    rw [div_rpow hz.le hx.le, ex]; field_simp
  constructor
  · rw [eq_comm, ← sub_eq_zero]
    have : (a - 1 + b * (z / x) - x ^ (-pK k)) * x = 0 := by
      field_simp
      linear_combination -h₁ + ex
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hx.ne'
  · rw [e2, div_eq_iff hx.ne']
    field_simp
    linear_combination h₂

/-- `u'(v) = (b-1)v^{p-1} + (a + (b-1)v)(p-1)v^{p-2}`. -/
private lemma rk_uCurve_hasDerivAt (k a b : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (uCurve k a b)
      ((b - 1) * y ^ (pK k - 1) + (a + (b - 1) * y) * ((pK k - 1) * y ^ (pK k - 1 - 1))) y := by
  have h1 := Real.hasDerivAt_rpow_const (p := pK k - 1) (Or.inl hy.ne')
  have h2 := ((hasDerivAt_id y).const_mul ((b : ℝ) - 1)).const_add (a : ℝ)
  refine (h2.mul h1).congr_deriv ?_
  simp

/-- (`rem:k:dvdu`) For `a, b ≥ 1`, `u` increases with `v`, so the curve is the graph of a function
`v(u)`, and `dv/du = v/((b-1)vᵖ + (p-1)u) > 0`. -/
theorem uCurve_deriv {k a b : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) {v : ℝ} (hv : 0 < v) :
    StrictMonoOn (uCurve k a b) (Set.Ioi 0) ∧
      ∃ u', HasDerivAt (uCurve k a b) u' v ∧ 0 < u' ∧
        1 / u' = v / ((b - 1) * v ^ pK k + (pK k - 1) * uCurve k a b v) := by
  have hq := (pK_bounds hk).1
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hpos : ∀ y : ℝ, 0 < y → 0 < (b - 1) * y ^ (pK k - 1) +
      (a + (b - 1) * y) * ((pK k - 1) * y ^ (pK k - 1 - 1)) := by
    intro y hy
    have : 0 ≤ ((b : ℝ) - 1) * y ^ (pK k - 1) := mul_nonneg (by linarith) (by positivity)
    have : 0 < ((a : ℝ) + (b - 1) * y) * ((pK k - 1) * y ^ (pK k - 1 - 1)) :=
      mul_pos (by nlinarith) (mul_pos (by linarith) (by positivity))
    linarith
  refine ⟨?_, _, rk_uCurve_hasDerivAt k a b hv, hpos v hv, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro y hy; exact (rk_uCurve_hasDerivAt k a b hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioi] at hy
      rw [(rk_uCurve_hasDerivAt k a b hy).deriv]; exact hpos y hy
  · have e1 : v ^ (pK k - 1) * v = v ^ pK k := by rw [← rpow_add_one hv.ne']; ring_nf
    have e2 : v ^ (pK k - 1 - 1) * v = v ^ (pK k - 1) := by rw [← rpow_add_one hv.ne']; ring_nf
    have hD : 0 < ((b : ℝ) - 1) * v ^ pK k + (pK k - 1) * uCurve k a b v := by
      unfold uCurve
      have : 0 ≤ ((b : ℝ) - 1) * v ^ pK k := mul_nonneg (by linarith) (by positivity)
      have : 0 < (pK k - 1) * (((a : ℝ) + (b - 1) * v) * v ^ (pK k - 1)) :=
        mul_pos (by linarith) (mul_pos (by nlinarith) (by positivity))
      linarith
    rw [div_eq_div_iff (hpos v hv).ne' hD.ne']
    unfold uCurve
    linear_combination (-((b : ℝ) - 1)) * e1 - ((pK k - 1) * (a + (b - 1) * v)) * e2

/-- (`rem:k:d2vdu2`) The convexity of `v(u)` for `b = 1`: `u(v) = a v^{p-1}` is strictly concave, so
its inverse `v(u)` is convex, as the sketch says. -/
theorem uCurve_concave_one {k a : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a) :
    StrictConcaveOn ℝ (Set.Ioi 0) (uCurve k a 1) := by
  obtain ⟨hq1, hq2, -⟩ := pK_bounds hk
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc := Real.strictConcaveOn_rpow (p := pK k - 1) (by linarith) (by linarith)
  refine ⟨convex_Ioi 0, fun x hx y hy hxy μ ν hμ hν hμν => ?_⟩
  have := hc.2 (Set.mem_Ici.2 (le_of_lt hx)) (Set.mem_Ici.2 (le_of_lt hy)) hxy hμ hν hμν
  have := mul_lt_mul_of_pos_left this ha'
  simp only [uCurve, Nat.cast_one, sub_self, zero_mul, add_zero, smul_eq_mul] at this ⊢
  linarith

/-- The second derivative of `u(v)`: `u''(v) = (p-1) v^{p-3} (a(p-2) + (b-1)p v)`; then
`d²v/du² = -u''(v)/u'(v)³ = (p-1)v((2-p)u - 2(b-1)vᵖ)/D³`, `D = (b-1)vᵖ + (p-1)u`. -/
theorem uCurve_second_deriv {k a b : ℕ} {v : ℝ} (hv : 0 < v) :
    HasDerivAt (deriv (uCurve k a b))
      ((pK k - 1) * v ^ (pK k - 3) * (a * (pK k - 2) + (b - 1) * pK k * v)) v := by
  have heq : deriv (uCurve k a b) =ᶠ[𝓝 v] fun y => (b - 1) * y ^ (pK k - 1) +
      (a + (b - 1) * y) * ((pK k - 1) * y ^ (pK k - 1 - 1)) := by
    filter_upwards [Ioi_mem_nhds hv] with y hy using (rk_uCurve_hasDerivAt k a b hy).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have h1 := Real.hasDerivAt_rpow_const (p := pK k - 1) (Or.inl hv.ne')
  have h2 := Real.hasDerivAt_rpow_const (p := pK k - 1 - 1) (Or.inl hv.ne')
  have h3 := ((hasDerivAt_id v).const_mul ((b : ℝ) - 1)).const_add (a : ℝ)
  refine ((h1.const_mul ((b : ℝ) - 1)).add (h3.mul (h2.const_mul (pK k - 1)))).congr_deriv ?_
  have e1 : v ^ (pK k - 1 - 1) = v ^ (pK k - 3) * v := by
    rw [← rpow_add_one hv.ne']; ring_nf
  have e2 : v ^ (pK k - 1 - 1 - 1) = v ^ (pK k - 3) := by ring_nf
  simp only [id]
  rw [e2, e1]
  ring

/-- **The sketch's formula is wrong** (`rem:k:d2vdu2:formula`), already for `b = 1`: at `k = 3`,
`a = 2`, `b = 1`, `v = 2`, `-u''(v)/u'(v)³` differs from the sketch's
`((p-1)/vᵖ)(dv/du)(2-p)u/((b-1)vᵖ + (p-1)u)` with `dv/du = 1/u'(v)`. -/
theorem uCurve_formula_false :
    -((pK 3 - 1) * (2 : ℝ) ^ (pK 3 - 3) * (2 * (pK 3 - 2))) /
        ((2 : ℝ) * (pK 3 - 1) * (2 : ℝ) ^ (pK 3 - 2)) ^ 3 ≠
      (pK 3 - 1) / (2 : ℝ) ^ pK 3 * (1 / ((2 : ℝ) * (pK 3 - 1) * (2 : ℝ) ^ (pK 3 - 2))) *
        ((2 - pK 3) * uCurve 3 2 1 2 / ((pK 3 - 1) * uCurve 3 2 1 2)) := by
  rw [pK_three]
  have hp1 := three_halves_lt_p
  have hp2 := p_lt_two
  set w := (2 : ℝ) ^ p with hw
  have hw0 : 0 < w := by positivity
  have e3 : (2 : ℝ) ^ (p - 3) = w / 8 := by
    rw [rpow_sub (by norm_num), hw]; norm_num
  have e2 : (2 : ℝ) ^ (p - 2) = w / 4 := by
    rw [rpow_sub (by norm_num), hw]; norm_num
  have eu : uCurve 3 2 1 2 = w := by
    unfold uCurve; rw [pK_three, rpow_sub_one (by norm_num)]; push_cast; ring
  rw [e3, e2, eu]
  intro h
  have hq : 0 < p - 1 := by linarith
  have hq' : 0 < 2 - p := by linarith
  field_simp at h
  nlinarith [mul_pos hq hq', mul_pos (mul_pos hq hq') hw0]

/-- `1.6 ≤ p_4 ≤ 1.64`, from `p_4 · 2 log 2 = 8 log 2 - 3 log 3`. -/
private lemma rk_pK_four : 1.6 ≤ pK 4 ∧ pK 4 ≤ 1.64 := by
  have h := rk_pK_mul_log (k := 4) (by norm_num)
  have h4 : log ((4 : ℕ) : ℝ) = 2 * log 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  rw [h4, show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num] at h
  push_cast at h
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have l3 := Real.log_three_gt_d9
  have l3' := Real.log_three_lt_d9
  constructor <;> nlinarith

/-- `3^{3/5} ≥ 1.92`, as `1.92⁵ < 27`. -/
private lemma rk_three_rpow : (1.92 : ℝ) ≤ (3 : ℝ) ^ (3 / 5 : ℝ) := by
  by_contra h
  push Not at h
  have := pow_lt_pow_left₀ h (by positivity) (by norm_num : (5 : ℕ) ≠ 0)
  rw [← rpow_natCast, ← rpow_mul (by norm_num)] at this
  norm_num at this

/-- `2^{16/25} ≤ 1.56`, as `2^{16} < 1.56^{25}`. -/
private lemma rk_two_rpow : (2 : ℝ) ^ (16 / 25 : ℝ) ≤ 1.56 := by
  by_contra h
  push Not at h
  have := pow_lt_pow_left₀ h (by positivity) (by norm_num : (25 : ℕ) ≠ 0)
  have e : ((2 : ℝ) ^ (16 / 25 : ℝ)) ^ (25 : ℕ) = 2 ^ 16 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
  rw [e] at this
  norm_num at this

/-- **The step of the sketch that fails** (`rem:k:d2vdu2:false`): for `k = 4` and `a = b = 2`, `u(v)` is not
concave on `(0, ∞)`, so `v(u)` is not convex: the sign of `d²v/du²` is that of
`(2-p)u - 2(b-1)vᵖ`, negative for `v > 1/2` here. -/
theorem uCurve_not_concave : ¬ ConcaveOn ℝ (Set.Ioi 0) (uCurve 4 2 2) := by
  intro h
  obtain ⟨hq1, hq2⟩ := rk_pK_four
  have h3 : (1.92 : ℝ) ≤ (3 : ℝ) ^ (pK 4 - 1) :=
    rk_three_rpow.trans (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have h2 : (2 : ℝ) ^ (pK 4 - 1) ≤ 1.56 :=
    (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans rk_two_rpow
  have := h.2 (show (1 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.2 one_pos)
    (show (3 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.2 (by norm_num))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  rw [show (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (3 : ℝ) = 2 by norm_num] at this
  simp only [uCurve, smul_eq_mul, one_rpow] at this
  push_cast at this
  nlinarith

/-- **The second-order condition**, a step that the proof adds to the sketch: at a local minimum of `F`, a
value above `(p-1)^{1/p}`, where `f'' < 0`, is taken by one coordinate at most; so at a minimum with
two values, `b = 1`. -/
theorem critK_one_large {k : ℕ} (hk : 3 ≤ k) (x : Fin k → ℝ)
    (h : IsLocalMin (FK k) x) {i j : Fin k} (hij : i ≠ j) (hi : (pK k - 1) ^ (1 / pK k) < x i) :
    x j ≠ x i := by
  intro hji
  have hq := (pK_bounds hk).1
  set ts := (pK k - 1) ^ (1 / pK k)
  set T := x i
  -- the path `h ↦ x + h eᵢ - h eⱼ`
  set g : ℝ → (Fin k → ℝ) := fun h => Function.update (Function.update x i (T + h)) j (T - h)
  have hg0 : g 0 = x := by
    simp only [g, add_zero, sub_zero]
    rw [Function.update_eq_self, ← hji, Function.update_eq_self]
  have hgc : Continuous g := by
    show Continuous fun h : ℝ => Function.update (Function.update x i (T + h)) j (T - h)
    exact (continuous_const.update i (by fun_prop)).update j (by fun_prop)
  have hloc : IsLocalMin (FK k ∘ g) 0 := by
    rw [← hg0] at h
    exact h.comp_continuous hgc.continuousAt
  -- `F(g h) = F(x) - 2 f(T) + f(T + h) + f(T - h)`
  have hF : ∀ h, FK k (g h) = FK k x - 2 * fKk k T + fKk k (T + h) + fKk k (T - h) := by
    intro h
    have hji' : j ≠ i := fun e => hij e.symm
    unfold FK
    simp only [g]
    rw [rk_sum_update (fKk k), rk_sum_update (fKk k), rk_sum_update_id, rk_sum_update_id,
      Function.update_of_ne hji', hji, show x i = T from rfl,
      show ∑ l, x l - T + (T + h) - T + (T - h) = ∑ l, x l by ring]
    ring
  -- a small `h > 0` with `T - h > t*`
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), FK k (g 0) ≤ FK k (g h) ∧ h ∈ Set.Ioo 0 (T - ts) :=
    Filter.Eventually.and (Filter.Eventually.filter_mono nhdsWithin_le_nhds hloc)
      (Ioo_mem_nhdsGT (by linarith))
  obtain ⟨h, hmin, hh⟩ := hev.exists
  rw [hF, hF, add_zero, sub_zero] at hmin
  -- `f'' < 0` above `t*`: `f(T + h) + f(T - h) < 2 f(T)`, against the local minimum
  have hcc := (rk_fK_strictConcaveOn hq).2 (show T + h ∈ Set.Ici ts by
      simp only [Set.mem_Ici]; linarith [hh.1])
    (show T - h ∈ Set.Ici ts by simp only [Set.mem_Ici]; linarith [hh.2])
    (by linarith [hh.1]) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at hcc
  rw [show 1 / 2 * (T + h) + 1 / 2 * (T - h) = T by ring] at hcc
  linarith

/-- Three zeros `a < b < c` of a strictly concave function: impossible, as the chord lies below. -/
private lemma rk_three_zeros {s : Set ℝ} {h : ℝ → ℝ} (hh : StrictConcaveOn ℝ s h) {a b c : ℝ}
    (ha : a ∈ s) (hc : c ∈ s) (hab : a < b) (hbc : b < c)
    (h0a : h a = 0) (h0b : h b = 0) (h0c : h c = 0) : False := by
  have hac : 0 < c - a := by linarith
  have := hh.2 ha hc (by linarith : a ≠ c)
    (show 0 < (c - b) / (c - a) from div_pos (by linarith) hac)
    (show 0 < (b - a) / (c - a) from div_pos (by linarith) hac) (by field_simp; ring)
  have e : ((c - b) / (c - a)) • a + ((b - a) / (c - a)) • c = b := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e, h0a, h0b, h0c] at this
  simp at this

/-- A strictly concave function has at most two zeros. -/
private lemma rk_two_zeros {s : Set ℝ} {h : ℝ → ℝ} (hh : StrictConcaveOn ℝ s h) {a b c : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (h0a : h a = 0) (h0b : h b = 0) (h0c : h c = 0)
    (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  by_contra hbc
  rcases hab.lt_or_gt with h1 | h1 <;> rcases hac.lt_or_gt with h2 | h2 <;>
    rcases (Ne.lt_or_gt hbc) with h3 | h3
  all_goals first
    | exact rk_three_zeros hh ha hc h1 h3 h0a h0b h0c
    | exact rk_three_zeros hh ha hb h2 h3 h0a h0c h0b
    | exact rk_three_zeros hh hb hc h1 h2 h0b h0a h0c
    | exact rk_three_zeros hh hc hb h2 h1 h0c h0a h0b
    | exact rk_three_zeros hh hb ha h3 h2 h0b h0c h0a
    | exact rk_three_zeros hh hc ha h3 h1 h0c h0b h0a

/-- (`rem:k:two`) For `b = 1`, `a = k - 1`: the system has at most two solutions `(u, v)`, one of them
`u = k - 1`, `v = 1`, since `v(u) = (u/(k-1))^{1/(p-1)}` is convex. -/
theorem system_one_roots {k : ℕ} (hk : 3 ≤ k) :
    ∃ u₁, ∀ u v : ℝ, 0 < u → 0 < v → u = k - 2 + v → u * v ^ (1 - pK k) = k - 1 →
      (u = k - 1 ∧ v = 1) ∨ u = u₁ := by
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
  -- `H(v) = u(v) - (k - 2 + v)`, strictly concave as `u(v) = (k-1) v^{p-1}` is
  set H : ℝ → ℝ := fun v => uCurve k (k - 1) 1 v - ((k : ℝ) - 2 + v) with hHdef
  have hH : StrictConcaveOn ℝ (Set.Ioi 0) H := by
    refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have := (uCurve_concave_one hk (by omega : 1 ≤ k - 1)).2 hx hy hxy ha hb hab
    simp only [H, smul_eq_mul] at this ⊢
    have e : a * ((k : ℝ) - 2 + x) + b * ((k : ℝ) - 2 + y) = (k : ℝ) - 2 + (a * x + b * y) := by
      linear_combination ((k : ℝ) - 2) * hab
    linarith
  have hH1 : H 1 = 0 := by
    simp only [H, uCurve, hcast, one_rpow]; push_cast; ring
  -- a solution of the system gives a zero of `H`
  have hroot : ∀ u v : ℝ, 0 < u → 0 < v → u = k - 2 + v → u * v ^ (1 - pK k) = k - 1 →
      H v = 0 := by
    intro u v _ hv h1 h2
    have e : v ^ (1 - pK k) * v ^ (pK k - 1) = 1 := by rw [← rpow_add hv]; simp
    simp only [H, uCurve, hcast]
    push_cast
    rw [← h2, ← h1]
    linear_combination u * e
  classical
  by_cases hex : ∃ v, 0 < v ∧ H v = 0 ∧ v ≠ 1
  · obtain ⟨v₁, hv₁, hHv₁, hv₁1⟩ := hex
    refine ⟨k - 2 + v₁, fun u v hu hv h1 h2 => ?_⟩
    by_cases hv1 : v = 1
    · left; exact ⟨by rw [h1, hv1]; ring, hv1⟩
    · right
      rw [h1, rk_two_zeros hH (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 hv) (Set.mem_Ioi.2 hv₁) hH1
        (hroot u v hu hv h1 h2) hHv₁ (Ne.symm hv1) (Ne.symm hv₁1)]
  · push Not at hex
    refine ⟨0, fun u v hu hv h1 h2 => Or.inl ?_⟩
    have hv1 : v = 1 := by
      by_contra hv1; exact hv1 (hex v hv (hroot u v hu hv h1 h2))
    exact ⟨by rw [h1, hv1]; ring, hv1⟩

/-- (`rem:k:zero`) At `x = z = (k-1)^{-1/p}` the point is critical and `F` vanishes, by the definition
of `p_k`. -/
theorem FK_symm {k : ℕ} (hk : 3 ≤ k) :
    IsCritK k (fun _ => ((k : ℝ) - 1) ^ (-(1 / pK k))) ∧
      FK k (fun _ => ((k : ℝ) - 1) ^ (-(1 / pK k))) = 0 := by
  obtain ⟨hq1, -, -⟩ := pK_bounds hk
  have hk1 : (2 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hq0 : pK k ≠ 0 := by linarith
  set x₀ := ((k : ℝ) - 1) ^ (-(1 / pK k)) with hx₀
  have hx0 : 0 < x₀ := rpow_pos_of_pos (by linarith) _
  have hneg : x₀ ^ (-pK k) = (k : ℝ) - 1 := by
    rw [hx₀, ← rpow_mul (by linarith)]
    rw [show -(1 / pK k) * -pK k = 1 by field_simp, rpow_one]
  have hpos : x₀ ^ pK k = ((k : ℝ) - 1)⁻¹ := by
    rw [← hneg, rpow_neg hx0.le, inv_inv]
  have h1q : x₀ ^ (1 - pK k) = x₀ * ((k : ℝ) - 1) := by
    rw [show 1 - pK k = 1 + -pK k by ring, rpow_add hx0, rpow_one, hneg]
  have hsum : ∑ _i : Fin k, x₀ = k * x₀ := by simp
  constructor
  · intro j; simp only [phiK]; rw [h1q, hsum]; ring
  · unfold FK fKk
    rw [hsum]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hpos]
    have e1 : 1 + ((k : ℝ) - 1)⁻¹ = k / (k - 1) := by field_simp; ring
    rw [e1, log_div (by positivity) (by linarith), log_mul (by positivity) hx0.ne', hx₀,
      log_rpow (by linarith)]
    have := rk_pK_mul_log (k := k) (by omega)
    have e2 : pK k * (-(1 / pK k) * log ((k : ℝ) - 1)) = -log ((k : ℝ) - 1) := by
      field_simp
    linear_combination (-1 : ℝ) * this - e2

/-- `z(x) = x^{1-p} - (k-2)x`: at a critical point with `k - 1` coordinates `x`, the last one. -/
private noncomputable def rk_z (k : ℕ) (x : ℝ) : ℝ := x ^ (1 - pK k) - ((k : ℝ) - 2) * x

private lemma rk_z_hasDerivAt (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (rk_z k) ((1 - pK k) * x ^ (-pK k) - ((k : ℝ) - 2)) x := by
  have h := Real.hasDerivAt_rpow_const (p := 1 - pK k) (Or.inl hx.ne')
  rw [show 1 - pK k - 1 = -pK k by ring] at h
  exact (h.sub ((hasDerivAt_id x).const_mul ((k : ℝ) - 2))).congr_deriv (by simp)

/-- `z'(x) < 0`. -/
private lemma rk_z_deriv_neg {k : ℕ} (hk : 3 ≤ k) {x : ℝ} (hx : 0 < x) :
    (1 - pK k) * x ^ (-pK k) - ((k : ℝ) - 2) < 0 := by
  have hq := (pK_bounds hk).1
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have : 0 < x ^ (-pK k) := rpow_pos_of_pos hx _
  nlinarith

/-- `G'(x) = z'(x)(f'(z(x)) - f'(x))`, as `(k-1)x + z(x) = φ(x)` and `f' = p/φ`. -/
private lemma rk_GK_hasDerivAt (k : ℕ) {x : ℝ} (hx : 0 < x) (hz : 0 < rk_z k x) :
    HasDerivAt (GK k) (((1 - pK k) * x ^ (-pK k) - ((k : ℝ) - 2)) *
      (pK k / phiK k (rk_z k x) - pK k / phiK k x)) x := by
  have hφe : ((k : ℝ) - 1) * x + rk_z k x = phiK k x := by unfold rk_z phiK; ring
  have hφ := rk_phi_pos k hx
  have h1 := (rk_fK_hasDerivAt k hx).const_mul ((k : ℝ) - 1)
  have h2 := (rk_fK_hasDerivAt k hz).comp x (rk_z_hasDerivAt k hx)
  have h3' : HasDerivAt (fun y => ((k : ℝ) - 1) * y + rk_z k y)
      (((k : ℝ) - 1) + ((1 - pK k) * x ^ (-pK k) - ((k : ℝ) - 2))) x :=
    (((hasDerivAt_id' x).const_mul ((k : ℝ) - 1)).add (rk_z_hasDerivAt k hx)).congr_deriv
      (by ring)
  have h3 := (h3'.log (by rw [hφe]; exact hφ.ne')).const_mul (pK k)
  show HasDerivAt (fun y => ((k : ℝ) - 1) * fKk k y + fKk k (rk_z k y) -
    pK k * log (((k : ℝ) - 1) * y + rk_z k y)) _ x
  refine ((h1.add h2).sub h3).congr_deriv ?_
  rw [hφe]
  field_simp
  ring

/-- (`rem:k:localmin`) `f''((k-1)^{-1/p}) > 0`, which follows from `p > k/(k-1)`, and the symmetric
critical point is a strict local minimum of `G`. -/
theorem GK_localMin {k : ℕ} (hk : 3 ≤ k) :
    (∃ f₂, HasDerivAt (deriv (fKk k)) f₂ (((k : ℝ) - 1) ^ (-(1 / pK k))) ∧ 0 < f₂) ∧
      ∀ᶠ x in nhdsWithin (((k : ℝ) - 1) ^ (-(1 / pK k))) {(((k : ℝ) - 1) ^ (-(1 / pK k)))}ᶜ,
        GK k (((k : ℝ) - 1) ^ (-(1 / pK k))) < GK k x := by
  obtain ⟨hq1, hq2, hq3⟩ := pK_bounds hk
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hq0 : pK k ≠ 0 := by linarith
  set x₀ := ((k : ℝ) - 1) ^ (-(1 / pK k)) with hx₀
  have hx0 : 0 < x₀ := rpow_pos_of_pos (by linarith) _
  have hneg : x₀ ^ (-pK k) = (k : ℝ) - 1 := by
    rw [hx₀, ← rpow_mul (by linarith)]
    rw [show -(1 / pK k) * -pK k = 1 by field_simp, rpow_one]
  have h1q : x₀ ^ (1 - pK k) = x₀ * ((k : ℝ) - 1) := by
    rw [show 1 - pK k = 1 + -pK k by ring, rpow_add hx0, rpow_one, hneg]
  have hz0 : rk_z k x₀ = x₀ := by unfold rk_z; rw [h1q]; ring
  -- `φ'(x₀) = 1 - (p - 1)(k - 1) < 0`, from `p > k/(k-1)`
  have hφ'0 : 1 + (1 - pK k) * x₀ ^ (-pK k) < 0 := by
    rw [hneg]
    rw [div_lt_iff₀ (by linarith)] at hq3
    nlinarith
  have hφ0 : 0 < phiK k x₀ := rk_phi_pos k hx0
  -- `f''(x₀) = -p φ'(x₀)/φ(x₀)² > 0`
  set f₂ := pK k * (-(1 + (1 - pK k) * x₀ ^ (-pK k)) / phiK k x₀ ^ 2) with hf₂def
  have hf₂ : HasDerivAt (deriv (fKk k)) f₂ x₀ := by
    have heq : deriv (fKk k) =ᶠ[𝓝 x₀] fun y => pK k * (phiK k y)⁻¹ := by
      filter_upwards [Ioi_mem_nhds hx0] with y hy
      rw [rk_deriv_fK k hy, div_eq_mul_inv]
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    exact ((rk_phi_hasDerivAt k hx0).inv hφ0.ne').const_mul (pK k)
  have hf₂pos : 0 < f₂ := mul_pos (by linarith) (div_pos (by linarith) (by positivity))
  refine ⟨⟨f₂, hf₂, hf₂pos⟩, ?_⟩
  -- `N(x) = f'(z(x)) - f'(x)`: `N(x₀) = 0`, `N'(x₀) = f''(x₀)(z'(x₀) - 1) < 0`
  set N : ℝ → ℝ := fun y => deriv (fKk k) (rk_z k y) - deriv (fKk k) y with hNdef
  set z₁ := (1 - pK k) * x₀ ^ (-pK k) - ((k : ℝ) - 2)
  have hz₁ : z₁ < 0 := rk_z_deriv_neg hk hx0
  have hN : HasDerivAt N (f₂ * z₁ - f₂) x₀ := by
    have h1 : HasDerivAt (deriv (fKk k)) f₂ (rk_z k x₀) := by rw [hz0]; exact hf₂
    exact (h1.comp x₀ (rk_z_hasDerivAt k hx0)).sub hf₂
  have hN0 : N x₀ = 0 := by simp only [N, hz0, sub_self]
  have hN' : f₂ * z₁ - f₂ < 0 := by nlinarith
  have hslope : ∀ᶠ y in 𝓝[≠] x₀, slope N x₀ y < 0 :=
    (hasDerivAt_iff_tendsto_slope.1 hN).eventually (gt_mem_nhds hN')
  have hzc : ContinuousAt (rk_z k) x₀ := (rk_z_hasDerivAt k hx0).continuousAt
  have hev1 : ∀ᶠ y in 𝓝 x₀, 0 < y ∧ 0 < rk_z k y :=
    (eventually_gt_nhds hx0).and (hzc.eventually (eventually_gt_nhds (by rw [hz0]; exact hx0)))
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ y, |y - x₀| < δ →
      (0 < y ∧ 0 < rk_z k y) ∧ (y ≠ x₀ → slope N x₀ y < 0) := by
    have := hev1.and (eventually_nhdsWithin_iff.1 hslope)
    rcases Metric.eventually_nhds_iff.1 this with ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun y hy => h (by rwa [Real.dist_eq])⟩
  -- `G' = z' N` on the ball: `N` has the sign of `x₀ - y` and `z' < 0`
  have hG : ∀ y, |y - x₀| < δ →
      HasDerivAt (GK k) (((1 - pK k) * y ^ (-pK k) - ((k : ℝ) - 2)) * N y) y := by
    intro y hy
    obtain ⟨⟨hy0, hzy⟩, -⟩ := hball y hy
    have := rk_GK_hasDerivAt k hy0 hzy
    simp only [N, rk_deriv_fK k hzy, rk_deriv_fK k hy0]
    exact this
  have hNsign : ∀ y, |y - x₀| < δ → (y < x₀ → 0 < N y) ∧ (x₀ < y → N y < 0) := by
    intro y hy
    have hs := (hball y hy).2
    rw [slope_def_field, hN0, sub_zero] at hs
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hs h.ne
      exact (div_neg_iff.1 this).elim (fun h' => h'.1) (fun h' => absurd h'.2 (by linarith))
    · have := hs h.ne'
      exact (div_neg_iff.1 this).elim (fun h' => absurd h'.2 (by linarith)) (fun h' => h'.1)
  have hcont : ContinuousOn (GK k) (Set.Icc (x₀ - δ / 2) (x₀ + δ / 2)) := by
    intro y hy
    refine (hG y ?_).continuousAt.continuousWithinAt
    rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have hanti : StrictAntiOn (GK k) (Set.Icc (x₀ - δ / 2) x₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hcont.mono (Set.Icc_subset_Icc le_rfl (by linarith)))
    intro y hy
    rw [interior_Icc] at hy
    have hy' : |y - x₀| < δ := by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
    rw [(hG y hy').deriv]
    exact mul_neg_of_neg_of_pos (rk_z_deriv_neg hk (hball y hy').1.1) ((hNsign y hy').1 hy.2)
  have hmono : StrictMonoOn (GK k) (Set.Icc x₀ (x₀ + δ / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hcont.mono (Set.Icc_subset_Icc (by linarith) le_rfl))
    intro y hy
    rw [interior_Icc] at hy
    have hy' : |y - x₀| < δ := by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
    rw [(hG y hy').deriv]
    exact mul_pos_of_neg_of_neg (rk_z_deriv_neg hk (hball y hy').1.1) ((hNsign y hy').2 hy.1)
  have hnear : ∀ᶠ y in 𝓝 x₀, |y - x₀| < δ / 2 := by
    rw [Metric.eventually_nhds_iff]
    exact ⟨δ / 2, by linarith, fun y hy => by rwa [Real.dist_eq] at hy⟩
  filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with y hy hne
  rw [abs_lt] at hy
  rcases lt_or_gt_of_ne (show y ≠ x₀ from hne) with hlt | hgt
  · exact hanti ⟨by linarith, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
  · exact hmono ⟨le_rfl, by linarith⟩ ⟨hgt.le, by linarith⟩ hgt

/-- (`rem:k:pos`) `F > 0` at the other critical point with `b = 1`: otherwise `G`, which has a strict
local minimum `0` at the symmetric point, would have a third critical point between them. -/
theorem FK_pos_other {k : ℕ} (hk : 3 ≤ k) (x : Fin k → ℝ) (hx : ∀ j, 0 < x j) (hc : IsCritK k x)
    (s t : ℝ) (hst : s ≠ t) (j₀ : Fin k) (hj₀ : x j₀ = t) (hs : ∀ j, j ≠ j₀ → x j = s) :
    0 < FK k x := by
  obtain ⟨hq1, hq2, hq3⟩ := pK_bounds hk
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hq0 : pK k ≠ 0 := by linarith
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨j₁, hj₁⟩ := exists_ne j₀
  have hs0 : 0 < s := hs j₁ hj₁ ▸ hx j₁
  have ht0 : 0 < t := hj₀ ▸ hx j₀
  -- `F(x) = G(s)`, with `t = z(s)`
  have hsplit : ∀ g : ℝ → ℝ, ∑ i, g (x i) = ((k : ℝ) - 1) * g s + g t := by
    intro g
    rw [← add_sum_erase _ _ (mem_univ j₀), hj₀,
      sum_congr rfl (fun i hi => by rw [hs i (ne_of_mem_erase hi)]), sum_const,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
    ring
  have hsum : ∑ i, x i = ((k : ℝ) - 1) * s + t := hsplit id
  have hφs : phiK k s = ((k : ℝ) - 1) * s + t := by rw [← hsum, ← hs j₁ hj₁]; exact hc j₁
  have hφt : phiK k t = ((k : ℝ) - 1) * s + t := by rw [← hsum, ← hj₀]; exact hc j₀
  have htz : t = rk_z k s := by unfold rk_z; unfold phiK at hφs; linarith
  have hFG : FK k x = GK k s := by
    unfold FK
    rw [hsplit (fKk k), hsum]
    show _ = ((k : ℝ) - 1) * fKk k s + fKk k (rk_z k s) -
      pK k * log (((k : ℝ) - 1) * s + rk_z k s)
    rw [← htz]
  -- `G` vanishes at the symmetric point `x₀`
  set x₀ := ((k : ℝ) - 1) ^ (-(1 / pK k)) with hx₀
  have hx0 : 0 < x₀ := rpow_pos_of_pos (by linarith) _
  have hneg : x₀ ^ (-pK k) = (k : ℝ) - 1 := by
    rw [hx₀, ← rpow_mul (by linarith)]
    rw [show -(1 / pK k) * -pK k = 1 by field_simp, rpow_one]
  have hz0 : rk_z k x₀ = x₀ := by
    unfold rk_z
    rw [show 1 - pK k = 1 + -pK k by ring, rpow_add hx0, rpow_one, hneg]
    ring
  have hG0 : GK k x₀ = 0 := by
    have h := (FK_symm hk).2
    unfold FK at h
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    show ((k : ℝ) - 1) * fKk k x₀ + fKk k (rk_z k x₀) -
      pK k * log (((k : ℝ) - 1) * x₀ + rk_z k x₀) = 0
    rw [← hx₀] at h
    rw [hz0, show ((k : ℝ) - 1) * x₀ + x₀ = k * x₀ by ring]
    linear_combination h
  -- the system at `(s, t)`: `s^{-p}` is the second root `u₁`
  have hsys := critK_system (k := k) (a := k - 1) (b := 1) hs0 ht0
    (by rw [hφs, hcast]; ring) (by rw [hφt, hcast]; ring)
  rw [hcast] at hsys
  push_cast at hsys
  obtain ⟨u₁, hu₁⟩ := system_one_roots hk
  have hroot : ∀ c : ℝ, 0 < c → 0 < rk_z k c → phiK k (rk_z k c) = phiK k c →
      c ^ (-pK k) = (k : ℝ) - 1 ∨ c ^ (-pK k) = u₁ := by
    intro c hc0 hzc h
    have hφc : phiK k c = ((k - 1 : ℕ) : ℝ) * c + ((1 : ℕ) : ℝ) * rk_z k c := by
      rw [hcast]; unfold rk_z phiK; ring
    have hsc := critK_system hc0 hzc hφc (h.trans hφc)
    rw [hcast] at hsc
    push_cast at hsc
    rcases hu₁ (c ^ (-pK k)) (rk_z k c / c) (by positivity) (by positivity) (by linarith [hsc.1])
      (by linarith [hsc.2]) with h1 | h1
    · exact Or.inl h1.1
    · exact Or.inr h1
  have hsu : s ^ (-pK k) = u₁ := by
    rcases hu₁ (s ^ (-pK k)) (t / s) (by positivity) (by positivity) (by linarith [hsys.1])
      (by linarith [hsys.2]) with ⟨-, h⟩ | h
    · exact absurd ((div_eq_one_iff_eq hs0.ne').1 h).symm hst
    · exact h
  have hsx₀ : s ≠ x₀ := by
    intro h
    have : t / s = 1 := by
      have := hsys.1
      rw [h, hneg] at this
      rw [h]
      linarith
    exact hst ((div_eq_one_iff_eq hs0.ne').1 this).symm
  -- `y ↦ y^{-p}` is injective on `(0, ∞)`
  have hinj : ∀ a b : ℝ, 0 < a → 0 < b → a ^ (-pK k) = b ^ (-pK k) → a = b := by
    intro a b ha hb h
    by_contra hab
    rcases lt_or_gt_of_ne hab with h' | h'
    · exact (rpow_lt_rpow_of_neg ha h' (by linarith)).ne' h
    · exact (rpow_lt_rpow_of_neg hb h' (by linarith)).ne h
  -- by contradiction: `G(s) ≤ 0`
  by_contra hle
  push Not at hle
  rw [hFG] at hle
  set lo := min s x₀
  set hi := max s x₀
  have hlohi : lo < hi := min_lt_max.2 hsx₀
  have hlo0 : 0 < lo := lt_min hs0 hx0
  -- on `[lo, hi]`, `z > 0`: `c^{-p} ≥ min(s^{-p}, x₀^{-p}) > k - 2`
  have hzpos : ∀ c ∈ Set.Icc lo hi, 0 < rk_z k c := by
    intro c hcI
    have hc0 : 0 < c := hlo0.trans_le hcI.1
    have hu : (k : ℝ) - 2 < c ^ (-pK k) := by
      have h1 : hi ^ (-pK k) ≤ c ^ (-pK k) := rpow_le_rpow_of_nonpos hc0 hcI.2 (by linarith)
      have h2 : (k : ℝ) - 2 < hi ^ (-pK k) := by
        rcases le_total s x₀ with h | h
        · rw [show hi = x₀ from max_eq_right h, hneg]; linarith
        · rw [show hi = s from max_eq_left h, hsys.1]
          have : 0 < t / s := by positivity
          linarith
      linarith
    unfold rk_z
    rw [show 1 - pK k = 1 + -pK k by ring, rpow_add hc0, rpow_one]
    nlinarith
  have hGd : ∀ c ∈ Set.Icc lo hi, HasDerivAt (GK k) (((1 - pK k) * c ^ (-pK k) - ((k : ℝ) - 2)) *
      (pK k / phiK k (rk_z k c) - pK k / phiK k c)) c :=
    fun c hcI => rk_GK_hasDerivAt k (hlo0.trans_le hcI.1) (hzpos c hcI)
  have hcont : ContinuousOn (GK k) (Set.Icc lo hi) :=
    fun c hcI => (hGd c hcI).continuousAt.continuousWithinAt
  -- `G > 0` near `x₀`, inside `(lo, hi)` (the local minimum)
  have hloc := (GK_localMin hk).2
  obtain ⟨y, hy, hyI⟩ : ∃ y, GK k x₀ < GK k y ∧ y ∈ Set.Ioo lo hi := by
    rcases lt_or_gt_of_ne hsx₀ with hlt | hgt
    · have hI : Set.Ioo lo hi = Set.Ioo s x₀ := by
        simp only [lo, hi, min_eq_left hlt.le, max_eq_right hlt.le]
      rw [hI]
      exact ((hloc.filter_mono (nhdsWithin_mono _
        (show Set.Iio x₀ ⊆ {x₀}ᶜ from fun y hy => Set.mem_compl_singleton_iff.2 (ne_of_lt hy)))).and
        (Ioo_mem_nhdsLT hlt)).exists
    · have hI : Set.Ioo lo hi = Set.Ioo x₀ s := by
        simp only [lo, hi, min_eq_right hgt.le, max_eq_left hgt.le]
      rw [hI]
      exact ((hloc.filter_mono (nhdsWithin_mono _
        (show Set.Ioi x₀ ⊆ {x₀}ᶜ from fun y hy => Set.mem_compl_singleton_iff.2 (ne_of_gt hy)))).and
        (Ioo_mem_nhdsGT hgt)).exists
  rw [hG0] at hy
  -- the maximum of `G` on `[lo, hi]` is inside: a third critical point
  obtain ⟨c, hcI, hcmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hlohi.le) hcont
  have hGc : 0 < GK k c := lt_of_lt_of_le hy (hcmax (Set.Ioo_subset_Icc_self hyI))
  have hend : ∀ e, (e = s ∨ e = x₀) → GK k e ≤ 0 := by
    rintro e (rfl | rfl)
    · exact hle
    · exact hG0.le
  have hclo : c ≠ lo := by
    intro h
    have : GK k lo ≤ 0 := hend lo (by rcases min_choice s x₀ with h' | h' <;> simp [lo, h'])
    rw [h] at hGc; linarith
  have hchi : c ≠ hi := by
    intro h
    have : GK k hi ≤ 0 := hend hi (by rcases max_choice s x₀ with h' | h' <;> simp [hi, h'])
    rw [h] at hGc; linarith
  have hcIoo : c ∈ Set.Ioo lo hi := ⟨lt_of_le_of_ne hcI.1 (Ne.symm hclo), lt_of_le_of_ne hcI.2 hchi⟩
  have hc0 : 0 < c := hlo0.trans hcIoo.1
  have hd0 := (hcmax.isLocalMax (Icc_mem_nhds hcIoo.1 hcIoo.2)).hasDerivAt_eq_zero (hGd c hcI)
  rcases mul_eq_zero.1 hd0 with h | h
  · exact absurd h (rk_z_deriv_neg hk hc0).ne
  have hφeq : phiK k (rk_z k c) = phiK k c := by
    have hφ1 := rk_phi_pos k (hzpos c hcI)
    have hφ2 := rk_phi_pos k hc0
    rw [sub_eq_zero, div_eq_div_iff hφ1.ne' hφ2.ne'] at h
    exact (mul_left_cancel₀ hq0 h).symm
  rcases hroot c hc0 (hzpos c hcI) hφeq with h' | h'
  · -- `c = x₀`
    rw [← hneg] at h'
    have := hinj c x₀ hc0 hx0 h'
    rcases le_total s x₀ with h'' | h''
    · exact hchi (by rw [this]; exact (max_eq_right h'').symm)
    · exact hclo (by rw [this]; exact (min_eq_right h'').symm)
  · -- `c = s`
    rw [← hsu] at h'
    have := hinj c s hc0 hs0 h'
    rcases le_total s x₀ with h'' | h''
    · exact hclo (by rw [this]; exact (min_eq_left h'').symm)
    · exact hchi (by rw [this]; exact (max_eq_left h'').symm)

/-! ### Near the boundary -/

/-- `∏(1 - cᵢ) ≤ 1 - ∑ cᵢ + (∑ cᵢ)²/2` for `cᵢ ∈ [0, 1]`. -/
private lemma rk_prod_one_sub_le {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ 1) :
    ∏ i ∈ s, (1 - c i) ≤ 1 - ∑ i ∈ s, c i + (∑ i ∈ s, c i) ^ 2 / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have ih' := ih fun i hi => hc i (mem_insert_of_mem hi)
    obtain ⟨hca0, hca1⟩ := hc a (mem_insert_self a s)
    have hP : 0 ≤ ∏ i ∈ s, (1 - c i) :=
      prod_nonneg fun i hi => by linarith [(hc i (mem_insert_of_mem hi)).2]
    have hσ : 0 ≤ ∑ i ∈ s, c i := sum_nonneg fun i hi => (hc i (mem_insert_of_mem hi)).1
    have := mul_le_mul_of_nonneg_left ih' (by linarith : 0 ≤ 1 - c a)
    nlinarith [mul_nonneg hca0 (sq_nonneg (∑ i ∈ s, c i))]

/-- `∏(1 - cᵢ) ≤ 1 - (∑ cᵢ)/2` for `cᵢ ∈ [0, 1]` and `∑ cᵢ ≤ 1`, as `corner_prod` for three
factors. -/
private lemma rk_prod_one_sub_le_half {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ 1) (hs : ∑ i ∈ s, c i ≤ 1) :
    ∏ i ∈ s, (1 - c i) ≤ 1 - (∑ i ∈ s, c i) / 2 := by
  have h := rk_prod_one_sub_le s c hc
  have hσ : 0 ≤ ∑ i ∈ s, c i := sum_nonneg fun i hi => (hc i hi).1
  nlinarith

/-- A product of numbers of `[0, 1]` is at most their mean: `#s ∏ bᵢ ≤ ∑ bᵢ`. -/
private lemma rk_card_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) : (s.card : ℝ) * ∏ i ∈ s, b i ≤ ∑ i ∈ s, b i := by
  have h : ∀ i ∈ s, ∏ j ∈ s, b j ≤ b i := by
    intro i hi
    rw [← mul_prod_erase s b hi]
    have h1 : ∏ j ∈ s.erase i, b j ≤ 1 :=
      prod_le_one₀ (fun j hj => (hb j (mem_of_mem_erase hj)).1)
        fun j hj => (hb j (mem_of_mem_erase hj)).2
    nlinarith [(hb i hi).1]
  calc (s.card : ℝ) * ∏ i ∈ s, b i = ∑ _i ∈ s, ∏ j ∈ s, b j := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, b i := sum_le_sum h

/-- **Near the corner `(0, 1, …, 1)`, and the region `aⱼ ≤ ε`**, as `corner` and `small` for `k = 3`.
Write `aⱼ = α`, `aᵢ = 1 - βᵢ` for `i ≠ j`, and `s = α + ∑ βᵢ`. Near the corner (`s ≤ δ`), the term of
`j` is at most `(1 - s/2)^{1/p} ≤ 1 - s/(2p)` by the concavity of `x ↦ x^{1/p}`, and each other term
at most `(βᵢ α)^{1/p} ≤ s^{2/p}`; since `p < 2`, the sum is at most `1` for `δ` small. Away from the
corner (`s > δ`, `α ≤ δ/2`), the term of `j` is at most `(∏_{i ≠ j} aᵢ)^{1/p}`, the value on the face
`aⱼ = 0`, which is at most `(1 - η)^{1/p}` there, and each other term is at most `α^{1/p}`: the
continuity in `α` of the paper, with an explicit bound, gives a sum at most `1` for `α` small. -/
private lemma rk_small {k : ℕ} (hk : 3 ≤ k) : ∃ ε > 0, ∀ a : Fin k → ℝ,
    (∀ j, 0 ≤ a j ∧ a j ≤ 1) → ∀ j, a j ≤ ε → lhsK k a ≤ 1 := by
  obtain ⟨hq1, hq2, -⟩ := pK_bounds hk
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set q := pK k with hqdef
  set r := 1 / q with hrdef
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hrdef, div_le_one (by linarith)]; linarith
  have h2r : 0 < 2 * r - 1 := by
    rw [hrdef]
    have : 1 < 2 / q := by rw [lt_div_iff₀ (by linarith)]; linarith
    linarith [show 2 * (1 / q) = 2 / q by ring]
  have hK : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  -- the radius `δ` of the corner
  set c₀ := r / (2 * ((k : ℝ) - 1)) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set δ := min 1 (c₀ ^ (1 / (2 * r - 1))) with hδdef
  have hδ0 : 0 < δ := lt_min one_pos (rpow_pos_of_pos hc₀0 _)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδpow : δ ^ (2 * r - 1) ≤ c₀ := by
    calc δ ^ (2 * r - 1) ≤ (c₀ ^ (1 / (2 * r - 1))) ^ (2 * r - 1) :=
          rpow_le_rpow hδ0.le (min_le_right _ _) h2r.le
      _ = c₀ := by rw [← rpow_mul hc₀0.le, one_div_mul_cancel h2r.ne', rpow_one]
  -- away from the corner
  set η := δ / (2 * ((k : ℝ) - 1)) with hηdef
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hηdef, div_le_one (by positivity)]; linarith
  set ε := min (δ / 2) ((r * η / ((k : ℝ) - 1)) ^ q) with hεdef
  have hε0 : 0 < ε := lt_min (by positivity) (rpow_pos_of_pos (by positivity) _)
  refine ⟨ε, hε0, fun a ha j hj => ?_⟩
  have hcard : ((univ.erase j).card : ℝ) = (k : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
  -- the terms `l ≠ j` are at most `((1 - aₗ) aⱼ)^{1/p}`
  have hTl : ∀ l ∈ univ.erase j, ((1 - a l) * ∏ i ∈ univ.erase l, a i) ^ r ≤
      ((1 - a l) * a j) ^ r := by
    intro l hl
    have hjl : j ∈ univ.erase l := mem_erase.2 ⟨fun h => (ne_of_mem_erase hl) h.symm, mem_univ _⟩
    have hprod : ∏ i ∈ univ.erase l, a i ≤ a j := by
      rw [← mul_prod_erase _ a hjl]
      obtain ⟨h0, h1⟩ := rk_prod_mem ((univ.erase l).erase j) a ha
      nlinarith [(ha j).1]
    obtain ⟨h0, -⟩ := rk_prod_mem (univ.erase l) a ha
    have hb : 0 ≤ 1 - a l := by linarith [(ha l).2]
    exact rpow_le_rpow (mul_nonneg hb h0) (mul_le_mul_of_nonneg_left hprod hb) hr0.le
  unfold lhsK
  rw [← add_sum_erase _ _ (mem_univ j)]
  have hsum_le : ∑ l ∈ univ.erase j, ((1 - a l) * ∏ i ∈ univ.erase l, a i) ^ (1 / pK k) ≤
      ∑ l ∈ univ.erase j, ((1 - a l) * a j) ^ r := sum_le_sum hTl
  set σ := ∑ i ∈ univ.erase j, (1 - a i) with hσdef
  have hσ0 : 0 ≤ σ := sum_nonneg fun i _ => by linarith [(ha i).2]
  obtain ⟨hP0, hP1⟩ := rk_prod_mem (univ.erase j) a ha
  have hβ : ∀ l ∈ univ.erase j, 1 - a l ≤ σ := fun l hl =>
    single_le_sum (f := fun i => 1 - a i) (fun i _ => by linarith [(ha i).2]) hl
  by_cases hs : a j + σ ≤ δ
  · -- the corner
    set s := a j + σ with hsdef
    have hs0 : 0 ≤ s := by linarith [(ha j).1]
    -- the term of `j`: `(1 - aⱼ) ∏_{i ≠ j} aᵢ = ∏ (1 - cᵢ) ≤ 1 - s/2`
    have hprod : (1 - a j) * ∏ i ∈ univ.erase j, a i ≤ 1 - s / 2 := by
      set c : Fin k → ℝ := fun i => if i = j then a j else 1 - a i with hcdef
      have hc : ∀ i ∈ (univ : Finset (Fin k)), 0 ≤ c i ∧ c i ≤ 1 := by
        intro i _
        simp only [hcdef]
        split_ifs
        · exact ha j
        · constructor <;> linarith [(ha i).1, (ha i).2]
      have hsum : ∑ i, c i = s := by
        rw [← add_sum_erase _ _ (mem_univ j)]
        simp only [hcdef, ite_eq_left rfl, hsdef, hσdef]
        congr 1
        exact sum_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi)
      have hprod' : ∏ i, (1 - c i) = (1 - a j) * ∏ i ∈ univ.erase j, a i := by
        rw [← mul_prod_erase _ _ (mem_univ j)]
        simp only [hcdef, ite_eq_left rfl]
        congr 1
        exact prod_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi)]; ring
      rw [← hprod', ← hsum]
      exact rk_prod_one_sub_le_half univ c hc (by rw [hsum]; linarith)
    have hTj : ((1 - a j) * ∏ i ∈ univ.erase j, a i) ^ (1 / pK k) ≤ 1 - r * s / 2 := by
      calc ((1 - a j) * ∏ i ∈ univ.erase j, a i) ^ (1 / pK k) ≤ (1 - s / 2) ^ r :=
            rpow_le_rpow (mul_nonneg (by linarith [(ha j).2]) hP0) hprod hr0.le
        _ = (1 + -(s / 2)) ^ r := by ring_nf
        _ ≤ 1 + r * -(s / 2) := rpow_one_add_le_one_add_mul_self (by linarith) hr0.le hr1
        _ = 1 - r * s / 2 := by ring
    -- the other terms: `((1 - aₗ) aⱼ)^{1/p} ≤ (s · s)^{1/p} = s^{2/p} ≤ s δ^{2/p - 1}`
    have hss : (s * s) ^ r ≤ s * c₀ := by
      rcases hs0.eq_or_lt with h | h
      · rw [← h]; simp [zero_rpow hr0.ne']
      · rw [mul_rpow h.le h.le, ← rpow_add h, show r + r = 1 + (2 * r - 1) by ring,
          rpow_add h, rpow_one]
        exact mul_le_mul_of_nonneg_left
          ((rpow_le_rpow h.le hs h2r.le).trans hδpow) h.le
    have hTl' : ∀ l ∈ univ.erase j, ((1 - a l) * a j) ^ r ≤ s * c₀ := by
      intro l hl
      refine le_trans (rpow_le_rpow (mul_nonneg (by linarith [(ha l).2]) (ha j).1) ?_ hr0.le) hss
      exact mul_le_mul (by linarith [hβ l hl, (ha j).1]) (by linarith) (ha j).1 hs0
    have : ∑ l ∈ univ.erase j, ((1 - a l) * a j) ^ r ≤ ((k : ℝ) - 1) * (s * c₀) := by
      calc ∑ l ∈ univ.erase j, ((1 - a l) * a j) ^ r ≤ ∑ _l ∈ univ.erase j, s * c₀ :=
            sum_le_sum hTl'
        _ = ((k : ℝ) - 1) * (s * c₀) := by rw [sum_const, nsmul_eq_mul, hcard]
    have hc₀' : ((k : ℝ) - 1) * (s * c₀) = r * s / 2 := by
      rw [hc₀]; field_simp
    linarith
  · -- away from the corner: `∑_{i ≠ j} (1 - aᵢ) > δ/2`, so `∏_{i ≠ j} aᵢ ≤ 1 - η`
    push Not at hs
    have hajε : a j ≤ δ / 2 := hj.trans (min_le_left _ _)
    have hσδ : δ / 2 < σ := by linarith
    have hPη : ∏ i ∈ univ.erase j, a i ≤ 1 - η := by
      have h := rk_card_mul_prod_le (univ.erase j) a fun i _ => ha i
      rw [hcard] at h
      have e : ∑ i ∈ univ.erase j, a i = ((k : ℝ) - 1) - σ := by
        rw [hσdef, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, mul_one]; ring
      rw [e] at h
      have : ((k : ℝ) - 1) * η = δ / 2 := by rw [hηdef]; field_simp
      nlinarith
    have hTj : ((1 - a j) * ∏ i ∈ univ.erase j, a i) ^ (1 / pK k) ≤ 1 - r * η := by
      calc ((1 - a j) * ∏ i ∈ univ.erase j, a i) ^ (1 / pK k) ≤ (1 - η) ^ r := by
            refine rpow_le_rpow (mul_nonneg (by linarith [(ha j).2]) hP0) ?_ hr0.le
            nlinarith [(ha j).1]
        _ = (1 + -η) ^ r := by ring_nf
        _ ≤ 1 + r * -η := rpow_one_add_le_one_add_mul_self (by linarith) hr0.le hr1
        _ = 1 - r * η := by ring
    have hTl' : ∀ l ∈ univ.erase j, ((1 - a l) * a j) ^ r ≤ r * η / ((k : ℝ) - 1) := by
      intro l _
      calc ((1 - a l) * a j) ^ r ≤ ε ^ r := by
            refine rpow_le_rpow (mul_nonneg (by linarith [(ha l).2]) (ha j).1) ?_ hr0.le
            nlinarith [(ha l).1, (ha l).2, (ha j).1]
        _ ≤ ((r * η / ((k : ℝ) - 1)) ^ q) ^ r :=
            rpow_le_rpow hε0.le (min_le_right _ _) hr0.le
        _ = r * η / ((k : ℝ) - 1) := by
            rw [← rpow_mul (by positivity), hrdef, mul_one_div_cancel (by linarith), rpow_one]
    have : ∑ l ∈ univ.erase j, ((1 - a l) * a j) ^ r ≤ r * η := by
      calc ∑ l ∈ univ.erase j, ((1 - a l) * a j) ^ r ≤ ∑ _l ∈ univ.erase j, r * η / ((k : ℝ) - 1) :=
            sum_le_sum hTl'
        _ = r * η := by rw [sum_const, nsmul_eq_mul, hcard]; field_simp
    linarith

/-- **The region `aⱼ ≥ 1 - ε₂`, the other coordinates `≥ ε₁`**, as `face_one` and `outside` for
`k = 3`. On the face `aⱼ = 1` the sum is the one of `k - 1` functions with the exponent `1/p_k`,
each base at most `1 - ε₁`; as `1/p_k > 1/p_{k-1}`, it is at most
`θ = (1 - ε₁)^{1/p_k - 1/p_{k-1}} < 1` times the sum with the exponent `1/p_{k-1}`, which is at most
`1`: a strict inequality, as (5) for `k = 3`. Near the face these terms only decrease, and the term
of `j` is at most `(1 - aⱼ)^{1/p}`, so the sum is at most `1` when `(1 - aⱼ)^{1/p} ≤ 1 - θ`. -/
private lemma rk_large {k : ℕ} (hk : 3 ≤ k)
    (ih : ∀ a : Fin (k - 1) → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) → lhsK (k - 1) a ≤ 1)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) : ∃ ε₂ > 0, ∀ a : Fin k → ℝ,
      (∀ j, ε₁ ≤ a j ∧ a j ≤ 1) → ∀ j, 1 - ε₂ ≤ a j → lhsK k a ≤ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have ih' : ∀ a : Fin m → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) → lhsK m a ≤ 1 := ih
  obtain ⟨hq1, -, -⟩ := pK_bounds hk
  have hq' : pK (m + 1) < pK m := pK_lt_pred hk
  have hqm : 1 < pK m := rk_one_lt_pK (by omega)
  set r := 1 / pK (m + 1) with hrdef
  set r' := 1 / pK m with hr'def
  have hr0 : 0 < r := by positivity
  have hr'0 : 0 < r' := by positivity
  have hrr : r' < r := one_div_lt_one_div_of_lt (by linarith) hq'
  set θ := (1 - ε₁) ^ (r - r') with hθdef
  have hθ0 : 0 ≤ θ := rpow_nonneg (by linarith) _
  have hθ1 : θ < 1 := rpow_lt_one (by linarith) (by linarith) (by linarith)
  refine ⟨(1 - θ) ^ pK (m + 1), rpow_pos_of_pos (by linarith) _, fun a ha j hj => ?_⟩
  have ha' : ∀ i, 0 ≤ a i ∧ a i ≤ 1 := fun i => ⟨hε₁.le.trans (ha i).1, (ha i).2⟩
  rw [rk_lhsK_succAbove a j]
  -- the term of `j`
  have hTj : ((1 - a j) * ∏ i ∈ univ.erase j, a i) ^ r ≤ 1 - θ := by
    obtain ⟨hP0, hP1⟩ := rk_prod_mem (univ.erase j) a ha'
    have hb0 : 0 ≤ 1 - a j := by linarith [(ha j).2]
    calc ((1 - a j) * ∏ i ∈ univ.erase j, a i) ^ r ≤ ((1 - θ) ^ pK (m + 1)) ^ r := by
          refine rpow_le_rpow (mul_nonneg hb0 hP0) ?_ hr0.le
          nlinarith
      _ = 1 - θ := by
          rw [← rpow_mul (by linarith), hrdef, mul_one_div_cancel (by linarith), rpow_one]
  -- the other terms: the inequality for `k - 1`
  have hTl : ∀ l : Fin m, ((1 - a (j.succAbove l)) *
      (a j * ∏ i ∈ univ.erase l, a (j.succAbove i))) ^ r ≤
      θ * ((1 - a (j.succAbove l)) * ∏ i ∈ univ.erase l, a (j.succAbove i)) ^ r' := by
    intro l
    obtain ⟨hp0, hp1⟩ := rk_prod_mem (univ.erase l) (fun i => a (j.succAbove i)) fun i => ha' _
    set b := (1 - a (j.succAbove l)) * ∏ i ∈ univ.erase l, a (j.succAbove i)
    have hb0 : 0 ≤ b := mul_nonneg (by linarith [(ha (j.succAbove l)).2]) hp0
    have hb1 : b ≤ 1 - ε₁ := by
      have : b ≤ 1 - a (j.succAbove l) :=
        mul_le_of_le_one_right (by linarith [(ha (j.succAbove l)).2]) hp1
      linarith [(ha (j.succAbove l)).1]
    calc ((1 - a (j.succAbove l)) * (a j * ∏ i ∈ univ.erase l, a (j.succAbove i))) ^ r ≤
          b ^ r := by
          refine rpow_le_rpow (mul_nonneg (by linarith [(ha (j.succAbove l)).2])
            (mul_nonneg (ha' j).1 hp0)) ?_ hr0.le
          have : a j * ∏ i ∈ univ.erase l, a (j.succAbove i) ≤
              ∏ i ∈ univ.erase l, a (j.succAbove i) := mul_le_of_le_one_left hp0 (ha j).2
          exact mul_le_mul_of_nonneg_left this (by linarith [(ha (j.succAbove l)).2])
      _ = b ^ r' * b ^ (r - r') := by
          rw [← rpow_add' hb0 (by linarith), show r' + (r - r') = r by ring]
      _ ≤ b ^ r' * θ := mul_le_mul_of_nonneg_left
          (rpow_le_rpow hb0 hb1 (by linarith)) (rpow_nonneg hb0 _)
      _ = θ * b ^ r' := mul_comm _ _
  have hsum := ih' (fun i => a (j.succAbove i)) fun i => ha' _
  unfold lhsK at hsum
  have : ∑ l : Fin m, ((1 - a (j.succAbove l)) *
      (a j * ∏ i ∈ univ.erase l, a (j.succAbove i))) ^ r ≤ θ := by
    calc _ ≤ ∑ l : Fin m, θ * ((1 - a (j.succAbove l)) *
          ∏ i ∈ univ.erase l, a (j.succAbove i)) ^ r' := sum_le_sum fun l _ => hTl l
      _ = θ * lhsK m (fun i => a (j.succAbove i)) := by rw [← mul_sum]; rfl
      _ ≤ θ * 1 := mul_le_mul_of_nonneg_left (ih' _ fun i => ha' _) hθ0
      _ = θ := mul_one θ
  linarith

/-- **Outside `[ε, 1 - ε]ᵏ`**, as `outside` for `k = 3`: the regions of `rk_small` and `rk_large`. -/
private lemma rk_outside {k : ℕ} (hk : 3 ≤ k)
    (ih : ∀ a : Fin (k - 1) → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) → lhsK (k - 1) a ≤ 1) :
    ∃ ε > 0, ε < 1 / 2 ∧ ∀ a : Fin k → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) →
      (∃ j, a j < ε ∨ 1 - ε < a j) → lhsK k a ≤ 1 := by
  obtain ⟨ε₁, hε₁, hsmall⟩ := rk_small hk
  set ε₁' := min ε₁ 1
  have hε₁' : 0 < ε₁' := lt_min hε₁ one_pos
  obtain ⟨ε₂, hε₂, hlarge⟩ := rk_large hk ih hε₁' (min_le_right _ _)
  refine ⟨min ε₁' (min ε₂ (1 / 4)), lt_min hε₁' (lt_min hε₂ (by norm_num)),
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num),
    fun a ha ⟨j, hj⟩ => ?_⟩
  have h1 : min ε₁' (min ε₂ (1 / 4)) ≤ ε₁' := min_le_left _ _
  have h2 : min ε₁' (min ε₂ (1 / 4)) ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ε₁' ≤ ε₁ := min_le_left _ _
  rcases hj with hj | hj
  · exact hsmall a ha j (by linarith)
  · by_cases hi : ∃ i, a i < ε₁'
    · obtain ⟨i, hi⟩ := hi
      exact hsmall a ha i (by linarith)
    · push Not at hi
      exact hlarge a (fun i => ⟨hi i, (ha i).2⟩) j (by linarith)

/-! ### Inside: the compact box in the coordinates `xⱼ = ((1 - aⱼ)/aⱼ)^{1/p}` -/

/-- **`F ≥ 0` at a local minimum in `(0, ∞)ᵏ`**, the critical points of the compactness argument:
the point is critical (`isCritK_of_isLocalMin`); its coordinates take at most two values
(`isCritK_two_values`); with one value it is the symmetric point, where `F = 0` (`FK_symm`); with
two, the larger is above `(p-1)^{1/p}` and is taken once (`critK_one_large`), and `F > 0`
(`FK_pos_other`). Departure from the paper: the sketch counts the critical points of every split
`(a, b)` by the convexity of `v(u)`, which fails when `a, b ≥ 2` (`uCurve_not_concave`); the
second-order condition at a minimum (`critK_one_large`) leaves only the splits with one coordinate
apart, where the convexity holds. -/
private lemma rk_FK_nonneg_of_isLocalMin {k : ℕ} (hk : 3 ≤ k) (y : Fin k → ℝ)
    (hy : ∀ j, 0 < y j) (h : IsLocalMin (FK k) y) : 0 ≤ FK k y := by
  have hcrit := isCritK_of_isLocalMin (by omega) y hy h
  obtain ⟨hq1, -, -⟩ := pK_bounds hk
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hall : ∀ i j, y i = y j
  · -- one value: `φ(c) = k c`, so `c^{-p} = k - 1`
    let j₀ : Fin k := ⟨0, by omega⟩
    set c := y j₀
    have hc0 : 0 < c := hy j₀
    have hyc : y = fun _ => c := funext fun i => hall i j₀
    have hφ := hcrit j₀
    rw [hyc] at hφ
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, phiK] at hφ
    have hneg : c ^ (-pK k) = (k : ℝ) - 1 := by
      have e : c ^ (1 - pK k) = c * c ^ (-pK k) := by
        rw [show 1 - pK k = 1 + -pK k by ring, rpow_add hc0, rpow_one]
      rw [e] at hφ
      have : c * (c ^ (-pK k) - ((k : ℝ) - 1)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hc0.ne'
      · linarith
    have hcx : c = ((k : ℝ) - 1) ^ (-(1 / pK k)) := by
      rw [← hneg, ← rpow_mul hc0.le, show -pK k * -(1 / pK k) = 1 by field_simp, rpow_one]
    rw [hyc, hcx]
    exact (FK_symm hk).2.ge
  · -- two values: the larger one is taken once
    push Not at hall
    obtain ⟨i, j, hij⟩ := hall
    obtain ⟨s, t, hst⟩ := isCritK_two_values hk y hy hcrit
    have hbig : (pK k - 1) ^ (1 / pK k) < y i ∨ (pK k - 1) ^ (1 / pK k) < y j := by
      by_contra hc
      push Not at hc
      exact hij ((rk_phi_strictAntiOn hq1).injOn ⟨hy i, hc.1⟩ ⟨hy j, hc.2⟩
        (by rw [hcrit i, hcrit j]))
    obtain ⟨j₀, j₁, hj01, hj₀⟩ : ∃ j₀ j₁, y j₁ ≠ y j₀ ∧ (pK k - 1) ^ (1 / pK k) < y j₀ := by
      rcases hbig with h' | h'
      · exact ⟨i, j, Ne.symm hij, h'⟩
      · exact ⟨j, i, hij, h'⟩
    have hothers : ∀ l, l ≠ j₀ → y l = y j₁ := by
      intro l hl
      have hl' : y l ≠ y j₀ := critK_one_large hk y h (Ne.symm hl) hj₀
      rcases hst l with h1 | h1 <;> rcases hst j₁ with h2 | h2 <;> rcases hst j₀ with h3 | h3
      all_goals first
        | exact h1.trans h2.symm
        | exact absurd (h1.trans h3.symm) hl'
        | exact absurd (h2.trans h3.symm) hj01
    exact (FK_pos_other hk y hy hcrit (y j₁) (y j₀) hj01 j₀ rfl hothers).le

/-- `FK` is continuous on `(0, ∞)ᵏ`. -/
private lemma rk_FK_continuousOn {k : ℕ} (hk : 2 ≤ k) (lo : ℝ) (hlo : 0 < lo) :
    ContinuousOn (FK k) {y : Fin k → ℝ | ∀ j, lo ≤ y j} := by
  have hq := rk_one_lt_pK hk
  have hpos : ∀ y ∈ {y : Fin k → ℝ | ∀ j, lo ≤ y j}, ∀ j, 0 < y j :=
    fun y hy j => hlo.trans_le (hy j)
  set S := {y : Fin k → ℝ | ∀ j, lo ≤ y j}
  have h1 : ContinuousOn (fun y : Fin k → ℝ => ∑ j, fKk k (y j)) S := by
    refine continuousOn_finsetSum (f := fun j (y : Fin k → ℝ) => fKk k (y j)) _ fun j _ => ?_
    refine ContinuousOn.log (continuousOn_const.add ?_) fun y hy => ?_
    · exact ((continuous_apply j).rpow_const fun _ => Or.inr (by linarith)).continuousOn
    · have := rpow_pos_of_pos (hpos y hy j) (pK k); positivity
  have h2 : ContinuousOn (fun y : Fin k → ℝ => pK k * log (∑ j, y j)) S := by
    refine continuousOn_const.mul (ContinuousOn.log ?_ fun y hy => ?_)
    · exact continuousOn_finsetSum (f := fun j (y : Fin k → ℝ) => y j) _
        fun j _ => (continuous_apply j).continuousOn
    · exact (sum_pos (fun j _ => hpos y hy j) ⟨⟨0, by omega⟩, mem_univ _⟩).ne'
  exact h1.sub h2

/-- **Compactness**, as `nonneg_of_crit` for `k = 3`: on a box `[lo, hi]ᵏ` of `(0, ∞)ᵏ`, if `F ≥ 0`
on the boundary of the box, `F ≥ 0` on the box, since its minimum is on the boundary or at a local
minimum (`rk_FK_nonneg_of_isLocalMin`). -/
private lemma rk_nonneg_box {k : ℕ} (hk : 3 ≤ k) {lo hi : ℝ} (hlo : 0 < lo)
    (hbd : ∀ y : Fin k → ℝ, (∀ j, y j ∈ Set.Icc lo hi) → (∃ j, y j = lo ∨ y j = hi) →
      0 ≤ FK k y)
    (y : Fin k → ℝ) (hy : ∀ j, y j ∈ Set.Icc lo hi) : 0 ≤ FK k y := by
  set K : Set (Fin k → ℝ) := Set.univ.pi fun _ => Set.Icc lo hi
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hyK : y ∈ K := fun j _ => hy j
  have hcont : ContinuousOn (FK k) K :=
    (rk_FK_continuousOn (by omega) lo hlo).mono fun z hz j => (hz j (Set.mem_univ _)).1
  obtain ⟨y', hy'K, hmin⟩ := hK.exists_isMinOn ⟨y, hyK⟩ hcont
  have hle : FK k y' ≤ FK k y := hmin hyK
  suffices 0 ≤ FK k y' by linarith
  have hy' : ∀ j, y' j ∈ Set.Icc lo hi := fun j => hy'K j (Set.mem_univ _)
  by_cases hb : ∃ j, y' j = lo ∨ y' j = hi
  · exact hbd y' hy' hb
  · push Not at hb
    have hin : ∀ j, y' j ∈ Set.Ioo lo hi := fun j =>
      ⟨lt_of_le_of_ne (hy' j).1 (Ne.symm (hb j).1), lt_of_le_of_ne (hy' j).2 (hb j).2⟩
    have hU : Set.univ.pi (fun _ : Fin k => Set.Ioo lo hi) ∈ 𝓝 y' :=
      (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).mem_nhds fun j _ => hin j
    have hKn : K ∈ 𝓝 y' :=
      mem_of_superset hU (Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self)
    exact rk_FK_nonneg_of_isLocalMin hk y' (fun j => hlo.trans (hin j).1) (hmin.isLocalMin hKn)

/-- The inverse of the change of variables: `a = 1/(1 + xᵖ)` at `x = ((1 - a)/a)^{1/p}`. -/
private lemma rk_xK_inv {k : ℕ} (hk : 2 ≤ k) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    1 / (1 + (((1 - b) / b) ^ (1 / pK k)) ^ pK k) = b := by
  have hq := rk_one_lt_pK hk
  rw [← rpow_mul (div_nonneg (by linarith) hb0.le), one_div_mul_cancel (by linarith), rpow_one]
  field_simp
  ring

/-- The change of variables is onto `(0, ∞)`: `x = ((1 - a)/a)^{1/p}` at `a = 1/(1 + xᵖ)`. -/
private lemma rk_aK_inv {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 < y) :
    0 < 1 / (1 + y ^ pK k) ∧ 1 / (1 + y ^ pK k) < 1 ∧
      ((1 - 1 / (1 + y ^ pK k)) / (1 / (1 + y ^ pK k))) ^ (1 / pK k) = y := by
  have hq := rk_one_lt_pK hk
  have hyq : 0 < y ^ pK k := rpow_pos_of_pos hy _
  refine ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith, ?_⟩
  have : (1 - 1 / (1 + y ^ pK k)) / (1 / (1 + y ^ pK k)) = y ^ pK k := by field_simp; ring
  rw [this, ← rpow_mul hy.le, mul_one_div_cancel (by linarith), rpow_one]

/-- `x = ((1 - a)/a)^{1/p}` decreases in `a`: the image of `[ε, 1 - ε]` is in the box of `x(1 - ε/2)`
and `x(ε/2)`, as `xOf_mem` for `k = 3`. -/
private lemma rk_xK_anti {k : ℕ} (hk : 2 ≤ k) {b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc1 : c ≤ 1) :
    ((1 - c) / c) ^ (1 / pK k) ≤ ((1 - b) / b) ^ (1 / pK k) := by
  have hq := rk_one_lt_pK hk
  apply rpow_le_rpow (div_nonneg (by linarith) (by linarith)) _ (by positivity)
  rw [div_le_div_iff₀ (by linarith) hb]
  nlinarith

/-! ### The inequality -/

/-- **The one-dimensional inequality for `k` functions** (`rem:k:onedim`): for `k ≥ 2` and
`a ∈ [0, 1]ᵏ`, `∑ⱼ ((1 - aⱼ) ∏_{i ≠ j} aᵢ)^{1/p_k} ≤ 1`. By the sketch of Remark 6: induction on `k`
from `k = 2` (the Cauchy-Schwarz inequality of (5)) for the faces, the corner and continuity, the
compact box in the coordinates `xⱼ`, and `F ≥ 0` at a minimum inside it. Departure from the paper: at
that minimum the second-order condition (`critK_one_large`) leaves only the splits with one
coordinate apart, since the sketch's convexity of `v(u)` fails for the splits with `a, b ≥ 2`. -/
theorem inequalityK {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) :
    lhsK k a ≤ 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    -- `k = 2`, `p₂ = 2`: the Cauchy-Schwarz inequality
    unfold lhsK
    rw [pK_two, Fin.sum_univ_two]
    have e0 : ∏ i ∈ (univ : Finset (Fin 2)).erase 0, a i = a 1 := by
      rw [show (univ : Finset (Fin 2)).erase 0 = {1} by decide, prod_singleton]
    have e1 : ∏ i ∈ (univ : Finset (Fin 2)).erase 1, a i = a 0 := by
      rw [show (univ : Finset (Fin 2)).erase 1 = {0} by decide, prod_singleton]
    rw [e0, e1, mul_comm (1 - a 0), mul_comm (1 - a 1)]
    exact face_one_sqrt (ha 1).1 (ha 1).2 (ha 0).1 (ha 0).2
  | succ n hn ih =>
    have hk : 3 ≤ n + 1 := by omega
    have hk2 : 2 ≤ n + 1 := by omega
    have ih' : ∀ a : Fin (n + 1 - 1) → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) →
        lhsK (n + 1 - 1) a ≤ 1 := ih
    -- the boundary, by induction on `k`
    by_cases hbd : ∃ j, a j = 0 ∨ a j = 1
    · exact lhsK_boundary hk ih' a ha hbd
    push Not at hbd
    have ha' : ∀ j, 0 < a j ∧ a j < 1 := fun j =>
      ⟨lt_of_le_of_ne (ha j).1 (Ne.symm (hbd j).1), lt_of_le_of_ne (ha j).2 (hbd j).2⟩
    -- outside `[ε, 1 - ε]ᵏ`
    obtain ⟨ε, hε, hε2, hout⟩ := rk_outside hk ih'
    by_cases hin : ∃ j, a j < ε ∨ 1 - ε < a j
    · exact hout a ha hin
    push Not at hin
    -- inside: `F ≥ 0` on the box `[x(1 - ε/2), x(ε/2)]ᵏ`
    rw [lhsK_le_one_iff hk2 a ha']
    have hlo : 0 < ((1 - (1 - ε / 2)) / (1 - ε / 2)) ^ (1 / pK (n + 1)) := by
      have := rk_one_lt_pK hk2
      exact rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _
    refine rk_nonneg_box hk (hi := ((1 - ε / 2) / (ε / 2)) ^ (1 / pK (n + 1))) hlo
      (fun y hy hyb => ?_) _ fun j =>
      ⟨rk_xK_anti hk2 (b := a j) (c := 1 - ε / 2) (ha' j).1 (by linarith [(hin j).2])
        (by linarith),
        rk_xK_anti hk2 (b := ε / 2) (c := a j) (by linarith) (by linarith [(hin j).1])
          (ha' j).2.le⟩
    -- the boundary of the box is outside `[ε, 1 - ε]ᵏ`
    have hy0 : ∀ j, 0 < y j := fun j => hlo.trans_le (hy j).1
    set b : Fin (n + 1) → ℝ := fun j => 1 / (1 + y j ^ pK (n + 1)) with hbdef
    have hb := fun j => rk_aK_inv hk2 (hy0 j)
    have hxb : (fun j => ((1 - b j) / b j) ^ (1 / pK (n + 1))) = y := funext fun j => (hb j).2.2
    rw [← hxb, ← lhsK_le_one_iff hk2 b fun j => ⟨(hb j).1, (hb j).2.1⟩]
    refine hout b (fun j => ⟨(hb j).1.le, (hb j).2.1.le⟩) ?_
    obtain ⟨j, hj⟩ := hyb
    refine ⟨j, ?_⟩
    rcases hj with hj | hj
    · right
      have : b j = 1 - ε / 2 := by
        simp only [hbdef]; rw [hj]; exact rk_xK_inv hk2 (by linarith) (by linarith)
      rw [this]; linarith
    · left
      have : b j = ε / 2 := by
        simp only [hbdef]; rw [hj]; exact rk_xK_inv hk2 (by linarith) (by linarith)
      rw [this]; linarith

end Kane2017
