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

section Conv

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The convolution `F * G (w) = ∑_{x + y = w} F(x) G(y)` of `F, G : {0,1}ⁿ → R`, a function on
`{0,1,2}ⁿ`; `f * f` is `selfConv f`. -/
private def en_cv (F G : Cube n → R) (w : Fin n → Fin 3) : R :=
  ∑ x : Cube n, ∑ y : Cube n, if toInt x + toInt y = (fun i => ((w i : ℕ) : ℤ)) then F x * G y else 0

/-- `∑_{a₁ + a₂ = a₃ + a₄} f₁(a₁) f₂(a₂) f₃(a₃) f₄(a₄)` over `{0,1}ⁿ`, with values in `R`; for `R = ℂ` it is
`quadSum`. -/
private def en_Q (f₁ f₂ f₃ f₄ : Cube n → R) : R :=
  ∑ a₁ : Cube n, ∑ a₂ : Cube n, ∑ a₃ : Cube n, ∑ a₄ : Cube n,
    if toInt a₁ + toInt a₂ = toInt a₃ + toInt a₄ then f₁ a₁ * f₂ a₂ * f₃ a₃ * f₄ a₄ else 0

/-- The sum `x + y ∈ {0,1,2}ⁿ` of `x, y ∈ {0,1}ⁿ`. -/
private def en_add3 (x y : Cube n) : Fin n → Fin 3 :=
  fun i => ⟨(x i : ℕ) + (y i : ℕ), by have := (x i).isLt; have := (y i).isLt; omega⟩

private theorem en_add3_iff (x y : Cube n) (w : Fin n → Fin 3) :
    toInt x + toInt y = (fun i => ((w i : ℕ) : ℤ)) ↔ en_add3 x y = w := by
  simp only [funext_iff, Pi.add_apply, toInt, en_add3, Fin.ext_iff]
  exact forall_congr' fun i => by omega

private theorem en_add3_eq_iff (a₁ a₂ a₃ a₄ : Cube n) :
    toInt a₁ + toInt a₂ = toInt a₃ + toInt a₄ ↔ en_add3 a₁ a₂ = en_add3 a₃ a₄ := by
  simp only [funext_iff, Pi.add_apply, toInt, en_add3, Fin.ext_iff]
  exact forall_congr' fun i => by omega

private theorem en_cv_eq (F G : Cube n → R) (w : Fin n → Fin 3) :
    en_cv F G w = ∑ x, ∑ y, if en_add3 x y = w then F x * G y else 0 := by
  simp only [en_cv, en_add3_iff]

/-- The sum over `a₁ + a₂ = a₃ + a₄` is the inner product of the convolutions:
`∑_{a₁ + a₂ = a₃ + a₄} f₁(a₁) f₂(a₂) f₃(a₃) f₄(a₄) = ∑_w (f₁ * f₂)(w) (f₃ * f₄)(w)`. -/
private theorem en_Q_eq_sum_cv (f₁ f₂ f₃ f₄ : Cube n → R) :
    en_Q f₁ f₂ f₃ f₄ = ∑ w, en_cv f₁ f₂ w * en_cv f₃ f₄ w := by
  have hL : en_Q f₁ f₂ f₃ f₄ = ∑ a₁, ∑ a₂, f₁ a₁ * f₂ a₂ * en_cv f₃ f₄ (en_add3 a₁ a₂) := by
    simp only [en_Q, en_cv_eq, en_add3_eq_iff, mul_sum]
    refine sum_congr rfl fun a₁ _ => sum_congr rfl fun a₂ _ => sum_congr rfl fun a₃ _ =>
      sum_congr rfl fun a₄ _ => ?_
    by_cases h : en_add3 a₁ a₂ = en_add3 a₃ a₄
    · simp [h, mul_assoc]
    · simp [h, Ne.symm h]
  rw [hL, eq_comm]
  simp only [en_cv_eq f₁ f₂, sum_mul]
  rw [sum_comm]; refine sum_congr rfl fun a₁ _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun a₂ _ => ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq]
  simp

/-- `F * G = G * F`. -/
private theorem en_cv_comm (F G : Cube n → R) (w : Fin n → Fin 3) : en_cv F G w = en_cv G F w := by
  rw [en_cv, en_cv, sum_comm]
  simp only [add_comm, mul_comm]

/-- A sum over `α^{n+1}` as a sum over the last coordinate and `αⁿ`. -/
private theorem en_sum_snoc {α M : Type*} [Fintype α] [AddCommMonoid M]
    (h : (Fin (n + 1) → α) → M) :
    ∑ x, h x = ∑ e : α, ∑ x : Fin n → α, h (Fin.snoc (α := fun _ => α) x e) := by
  rw [← (Fin.snocEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

private theorem en_add3_snoc (x y : Cube n) (e₁ e₂ : Fin 2) :
    en_add3 (Fin.snoc (α := fun _ => Fin 2) x e₁) (Fin.snoc (α := fun _ => Fin 2) y e₂) =
      Fin.snoc (α := fun _ => Fin 3) (en_add3 x y)
        ⟨(e₁ : ℕ) + e₂, by have := e₁.isLt; have := e₂.isLt; omega⟩ := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [en_add3]

/-- Splitting `{0,1}^{n+1}` by the last coordinate: `(F * G)(w, e) = ∑_{e₁ + e₂ = e} (F_{e₁} * G_{e₂})(w)`,
`F_e(x) = F(x, e)`. -/
private theorem en_cv_snoc (F G : Cube (n + 1) → R) (w : Fin n → Fin 3) (e : Fin 3) :
    en_cv F G (Fin.snoc (α := fun _ => Fin 3) w e) = ∑ e₁ : Fin 2, ∑ e₂ : Fin 2,
      if (e₁ : ℕ) + e₂ = e then
        en_cv (fun x => F (Fin.snoc (α := fun _ => Fin 2) x e₁))
          (fun y => G (Fin.snoc (α := fun _ => Fin 2) y e₂)) w else 0 := by
  simp only [en_cv_eq, en_sum_snoc (n := n) (α := Fin 2), en_add3_snoc, Fin.snoc_inj, Fin.ext_iff]
  refine sum_congr rfl fun e₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e₂ _ => ?_
  by_cases h : (e₁ : ℕ) + e₂ = e
  · simp [h]
  · simp [h]

end Conv

section Real

variable {n : ℕ}

/-- `‖F * G‖²_{ℓ²} = ∑_w (F * G)(w)²` for real-valued `F, G`. -/
private def en_L (F G : Cube n → ℝ) : ℝ := ∑ w, en_cv F G w ^ 2

private theorem en_L_nonneg (F G : Cube n → ℝ) : 0 ≤ en_L F G :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- `‖F * G‖² = ∑_{a₁ + a₂ = a₃ + a₄} F(a₁) G(a₂) F(a₃) G(a₄)`, the weighted count of Theorem 7. -/
private theorem en_L_eq_qs (F G : Cube n → ℝ) : en_L F G = en_qs univ univ toInt toInt F G := by
  change _ = en_Q F G F G
  rw [en_Q_eq_sum_cv, en_L]
  simp only [sq]

/-- **Cauchy-Schwarz**, as in `solutions4_le_sqrt`: `‖F * G‖² ≤ ‖F * F‖ ‖G * G‖`. -/
private theorem en_L_mixed_le (F G : Cube n → ℝ) :
    en_L F G ≤ Real.sqrt (en_L F F) * Real.sqrt (en_L G G) := by
  have h := en_cs univ univ toInt toInt F G
  rw [← en_L_eq_qs, ← en_L_eq_qs, ← en_L_eq_qs] at h
  rw [← Real.sqrt_mul (en_L_nonneg F F)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

/-- The splitting of `{0,1,2}^{n+1}` by the last coordinate of `w` (`0`, `1` in two ways, `2`):
`‖g * g‖² = ‖g₀ * g₀‖² + 4‖g₀ * g₁‖² + ‖g₁ * g₁‖²`. -/
private theorem en_L_split (g : Cube (n + 1) → ℝ) (g₀ g₁ : Cube n → ℝ)
    (h₀ : ∀ x, g (Fin.snoc (α := fun _ => Fin 2) x 0) = g₀ x)
    (h₁ : ∀ x, g (Fin.snoc (α := fun _ => Fin 2) x 1) = g₁ x) :
    en_L g g = en_L g₀ g₀ + 4 * en_L g₀ g₁ + en_L g₁ g₁ := by
  rw [en_L, en_sum_snoc, Fin.sum_univ_three]
  simp only [en_cv_snoc, Fin.sum_univ_two, h₀, h₁]
  norm_num
  simp only [en_cv_comm g₁ g₀, en_L, mul_sum]
  congr 2
  refine sum_congr rfl fun w _ => ?_
  ring

/-- Remark 9 for nonnegative functions, squared: `‖g * g‖² ≤ (∑ g^{4/p})^p = ‖g‖⁴_{ℓ^{4/p}}`. -/
private def en_P (n : ℕ) : Prop :=
  ∀ g : Cube n → ℝ, (∀ x, 0 ≤ g x) → en_L g g ≤ (∑ x, g x ^ (4 / pE)) ^ pE

private theorem en_sqrt_le {L a : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (h : L ≤ a ^ pE) :
    Real.sqrt L ≤ a ^ (pE / 2) := by
  rw [Real.sqrt_eq_rpow, div_eq_mul_one_div pE 2, Real.rpow_mul ha]
  exact Real.rpow_le_rpow hL h (by norm_num)

private theorem en_le_of_sqrt_le {L a : ℝ} (ha : 0 ≤ a) (h : Real.sqrt L ≤ a ^ (pE / 2)) :
    L ≤ a ^ pE := by
  refine (Real.sqrt_le_iff.1 h).2.trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

/-- The induction step for nonnegative `g`: with `aᵢ = ∑ gᵢ^{4/p}`, `‖gᵢ * gᵢ‖² ≤ aᵢ^p` by the induction
hypothesis, `‖g₀ * g₁‖² ≤ ‖g₀ * g₀‖ ‖g₁ * g₁‖ ≤ (a₀a₁)^{p/2}`, and Lemma 8. -/
private theorem en_P_succ (ih : en_P n) : en_P (n + 1) := by
  intro g hg
  set g₀ : Cube n → ℝ := fun x => g (Fin.snoc (α := fun _ => Fin 2) x 0)
  set g₁ : Cube n → ℝ := fun x => g (Fin.snoc (α := fun _ => Fin 2) x 1)
  have hs : ∑ x, g x ^ (4 / pE) = ∑ x, g₀ x ^ (4 / pE) + ∑ x, g₁ x ^ (4 / pE) := by
    rw [en_sum_snoc, Fin.sum_univ_two]
  rw [en_L_split g g₀ g₁ (fun _ => rfl) (fun _ => rfl), hs]
  have ha₀ : 0 ≤ ∑ x, g₀ x ^ (4 / pE) := sum_nonneg fun x _ => Real.rpow_nonneg (hg _) _
  have ha₁ : 0 ≤ ∑ x, g₁ x ^ (4 / pE) := sum_nonneg fun x _ => Real.rpow_nonneg (hg _) _
  have e₀ := ih g₀ fun x => hg _
  have e₁ := ih g₁ fun x => hg _
  have hm : en_L g₀ g₁ ≤ ((∑ x, g₀ x ^ (4 / pE)) * ∑ x, g₁ x ^ (4 / pE)) ^ (pE / 2) := by
    rw [Real.mul_rpow ha₀ ha₁]
    exact (en_L_mixed_le g₀ g₁).trans (mul_le_mul (en_sqrt_le (en_L_nonneg _ _) ha₀ e₀)
      (en_sqrt_le (en_L_nonneg _ _) ha₁ e₁) (Real.sqrt_nonneg _) (Real.rpow_nonneg ha₀ _))
  calc _ ≤ (∑ x, g₀ x ^ (4 / pE)) ^ pE +
        4 * ((∑ x, g₀ x ^ (4 / pE)) * ∑ x, g₁ x ^ (4 / pE)) ^ (pE / 2) +
        (∑ x, g₁ x ^ (4 / pE)) ^ pE := by gcongr
    _ ≤ _ := lemma8 ha₀ ha₁

end Real

section Complex

variable {n : ℕ}

/-- The triangle inequality: `|(F * G)(w)| ≤ (|F| * |G|)(w)`. -/
private theorem en_norm_cv_le (F G : Cube n → ℂ) (w : Fin n → Fin 3) :
    ‖en_cv F G w‖ ≤ en_cv (fun x => ‖F x‖) (fun x => ‖G x‖) w := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => (norm_sum_le _ _).trans
    (sum_le_sum fun y _ => ?_))
  split_ifs <;> simp

private theorem en_cv_nonneg {F G : Cube n → ℝ} (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x)
    (w : Fin n → Fin 3) : 0 ≤ en_cv F G w :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => by
    split_ifs
    · exact mul_nonneg (hF x) (hG y)
    · exact le_rfl

private theorem en_l2Norm3_eq (F : (Fin n → Fin 3) → ℂ) :
    l2Norm3 F = Real.sqrt (∑ w, ‖F w‖ ^ 2) := by
  rw [l2Norm3, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

private theorem en_lpNormC_eq (f : Cube n → ℂ) :
    lpNormC (4 / pE) f = (∑ x, ‖f x‖ ^ (4 / pE)) ^ (pE / 4) := by
  rw [lpNormC, one_div_div]

private theorem en_lpNormC_sq (f : Cube n → ℂ) :
    lpNormC (4 / pE) f ^ 2 = (∑ x, ‖f x‖ ^ (4 / pE)) ^ (pE / 2) := by
  rw [en_lpNormC_eq, ← Real.rpow_natCast,
    ← Real.rpow_mul (sum_nonneg fun x _ => Real.rpow_nonneg (norm_nonneg _) _)]
  congr 1
  push_cast
  ring

/-- From nonnegative to complex functions: `‖f * f‖ ≤ ‖|f| * |f|‖ ≤ ‖|f|‖²_{ℓ^{4/p}} = ‖f‖²_{ℓ^{4/p}}`. -/
private theorem en_complex_of_P (hP : en_P n) (f : Cube n → ℂ) :
    l2Norm3 (selfConv f) ≤ lpNormC (4 / pE) f ^ 2 := by
  rw [en_l2Norm3_eq, en_lpNormC_sq]
  have hP' := hP (fun x => ‖f x‖) fun x => norm_nonneg _
  refine (Real.sqrt_le_sqrt (sum_le_sum fun w _ => ?_)).trans
    (en_sqrt_le (en_L_nonneg _ _) (sum_nonneg fun x _ => Real.rpow_nonneg (norm_nonneg _) _) hP')
  exact pow_le_pow_left₀ (norm_nonneg _) (en_norm_cv_le f f w) 2

/-- The complex statement for `n` gives the one for nonnegative functions on `{0,1}ⁿ`. -/
private theorem en_P_of_complex
    (h : ∀ f : Cube n → ℂ, l2Norm3 (selfConv f) ≤ lpNormC (4 / pE) f ^ 2) : en_P n := by
  intro g hg
  have h1 := h fun x => (g x : ℂ)
  have hcv : ∀ w, selfConv (fun x => (g x : ℂ)) w = ((en_cv g g w : ℝ) : ℂ) := fun w => by
    simp only [selfConv, en_cv, Complex.ofReal_sum, apply_ite (fun r : ℝ => (r : ℂ)),
      Complex.ofReal_mul, Complex.ofReal_zero]
  rw [en_l2Norm3_eq, en_lpNormC_sq] at h1
  simp only [hcv, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_of_nonneg (hg _)] at h1
  exact en_le_of_sqrt_le (sum_nonneg fun x _ => Real.rpow_nonneg (hg _) _) h1

end Complex

/-- (`rem:l2:split`) The induction step of "the same argument": splitting `{0,1}^{n+1}` by the last
coordinate, `‖f * f‖² = ‖f₀ * f₀‖² + 4‖f₀ * f₁‖² + ‖f₁ * f₁‖²` for nonnegative `f`, with
`‖f₀ * f₁‖² ≤ ‖f₀ * f₀‖ ‖f₁ * f₁‖` (Cauchy-Schwarz); with Lemma 8, the bound for `n` gives it for
`n + 1`. -/
theorem remark9_step {n : ℕ}
    (ih : ∀ f : Cube n → ℂ, l2Norm3 (selfConv f) ≤ lpNormC (4 / pE) f ^ 2) (f : Cube (n + 1) → ℂ) :
    l2Norm3 (selfConv f) ≤ lpNormC (4 / pE) f ^ 2 :=
  en_complex_of_P (en_P_succ (en_P_of_complex ih)) f

/-- **Remark 9** (`rem:l2`): `‖f * f‖_{ℓ²} ≤ ‖f‖²_{ℓ^{4/p}}` for `f : {0,1}ⁿ → ℂ`. -/
theorem remark9_l2 {n : ℕ} (f : Cube n → ℂ) : l2Norm3 (selfConv f) ≤ lpNormC (4 / pE) f ^ 2 := by
  induction n with
  | zero =>
    -- `{0,1}⁰` is a point `x₀` and `{0,1,2}⁰` a point `w₀`: `‖f * f‖ = |f(x₀)|² = ‖f‖²_{ℓ^{4/p}}`
    refine le_of_eq ?_
    let x₀ : Cube 0 := Fin.elim0
    let w₀ : Fin 0 → Fin 3 := Fin.elim0
    rw [en_l2Norm3_eq, en_lpNormC_sq, Fintype.sum_subsingleton _ w₀, Fintype.sum_subsingleton _ x₀]
    have hsc : selfConv f w₀ = f x₀ * f x₀ := by
      rw [selfConv, Fintype.sum_subsingleton _ x₀, Fintype.sum_subsingleton _ x₀]
      split_ifs with h
      · rfl
      · exact absurd (Subsingleton.elim _ _) h
    rw [hsc, norm_mul, ← Real.rpow_mul (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [show 4 / pE * (pE / 2) = 2 by field_simp [en_pE_pos.ne']; ring]
    norm_num
    ring
  | succ n ih => exact remark9_step ih f

/-- `‖|F| * |G|‖ ≤ ‖F‖_{ℓ^{4/p}} ‖G‖_{ℓ^{4/p}}`: by Cauchy-Schwarz,
`‖|F| * |G|‖² ≤ ‖|F| * |F|‖ ‖|G| * |G|‖`, and Remark 9 for `|F|` and `|G|`. -/
private theorem en_sqrt_L_le {n : ℕ} (F G : Cube n → ℂ) :
    Real.sqrt (en_L (fun x => ‖F x‖) (fun x => ‖G x‖)) ≤
      lpNormC (4 / pE) F * lpNormC (4 / pE) G := by
  have hP : en_P n := en_P_of_complex remark9_l2
  have ha : ∀ H : Cube n → ℂ, 0 ≤ ∑ x, ‖H x‖ ^ (4 / pE) := fun H =>
    sum_nonneg fun x _ => Real.rpow_nonneg (norm_nonneg _) _
  have hb : ∀ H : Cube n → ℂ, Real.sqrt (en_L (fun x => ‖H x‖) (fun x => ‖H x‖)) ≤
      (∑ x, ‖H x‖ ^ (4 / pE)) ^ (pE / 2) := fun H =>
    en_sqrt_le (en_L_nonneg _ _) (ha H) (hP _ fun x => norm_nonneg _)
  have h := (en_L_mixed_le (fun x => ‖F x‖) (fun x => ‖G x‖)).trans
    (mul_le_mul (hb F) (hb G) (Real.sqrt_nonneg _) (Real.rpow_nonneg (ha F) _))
  rw [← Real.mul_rpow (ha F) (ha G)] at h
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [en_lpNormC_eq, en_lpNormC_eq, ← Real.mul_rpow (ha F) (ha G), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (mul_nonneg (ha F) (ha G))]
  congr 1
  ring

/-- **Remark 9** (`rem:l2:four`): `|∑_{a₁ + a₂ = a₃ + a₄} f₁(a₁)f₂(a₂)f₃(a₃)f₄(a₄)| ≤ ∏ ‖fᵢ‖_{ℓ^{4/p}}`. -/
theorem remark9_four {n : ℕ} (f₁ f₂ f₃ f₄ : Cube n → ℂ) :
    ‖quadSum f₁ f₂ f₃ f₄‖ ≤
      lpNormC (4 / pE) f₁ * lpNormC (4 / pE) f₂ * lpNormC (4 / pE) f₃ * lpNormC (4 / pE) f₄ := by
  -- the sum is `∑_w (f₁ * f₂)(w) (f₃ * f₄)(w)`, at most `‖|f₁| * |f₂|‖ ‖|f₃| * |f₄|‖` by Cauchy-Schwarz
  change ‖en_Q f₁ f₂ f₃ f₄‖ ≤ _
  rw [en_Q_eq_sum_cv]
  have hn : ∀ (F : Cube n → ℂ) x, 0 ≤ ‖F x‖ := fun F x => norm_nonneg _
  calc ‖∑ w, en_cv f₁ f₂ w * en_cv f₃ f₄ w‖
      ≤ ∑ w, en_cv (fun x => ‖f₁ x‖) (fun x => ‖f₂ x‖) w *
          en_cv (fun x => ‖f₃ x‖) (fun x => ‖f₄ x‖) w := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
        rw [norm_mul]
        exact mul_le_mul (en_norm_cv_le _ _ w) (en_norm_cv_le _ _ w) (norm_nonneg _)
          (en_cv_nonneg (hn f₁) (hn f₂) w)
    _ ≤ Real.sqrt (en_L (fun x => ‖f₁ x‖) (fun x => ‖f₂ x‖)) *
          Real.sqrt (en_L (fun x => ‖f₃ x‖) (fun x => ‖f₄ x‖)) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ (lpNormC (4 / pE) f₁ * lpNormC (4 / pE) f₂) *
          (lpNormC (4 / pE) f₃ * lpNormC (4 / pE) f₄) :=
        mul_le_mul (en_sqrt_L_le f₁ f₂) (en_sqrt_L_le f₃ f₄) (Real.sqrt_nonneg _)
          ((Real.sqrt_nonneg _).trans (en_sqrt_L_le f₁ f₂))
    _ = _ := by ring

section Count

variable {n : ℕ}

/-- The point of `{0,1}ⁿ` with the entries of a vector of `ℤⁿ` with entries `0` and `1`. -/
private def en_ofInt (a : Fin n → ℤ) : Cube n := fun i => if a i = 0 then 0 else 1

private theorem en_toInt_ofInt {a : Fin n → ℤ} (ha : ∀ i, a i = 0 ∨ a i = 1) :
    toInt (en_ofInt a) = a := by
  funext i
  rcases ha i with h | h <;> simp [toInt, en_ofInt, h]

private theorem en_ofInt_toInt (x : Cube n) : en_ofInt (toInt x) = x := by
  funext i
  rcases (by decide : ∀ y : Fin 2, y = 0 ∨ y = 1) (x i) with h | h <;> simp [en_ofInt, toInt, h]

/-- A sum over `A ⊆ {0,1}ⁿ ⊂ ℤⁿ` as a sum over `Cube n` against the indicator function of `A`. -/
private theorem en_sum_inCube {M : Type*} [Semiring M] {A : Finset (Fin n → ℤ)} (hA : InCube A)
    (h : (Fin n → ℤ) → M) :
    ∑ a ∈ A, h a = ∑ x : Cube n, (if toInt x ∈ A then 1 else 0) * h (toInt x) := by
  simp only [boole_mul]
  rw [← sum_filter]
  refine sum_nbij' en_ofInt toInt (fun a ha => ?_) (fun x hx => ?_) (fun a ha => ?_)
    (fun x _ => en_ofInt_toInt x) (fun a ha => ?_)
  · simp [en_toInt_ofInt (hA a ha), ha]
  · simpa using hx
  · exact en_toInt_ofInt (hA a ha)
  · rw [en_toInt_ofInt (hA a ha)]

end Count

/-- **Remark 9** (`rem:l2:count`): for `A₁, A₂, A₃, A₄ ⊆ {0,1}ⁿ`, the number of solutions of
`a₁ + a₂ = a₃ + a₄` with `aᵢ ∈ Aᵢ` is at most `|A₁|^{p/4} |A₂|^{p/4} |A₃|^{p/4} |A₄|^{p/4}`. -/
theorem remark9_count {n : ℕ} (A₁ A₂ A₃ A₄ : Finset (Fin n → ℤ)) (h₁ : InCube A₁)
    (h₂ : InCube A₂) (h₃ : InCube A₃) (h₄ : InCube A₄) :
    (solutions4 A₁ A₂ A₃ A₄ : ℝ) ≤
      (#A₁ : ℝ) ^ (pE / 4) * (#A₂ : ℝ) ^ (pE / 4) * (#A₃ : ℝ) ^ (pE / 4) * (#A₄ : ℝ) ^ (pE / 4) := by
  -- `remark9_four` for the indicator functions `1_{Aᵢ}` on `{0,1}ⁿ`
  let ind : Finset (Fin n → ℤ) → Cube n → ℂ := fun A x => if toInt x ∈ A then 1 else 0
  have hQ : quadSum (ind A₁) (ind A₂) (ind A₃) (ind A₄) = (solutions4 A₁ A₂ A₃ A₄ : ℂ) := by
    rw [en_solutions4_eq_sum]
    push_cast
    simp only [en_sum_inCube h₁, en_sum_inCube h₂, en_sum_inCube h₃, en_sum_inCube h₄, mul_sum]
    refine sum_congr rfl fun x₁ _ => sum_congr rfl fun x₂ _ => sum_congr rfl fun x₃ _ =>
      sum_congr rfl fun x₄ _ => ?_
    simp only [ind]
    split_ifs <;> simp
  have hL : ∀ A, InCube A → lpNormC (4 / pE) (ind A) = (#A : ℝ) ^ (pE / 4) := fun A hA => by
    have hq : (4 / pE) ≠ 0 := div_ne_zero four_ne_zero en_pE_pos.ne'
    rw [en_lpNormC_eq]
    congr 1
    have : ∀ x, ‖ind A x‖ ^ (4 / pE) = (if toInt x ∈ A then 1 else 0) * (1 : ℝ) := fun x => by
      simp only [ind]
      split_ifs <;> simp [Real.zero_rpow hq]
    calc ∑ x, ‖ind A x‖ ^ (4 / pE) = ∑ x : Cube n, (if toInt x ∈ A then 1 else 0) * (1 : ℝ) :=
          sum_congr rfl fun x _ => this x
      _ = ∑ _a ∈ A, (1 : ℝ) := (en_sum_inCube hA fun _ => 1).symm
      _ = #A := by simp
  have h := remark9_four (ind A₁) (ind A₂) (ind A₃) (ind A₄)
  rwa [hQ, Complex.norm_natCast, hL A₁ h₁, hL A₂ h₂, hL A₃ h₃, hL A₄ h₄] at h

end Kane2017
