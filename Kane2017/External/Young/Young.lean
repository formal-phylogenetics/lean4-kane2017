module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.Group.Basic

/-!
# Young's convolution inequality, the trilinear form with exponents `3/2`

For an abelian group `G` with counting measure and `1/q + 1/r + 1/s = 2`, Young's convolution
inequality bounds the trilinear form `∑_{x + y + z = w} f(x) g(y) h(z)` by `‖f‖_q ‖g‖_r ‖h‖_s`
(W. H. Young, *On the multiplication of successions of Fourier constants*, Proc. R. Soc. Lond. A 87
(1912); see also G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, 1934, Theorem 383 for
sequences). Kane and Tao use it with `q = r = s = 3/2` (Remark 3). Here for functions supported on a
finite set, given as an injection `e : ι → G` of a finite type.

The proof is the standard one by Hölder's inequality: `|f(x)g(y)h(z)|` is the product of
`(|f(x)||g(y)|)^{1/2}`, `(|g(y)||h(z)|)^{1/2}` and `(|h(z)||f(x)|)^{1/2}`; Hölder's inequality with three
exponents `3` over the pairs `(x, y)`, and in each factor the sum over the pair of the variables it
involves, the third being determined by `w`.
-/

@[expose] public noncomputable section

namespace External.Young

open Finset

/-- **Young's convolution inequality** (`young`) with exponents `3/2, 3/2, 3/2`: for `f, g, h` supported on a
finite set of an abelian group,
`∑_{x + y + z = w} f(x) g(y) h(z) ≤ ‖f‖_{3/2} ‖g‖_{3/2} ‖h‖_{3/2}`. -/
theorem young_three_halves {ι G : Type*} [Fintype ι] [AddCommGroup G] [DecidableEq G] (e : ι → G)
    (he : Function.Injective e) (f g h : ι → ℝ) (w : G) :
    (∑ x, ∑ y, ∑ z, if e x + e y + e z = w then f x * g y * h z else 0) ≤
      (∑ x, |f x| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) * (∑ y, |g y| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
        (∑ z, |h z| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  classical
  -- the triples `(x, y, z)` with `e x + e y + e z = w`
  set S := (univ : Finset (ι × ι × ι)).filter fun t => e t.1 + e t.2.1 + e t.2.2 = w with hS
  have hL : (∑ x, ∑ y, ∑ z, if e x + e y + e z = w then f x * g y * h z else 0) =
      ∑ t ∈ S, f t.1 * g t.2.1 * h t.2.2 := by
    rw [hS, sum_filter]
    simp only [Fintype.sum_prod_type]
  have hmemS : ∀ t ∈ S, e t.1 + e t.2.1 + e t.2.2 = w := fun t ht => (mem_filter.1 ht).2
  -- on `S`, two of the coordinates determine the third
  have hsub : ∀ (π : ι × ι × ι → ι × ι) (φ : ι × ι → ℝ), Set.InjOn π S → (∀ q, 0 ≤ φ q) →
      ∑ t ∈ S, φ (π t) ≤ ∑ q, φ q := by
    intro π φ hπ hφ
    rw [← sum_image hπ]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ => hφ q
  have inj₁ : Set.InjOn (fun t : ι × ι × ι => (t.1, t.2.1)) S := by
    rintro ⟨x, y, z⟩ ht ⟨x', y', z'⟩ ht' he'
    simp only [Prod.mk.injEq] at he' ⊢
    obtain ⟨rfl, rfl⟩ := he'
    exact ⟨rfl, rfl, he (add_left_cancel ((hmemS _ ht).trans (hmemS _ ht').symm))⟩
  have inj₂ : Set.InjOn (fun t : ι × ι × ι => (t.2.1, t.2.2)) S := by
    rintro ⟨x, y, z⟩ ht ⟨x', y', z'⟩ ht' he'
    simp only [Prod.mk.injEq] at he' ⊢
    obtain ⟨rfl, rfl⟩ := he'
    exact ⟨he (add_right_cancel (add_right_cancel ((hmemS _ ht).trans (hmemS _ ht').symm))),
      rfl, rfl⟩
  have inj₃ : Set.InjOn (fun t : ι × ι × ι => (t.2.2, t.1)) S := by
    rintro ⟨x, y, z⟩ ht ⟨x', y', z'⟩ ht' he'
    simp only [Prod.mk.injEq] at he' ⊢
    obtain ⟨rfl, rfl⟩ := he'
    exact ⟨rfl, he (add_left_cancel (add_right_cancel ((hmemS _ ht).trans (hmemS _ ht').symm))),
      rfl⟩
  -- `|f(x) g(y) h(z)|` is the product of `(|f(x)||g(y)|)^{1/2}`, `(|g(y)||h(z)|)^{1/2}`,
  -- `(|h(z)||f(x)|)^{1/2}`
  set F := ∑ x, |f x| ^ (3 / 2 : ℝ) with hF
  set G := ∑ y, |g y| ^ (3 / 2 : ℝ) with hG
  set H := ∑ z, |h z| ^ (3 / 2 : ℝ) with hH
  have hF0 : 0 ≤ F := sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _
  have hG0 : 0 ≤ G := sum_nonneg fun y _ => Real.rpow_nonneg (abs_nonneg _) _
  have hH0 : 0 ≤ H := sum_nonneg fun z _ => Real.rpow_nonneg (abs_nonneg _) _
  let r : ℝ → ℝ := fun a => |a| ^ (1 / 2 : ℝ)
  have hr0 : ∀ a, 0 ≤ r a := fun a => by positivity
  have hsq : ∀ a, r a * r a = |a| := fun a => by
    simp only [r]
    rw [← Real.rpow_add' (abs_nonneg a) (by norm_num)]
    norm_num
  have hcube : ∀ a b, (r a * r b) ^ (3 : ℝ) = |a| ^ (3 / 2 : ℝ) * |b| ^ (3 / 2 : ℝ) := fun a b => by
    simp only [r]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (abs_nonneg a),
      ← Real.rpow_mul (abs_nonneg b)]
    norm_num
  have hprod : ∀ φ ψ : ι → ℝ, ∑ q : ι × ι, |φ q.1| ^ (3 / 2 : ℝ) * |ψ q.2| ^ (3 / 2 : ℝ) =
      (∑ x, |φ x| ^ (3 / 2 : ℝ)) * ∑ y, |ψ y| ^ (3 / 2 : ℝ) := fun φ ψ => by
    rw [Fintype.sum_prod_type, sum_mul_sum]
  -- each factor's cube sums over `S` to at most the product of two `‖·‖_{3/2}^{3/2}`
  have hA : ∑ t ∈ S, (r (f t.1) * r (g t.2.1)) ^ (3 : ℝ) ≤ F * G := by
    simp only [hcube]
    rw [hF, hG, ← hprod]
    exact hsub (fun t => (t.1, t.2.1)) (fun q => |f q.1| ^ (3 / 2 : ℝ) * |g q.2| ^ (3 / 2 : ℝ))
      inj₁ fun q => by positivity
  have hB : ∑ t ∈ S, (r (g t.2.1) * r (h t.2.2)) ^ (3 : ℝ) ≤ G * H := by
    simp only [hcube]
    rw [hG, hH, ← hprod]
    exact hsub (fun t => (t.2.1, t.2.2)) (fun q => |g q.1| ^ (3 / 2 : ℝ) * |h q.2| ^ (3 / 2 : ℝ))
      inj₂ fun q => by positivity
  have hC : ∑ t ∈ S, (r (h t.2.2) * r (f t.1)) ^ (3 : ℝ) ≤ H * F := by
    simp only [hcube]
    rw [hH, hF, ← hprod]
    exact hsub (fun t => (t.2.2, t.1)) (fun q => |h q.1| ^ (3 / 2 : ℝ) * |f q.2| ^ (3 / 2 : ℝ))
      inj₃ fun q => by positivity
  have hS0 : ∀ φ ψ : ι × ι × ι → ℝ, 0 ≤ ∑ t ∈ S, (r (φ t) * r (ψ t)) ^ (3 : ℝ) :=
    fun φ ψ => sum_nonneg fun t _ => Real.rpow_nonneg (mul_nonneg (hr0 _) (hr0 _)) _
  -- Hölder's inequality with three exponents `3`, as two applications of Hölder's inequality
  have hpq : Real.HolderConjugate (3 / 2) 3 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hpqr : Real.HolderTriple 3 3 (3 / 2) := ⟨by norm_num, by norm_num, by norm_num⟩
  have h3 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      ((a * b) ^ ((3 / 2 : ℝ) / 3) * (b * c) ^ ((3 / 2 : ℝ) / 3)) ^ (1 / (3 / 2 : ℝ)) *
        (c * a) ^ (1 / 3 : ℝ) = a ^ (2 / 3 : ℝ) * b ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ) := by
    intro a b c ha hb hc
    have h2 : ∀ x : ℝ, 0 ≤ x → x ^ (2 / 3 : ℝ) = x ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) :=
      fun x hx => by rw [← Real.rpow_add' hx (by norm_num)]; norm_num
    rw [h2 a ha, h2 b hb, h2 c hc, Real.mul_rpow ha hb, Real.mul_rpow hb hc, Real.mul_rpow hc ha,
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    simp only [← Real.rpow_mul ha, ← Real.rpow_mul hb, ← Real.rpow_mul hc]
    norm_num
    ring
  calc (∑ x, ∑ y, ∑ z, if e x + e y + e z = w then f x * g y * h z else 0)
      = ∑ t ∈ S, f t.1 * g t.2.1 * h t.2.2 := hL
    _ ≤ ∑ t ∈ S, (r (f t.1) * r (g t.2.1) * (r (g t.2.1) * r (h t.2.2))) *
          (r (h t.2.2) * r (f t.1)) := by
        refine sum_le_sum fun t _ => ?_
        have e : r (f t.1) * r (g t.2.1) * (r (g t.2.1) * r (h t.2.2)) * (r (h t.2.2) * r (f t.1)) =
            r (f t.1) * r (f t.1) * (r (g t.2.1) * r (g t.2.1)) * (r (h t.2.2) * r (h t.2.2)) := by
          ring
        rw [e, hsq, hsq, hsq, ← abs_mul, ← abs_mul]
        exact le_abs_self _
    _ ≤ (∑ t ∈ S, (r (f t.1) * r (g t.2.1) * (r (g t.2.1) * r (h t.2.2))) ^ (3 / 2 : ℝ)) ^
          (1 / (3 / 2 : ℝ)) * (∑ t ∈ S, (r (h t.2.2) * r (f t.1)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.inner_le_Lp_mul_Lq_of_nonneg S hpq
          (f := fun t => r (f t.1) * r (g t.2.1) * (r (g t.2.1) * r (h t.2.2)))
          (g := fun t => r (h t.2.2) * r (f t.1))
          (fun t _ => mul_nonneg (mul_nonneg (hr0 _) (hr0 _)) (mul_nonneg (hr0 _) (hr0 _)))
          (fun t _ => mul_nonneg (hr0 _) (hr0 _))
    _ ≤ ((∑ t ∈ S, (r (f t.1) * r (g t.2.1)) ^ (3 : ℝ)) ^ ((3 / 2 : ℝ) / 3) *
          (∑ t ∈ S, (r (g t.2.1) * r (h t.2.2)) ^ (3 : ℝ)) ^ ((3 / 2 : ℝ) / 3)) ^
          (1 / (3 / 2 : ℝ)) * (H * F) ^ (1 / 3 : ℝ) := by
        refine mul_le_mul (Real.rpow_le_rpow (sum_nonneg fun t _ => Real.rpow_nonneg
            (mul_nonneg (mul_nonneg (hr0 _) (hr0 _)) (mul_nonneg (hr0 _) (hr0 _))) _)
          (Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg S hpqr
            (f := fun t => r (f t.1) * r (g t.2.1)) (g := fun t => r (g t.2.1) * r (h t.2.2))
            (fun t _ => mul_nonneg (hr0 _) (hr0 _)) (fun t _ => mul_nonneg (hr0 _) (hr0 _)))
          (by norm_num)) (Real.rpow_le_rpow (hS0 _ _) hC (by norm_num))
          (Real.rpow_nonneg (hS0 _ _) _) (Real.rpow_nonneg (mul_nonneg
            (Real.rpow_nonneg (hS0 _ _) _) (Real.rpow_nonneg (hS0 _ _) _)) _)
    _ ≤ ((F * G) ^ ((3 / 2 : ℝ) / 3) * (G * H) ^ ((3 / 2 : ℝ) / 3)) ^ (1 / (3 / 2 : ℝ)) *
          (H * F) ^ (1 / 3 : ℝ) := by
        refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (mul_nonneg
            (Real.rpow_nonneg (hS0 _ _) _) (Real.rpow_nonneg (hS0 _ _) _))
          (mul_le_mul (Real.rpow_le_rpow (hS0 _ _) hA (by norm_num))
            (Real.rpow_le_rpow (hS0 _ _) hB (by norm_num)) (Real.rpow_nonneg (hS0 _ _) _)
            (Real.rpow_nonneg (mul_nonneg hF0 hG0) _)) (by norm_num))
          (Real.rpow_nonneg (mul_nonneg hH0 hF0) _)
    _ = F ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) * H ^ (2 / 3 : ℝ) := h3 F G H hF0 hG0 hH0

end External.Young
