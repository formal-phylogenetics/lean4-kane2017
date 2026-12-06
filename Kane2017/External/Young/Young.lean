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
  sorry

end External.Young
