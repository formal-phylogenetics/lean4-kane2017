module

public import Kane2017.Section1.RemarkK.OneDim

/-!
# Kane, Tao 2017: Remark 6, the convolution bound and the partitions into `k - 1` parts

Tensorization for `k` functions, the case `n = 1` from the one-dimensional inequality, and the
bound on the tuples `(A₁, …, A_{k-1}, A)` with `A = A₁ ⊎ ⋯ ⊎ A_{k-1}`.
-/

@[expose] public noncomputable section

namespace Kane2017

open Finset Real

/-- (`rem:k:tensor`) Proposition 5 for `k` functions: the estimate for `ι` and for `κ` gives it for
`ι ⊕ κ`. -/
theorem convKEstimate_sum {k : ℕ} {q : ℝ} (hq : 0 < q) {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hι : ConvKEstimate k q ι) (hκ : ConvKEstimate k q κ) :
    ConvKEstimate k q (ι ⊕ κ) := by
  sorry

/-- (`rem:k:n1`) The case `n = 1`: normalizing the norms, the estimate for one coordinate is the
one-dimensional inequality. -/
theorem convKEstimate_unit_of {k : ℕ} (hk : 2 ≤ k)
    (h : ∀ a : Fin k → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) → lhsK k a ≤ 1) : ConvKEstimate k (pK k) Unit := by
  sorry

/-- **Remark 6**, the convolution bound (`rem:k`), in the paper's terms. -/
theorem remark6_conv {k n : ℕ} (hk : 3 ≤ k) (f : Fin k → Kane2017Challenge.Cube n → ℝ) :
    Kane2017Challenge.convK f (Kane2017Challenge.ones n) ≤
      ∏ j, Kane2017Challenge.lpNorm (pK k) (f j) := by
  sorry

/-- **Remark 6**, the partitions into `k - 1` parts (`rem:k:sets`): for `k ≥ 3` and a finite
collection `X` of sets, `|{(A₁, …, A_{k-1}, A) ∈ Xᵏ : A = A₁ ⊎ ⋯ ⊎ A_{k-1}}| ≤ |X|^{k/p_k}`. -/
theorem remark6_sets {α : Type*} {k : ℕ} (hk : 3 ≤ k) (X : Finset (Set α)) :
    (#(Kane2017Challenge.partitionTuples k X) : ℝ) ≤ (#X : ℝ) ^ ((k : ℝ) / pK k) := by
  sorry

end Kane2017
