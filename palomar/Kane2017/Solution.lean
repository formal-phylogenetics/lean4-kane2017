module

public import Kane2017.Section1.Stirling
public import Kane2017.Section1.Numerics
public import Kane2017.Section1.Remark3
public import Kane2017.Section1.RemarkK.Conv
public import Kane2017.Section1.OneDimEntropy
public import Kane2017.Section1.Sharpness
public import Kane2017.Section2.Remark9

/-! # Kane, Tao 2017: the proofs of the statements of record

Restates each theorem of `Kane2017.Challenge` word for word, in the namespace `Kane2017Challenge`,
and proves it from the library. It is the entry point of the library. The definitions are those of
`Kane2017.Defs`, which the Challenge copies; `Kane2017.p` and `Kane2017.pE` unfold to the Challenge's
`p` and `pE`. -/

@[expose] public noncomputable section


namespace Kane2017Challenge

open Finset

/-- `p = log₃(27/4) = 1.73814…` and `3/p = 1.72598…` (Theorem 1 and the sentence after it). -/
theorem p_value : 1.73814 ≤ p ∧ p < 1.73815 ∧ 1.72598 ≤ 3 / p ∧ 3 / p < 1.72599 :=
  Kane2017.p_value

/-- **Theorem 1.** For a finite collection `X` of sets,
`|{(A₁, A₂, A) ∈ X × X × X : A = A₁ ⊎ A₂}| ≤ |X|^{3/p}`. -/
theorem theorem1 {α : Type*} (X : Finset (Set α)) :
    (#(partitionTriples X X X) : ℝ) ≤ (#X : ℝ) ^ (3 / p) :=
  Kane2017.theorem1 X

/-- **Theorem 1**, its second part: the exponent `p` cannot be replaced by any larger quantity. -/
theorem theorem1_sharp {q : ℝ} (hq : p < q) :
    ∃ (n : ℕ) (X : Finset (Set (Fin n))), (#X : ℝ) ^ (3 / q) < #(partitionTriples X X X) :=
  Kane2017.theorem1_sharp hq

/-- **Equation (2)**, the trivial bound. -/
theorem trivial_bound {α : Type*} (X : Finset (Set α)) : #(partitionTriples X X X) ≤ #X ^ 2 :=
  Kane2017.trivial_bound_sets X

/-- **Remark 4.** For finite collections `X`, `X₁`, `X₂` of sets,
`|{(A₁, A₂, A) ∈ X × X₁ × X₂ : A = A₁ ⊎ A₂}| ≤ |X|^{1/p} |X₁|^{1/p} |X₂|^{1/p}`. -/
theorem remark4 {α : Type*} (X X₁ X₂ : Finset (Set α)) :
    (#(partitionTriples X X₁ X₂) : ℝ) ≤
      (#X : ℝ) ^ (1 / p) * (#X₁ : ℝ) ^ (1 / p) * (#X₂ : ℝ) ^ (1 / p) :=
  Kane2017.remark4 X X₁ X₂

/-- **Theorem 2** (Convolution). For `n ≥ 1` and `f, g, h : {0,1}ⁿ → ℝ`,
`f * g * h (1ⁿ) ≤ ‖f‖_{ℓᵖ} ‖g‖_{ℓᵖ} ‖h‖_{ℓᵖ}`. -/
theorem theorem2 {n : ℕ} (_hn : 1 ≤ n) (f g h : Cube n → ℝ) :
    conv f g h (ones n) ≤ lpNorm p f * lpNorm p g * lpNorm p h :=
  Kane2017.theorem2_cube _hn f g h

/-- **Inequality (4).** For `0 ≤ a, b, c ≤ 1`,
`(ab(1-c))^{1/p} + (bc(1-a))^{1/p} + (ca(1-b))^{1/p} ≤ 1`. -/
theorem inequality4 {a b c : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hc : 0 ≤ c)
    (hc1 : c ≤ 1) :
    (a * b * (1 - c)) ^ (1 / p) + (b * c * (1 - a)) ^ (1 / p) + (c * a * (1 - b)) ^ (1 / p) ≤ 1 :=
  Kane2017.inequality4 ha ha1 hb hb1 hc hc1

/-- Equality in (4) at `(0,1,1)`, `(1,0,1)`, `(1,1,0)` and `(2/3,2/3,2/3)`. -/
theorem inequality4_eq :
    ∀ t ∈ ({(0, 1, 1), (1, 0, 1), (1, 1, 0), (2 / 3, 2 / 3, 2 / 3)} : Set (ℝ × ℝ × ℝ)),
      (t.1 * t.2.1 * (1 - t.2.2)) ^ (1 / p) + (t.2.1 * t.2.2 * (1 - t.1)) ^ (1 / p) +
        (t.2.2 * t.1 * (1 - t.2.1)) ^ (1 / p) = 1 := by
  have h := Kane2017.inequality4_eq
  intro t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

/-- (4) fails at `(2/3, 2/3, 2/3)` when `p` is replaced by any larger quantity. -/
theorem inequality4_sharp {q : ℝ} (hq : p < q) :
    1 < 3 * ((2 / 3 : ℝ) * (2 / 3) * (1 - 2 / 3)) ^ (1 / q) :=
  Kane2017.inequality4_sharp hq

/-- **Remark 6**, the convolution bound: for `k ≥ 3`, `n ≥ 1` and `f₁, …, f_k : {0,1}ⁿ → ℝ`,
`f₁ * ⋯ * f_k (1ⁿ) ≤ ‖f₁‖_{ℓ^{p_k}} ⋯ ‖f_k‖_{ℓ^{p_k}}`. -/
theorem remark6_conv {k n : ℕ} (_hk : 3 ≤ k) (_hn : 1 ≤ n) (f : Fin k → Cube n → ℝ) :
    convK f (ones n) ≤ ∏ j, lpNorm (pK k) (f j) :=
  Kane2017.remark6_conv _hk f

/-- **Remark 6**, the bound on partitions into `k - 1` parts: for `k ≥ 3` and a finite collection `X`
of sets, `|{(A₁, …, A_{k-1}, A) ∈ Xᵏ : A = A₁ ⊎ ⋯ ⊎ A_{k-1}}| ≤ |X|^{k/p_k}`. -/
theorem remark6_sets {α : Type*} {k : ℕ} (_hk : 3 ≤ k) (X : Finset (Set α)) :
    (#(partitionTuples k X) : ℝ) ≤ (#X : ℝ) ^ ((k : ℝ) / pK k) :=
  Kane2017.remark6_sets _hk X

/-- `log₂ 6 = 2.58496…` (Theorem 7). -/
theorem pE_value : 2.58496 ≤ pE ∧ pE < 2.58497 :=
  Kane2017.pE_value

/-- The trivial bound `E(A) ≤ |A|³` (Section 2). -/
theorem energy_trivial {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    energy A ≤ #A ^ 3 :=
  Kane2017.energy_le_cube A

/-- `E(A) = |A|³` when `A` is a finite group (Section 2). -/
theorem energy_group {G : Type*} [AddCommGroup G] [DecidableEq G] (H : AddSubgroup G)
    (A : Finset G) (hA : (A : Set G) = H) : energy A = #A ^ 3 :=
  Kane2017.energy_subgroup H A hA

/-- **Theorem 7.** For `n ≥ 0` and `A ⊆ {0,1}ⁿ`, `E(A) ≤ |A|^p`, `p = log₂ 6`. -/
theorem theorem7 {n : ℕ} (A : Finset (Fin n → ℤ)) (hA : InCube A) :
    (energy A : ℝ) ≤ (#A : ℝ) ^ pE :=
  Kane2017.theorem7 A hA

/-- **Theorem 7**, its second part: the exponent cannot be replaced by any smaller quantity. -/
theorem theorem7_sharp {q : ℝ} (hq : q < pE) :
    ∃ (n : ℕ) (A : Finset (Fin n → ℤ)), InCube A ∧ (#A : ℝ) ^ q < energy A :=
  Kane2017.theorem7_sharp hq

/-- **Lemma 8** (Elementary inequality). For `a₀, a₁ ≥ 0`,
`a₀ᵖ + 4 (a₀ a₁)^{p/2} + a₁ᵖ ≤ (a₀ + a₁)ᵖ`, `p = log₂ 6`. -/
theorem lemma8 {a₀ a₁ : ℝ} (h₀ : 0 ≤ a₀) (h₁ : 0 ≤ a₁) :
    a₀ ^ pE + 4 * (a₀ * a₁) ^ (pE / 2) + a₁ ^ pE ≤ (a₀ + a₁) ^ pE :=
  Kane2017.lemma8 h₀ h₁

/-- **Remark 9.** For `f : {0,1}ⁿ → ℂ`, `‖f * f‖_{ℓ²} ≤ ‖f‖²_{ℓ^{4/p}}`, `p = log₂ 6`. -/
theorem remark9_l2 {n : ℕ} (f : Cube n → ℂ) :
    l2Norm3 (selfConv f) ≤ lpNormC (4 / pE) f ^ 2 :=
  Kane2017.remark9_l2 f

/-- **Remark 9.** For `f₁, f₂, f₃, f₄ : {0,1}ⁿ → ℂ`,
`|∑_{a₁ + a₂ = a₃ + a₄} f₁(a₁) f₂(a₂) f₃(a₃) f₄(a₄)| ≤ ∏ ‖fᵢ‖_{ℓ^{4/p}}`. -/
theorem remark9_four {n : ℕ} (f₁ f₂ f₃ f₄ : Cube n → ℂ) :
    ‖quadSum f₁ f₂ f₃ f₄‖ ≤
      lpNormC (4 / pE) f₁ * lpNormC (4 / pE) f₂ * lpNormC (4 / pE) f₃ * lpNormC (4 / pE) f₄ :=
  Kane2017.remark9_four f₁ f₂ f₃ f₄

/-- **Remark 9.** For `A₁, A₂, A₃, A₄ ⊆ {0,1}ⁿ`, the number of solutions of `a₁ + a₂ = a₃ + a₄` with
`aᵢ ∈ Aᵢ` is at most `|A₁|^{p/4} |A₂|^{p/4} |A₃|^{p/4} |A₄|^{p/4}`. -/
theorem remark9_count {n : ℕ} (A₁ A₂ A₃ A₄ : Finset (Fin n → ℤ)) (h₁ : InCube A₁)
    (h₂ : InCube A₂) (h₃ : InCube A₃) (h₄ : InCube A₄) :
    (solutions4 A₁ A₂ A₃ A₄ : ℝ) ≤
      (#A₁ : ℝ) ^ (pE / 4) * (#A₂ : ℝ) ^ (pE / 4) * (#A₃ : ℝ) ^ (pE / 4) * (#A₄ : ℝ) ^ (pE / 4) :=
  Kane2017.remark9_count A₁ A₂ A₃ A₄ h₁ h₂ h₃ h₄

/-- Compared theorem: `p_3 = p`. -/
theorem pK_three : pK 3 = p :=
  Kane2017.pK_three

/-- Compared theorem: for `n = 1`, `f * g * h (1) = f(1)g(0)h(0) + f(0)g(1)h(0) + f(0)g(0)h(1)`. -/
theorem conv_one (f g h : Cube 1 → ℝ) :
    conv f g h (ones 1) =
      f (fun _ => 1) * g (fun _ => 0) * h (fun _ => 0) +
        f (fun _ => 0) * g (fun _ => 1) * h (fun _ => 0) +
        f (fun _ => 0) * g (fun _ => 0) * h (fun _ => 1) :=
  Kane2017.conv_one f g h

/-- Compared theorem: `E({0,1}) = 6` in `ℤ`. -/
theorem energy_cube_one : energy ({0, 1} : Finset ℤ) = 6 :=
  Kane2017.energy_cube_one

end Kane2017Challenge
