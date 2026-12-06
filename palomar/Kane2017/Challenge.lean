module

public import Mathlib

/-! # Kane, Tao 2017: the statements of record

D. Kane, T. Tao, *A bound on partitioning clusters*, Electron. J. Combin. 24(2) (2017), #P2.31,
<https://doi.org/10.37236/6797> (arXiv:1702.00912v2).

The paper's main results, with `sorry` proofs, in Mathlib's vocabulary, in the namespace
`Kane2017Challenge`. This module imports only Lean and Mathlib; its definitions are copied from
`Kane2017/Defs.lean` by `scripts/sync_challenge_defs.py`, whose docstring gives the conventions.

* `p_value`: `p = log₃(27/4) = 1.73814…` and `3/p = 1.72598…`.
* `theorem1`: for a finite collection `X` of sets (which may themselves be infinite),
  `|{(A₁, A₂, A) ∈ X³ : A = A₁ ⊎ A₂}| ≤ |X|^{3/p}` (Theorem 1); `theorem1_sharp`: no exponent `q > p`
  works in its place; `trivial_bound`: the bound `|X|²` (equation (2)).
* `remark4`: the bound `|X|^{1/p} |X₁|^{1/p} |X₂|^{1/p}` for three collections (Remark 4).
* `theorem2`: `f * g * h (1ⁿ) ≤ ‖f‖_{ℓᵖ} ‖g‖_{ℓᵖ} ‖h‖_{ℓᵖ}` for `f, g, h : {0,1}ⁿ → ℝ`, `n ≥ 1`
  (Theorem 2).
* `inequality4`: `(ab(1-c))^{1/p} + (bc(1-a))^{1/p} + (ca(1-b))^{1/p} ≤ 1` on `[0,1]³` (inequality (4)),
  with equality at `(0,1,1)`, `(1,0,1)`, `(1,1,0)`, `(2/3,2/3,2/3)` (`inequality4_eq`; the paper prints
  `(0,1,1)` twice, and `(1,1,0)` is the point it means) and false for any larger exponent
  (`inequality4_sharp`).
* `remark6_conv`, `remark6_sets`: for `k ≥ 3` and `p_k = log_k(k^k/(k-1)^{k-1})`,
  `f₁ * ⋯ * f_k (1ⁿ) ≤ ∏ ‖fⱼ‖_{ℓ^{p_k}}`, and `|{(A₁, …, A_{k-1}, A) ∈ Xᵏ : A = A₁ ⊎ ⋯ ⊎ A_{k-1}}| ≤
  |X|^{k/p_k}` (Remark 6; the paper prints `X × X × X` for `Xᵏ`).
* `pE_value`: `log₂ 6 = 2.58496…`; `energy_trivial`, `energy_group`: `E(A) ≤ |A|³`, with equality for a
  finite subgroup; `theorem7`: `E(A) ≤ |A|^{log₂ 6}` for `A ⊆ {0,1}ⁿ ⊂ ℤⁿ`; `theorem7_sharp`: no
  smaller exponent works (Theorem 7).
* `lemma8`: `a₀ᵖ + 4(a₀a₁)^{p/2} + a₁ᵖ ≤ (a₀ + a₁)ᵖ` for `a₀, a₁ ≥ 0`, `p = log₂ 6` (Lemma 8).
* `remark9_l2`, `remark9_four`, `remark9_count`: `‖f * f‖_{ℓ²} ≤ ‖f‖²_{ℓ^{4/p}}` for
  `f : {0,1}ⁿ → ℂ`; `|∑_{a₁+a₂=a₃+a₄} f₁f₂f₃f₄| ≤ ∏‖fᵢ‖_{ℓ^{4/p}}`; the number of solutions of
  `a₁ + a₂ = a₃ + a₄` with `aᵢ ∈ Aᵢ ⊆ {0,1}ⁿ` is at most `∏|Aᵢ|^{p/4}` (Remark 9; the paper prints
  `Aᵢ ∈ {0,1}ⁿ` for `Aᵢ ⊆ {0,1}ⁿ`).
* Compared theorems: `pK_three` (`p_3 = p`), `conv_one` (for `n = 1`, `f * g * h (1)` is the sum of the
  three products with one coordinate `1`), `energy_cube_one` (`E({0,1}) = 6` in `ℤ`).
-/

@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Kane2017Challenge

open Finset

/-- `p = log₃(27/4) = 1.73814…`. -/
def p : ℝ := Real.logb 3 (27 / 4)

/-- `p_k = log_k(k^k/(k-1)^{k-1})`, the exponent of Remark 6; `pK 3 = p`. -/
def pK (k : ℕ) : ℝ := Real.logb k ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1))

/-- `p = log₂ 6 = 2.58496…`, the exponent of Section 2. -/
def pE : ℝ := Real.logb 2 6

open Classical in
/-- The triples `(A₁, A₂, A) ∈ X × X₁ × X₂` with `A = A₁ ⊎ A₂`: `A₁` and `A₂` are disjoint and their
union is `A`. -/
def partitionTriples {α : Type*} (X X₁ X₂ : Finset (Set α)) : Finset (Set α × Set α × Set α) :=
  (X ×ˢ X₁ ×ˢ X₂).filter fun t => Disjoint t.1 t.2.1 ∧ t.1 ∪ t.2.1 = t.2.2

open Classical in
/-- The tuples `(A₁, …, A_{k-1}, A) ∈ Xᵏ` with `A = A₁ ⊎ ⋯ ⊎ A_{k-1}`: the `Aⱼ` are pairwise
disjoint and their union is `A`. -/
def partitionTuples {α : Type*} (k : ℕ) (X : Finset (Set α)) :
    Finset ((Fin (k - 1) → Set α) × Set α) :=
  (Fintype.piFinset (fun _ => X) ×ˢ X).filter fun t =>
    Pairwise (Function.onFun Disjoint t.1) ∧ (⋃ j, t.1 j) = t.2

/-- The discrete cube `{0,1}ⁿ`. -/
abbrev Cube (n : ℕ) := Fin n → Fin 2

/-- A point of `{0,1}ⁿ` as a vector of `ℤⁿ`. -/
def toInt {n : ℕ} (x : Cube n) : Fin n → ℤ := fun i => ((x i : ℕ) : ℤ)

/-- `1ⁿ = (1, …, 1)`. -/
def ones (n : ℕ) : Fin n → ℤ := fun _ => 1

open Classical in
/-- The convolution `f * g * h (w) = ∑_{x, y, z ∈ {0,1}ⁿ : x + y + z = w} f(x) g(y) h(z)`, the sum in
`ℤⁿ`. -/
def conv {n : ℕ} (f g h : Cube n → ℝ) (w : Fin n → ℤ) : ℝ :=
  ∑ x : Cube n, ∑ y : Cube n, ∑ z : Cube n,
    if toInt x + toInt y + toInt z = w then f x * g y * h z else 0

open Classical in
/-- The convolution `f₁ * ⋯ * f_k (w) = ∑_{x₁ + ⋯ + x_k = w} f₁(x₁) ⋯ f_k(x_k)` over `{0,1}ⁿ`. -/
def convK {n k : ℕ} (f : Fin k → Cube n → ℝ) (w : Fin n → ℤ) : ℝ :=
  ∑ x : Fin k → Cube n, if ∑ j, toInt (x j) = w then ∏ j, f j (x j) else 0

/-- The `ℓ^q` norm `‖f‖_{ℓ^q({0,1}ⁿ)} = (∑ₓ |f x|^q)^{1/q}`. -/
def lpNorm {n : ℕ} (q : ℝ) (f : Cube n → ℝ) : ℝ :=
  (∑ x, |f x| ^ q) ^ (1 / q)

/-- The `ℓ^q` norm of a complex-valued function on `{0,1}ⁿ`. -/
def lpNormC {n : ℕ} (q : ℝ) (f : Cube n → ℂ) : ℝ :=
  (∑ x, ‖f x‖ ^ q) ^ (1 / q)

open Classical in
/-- `f * f`, a function on `{0,1,2}ⁿ`: `(f * f)(w) = ∑_{x + y = w} f(x) f(y)`. -/
def selfConv {n : ℕ} (f : Cube n → ℂ) (w : Fin n → Fin 3) : ℂ :=
  ∑ x : Cube n, ∑ y : Cube n,
    if toInt x + toInt y = fun i => ((w i : ℕ) : ℤ) then f x * f y else 0

/-- The `ℓ²` norm of a function on `{0,1,2}ⁿ`. -/
def l2Norm3 {n : ℕ} (F : (Fin n → Fin 3) → ℂ) : ℝ :=
  (∑ w, ‖F w‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))

open Classical in
/-- `∑_{a₁ + a₂ = a₃ + a₄} f₁(a₁) f₂(a₂) f₃(a₃) f₄(a₄)` over `{0,1}ⁿ`. -/
def quadSum {n : ℕ} (f₁ f₂ f₃ f₄ : Cube n → ℂ) : ℂ :=
  ∑ a₁ : Cube n, ∑ a₂ : Cube n, ∑ a₃ : Cube n, ∑ a₄ : Cube n,
    if toInt a₁ + toInt a₂ = toInt a₃ + toInt a₄ then f₁ a₁ * f₂ a₂ * f₃ a₃ * f₄ a₄ else 0

/-- The additive energy `E(A) = |{(a₁, a₂, a₃, a₄) ∈ A⁴ : a₁ + a₂ = a₃ + a₄}|`. -/
def energy {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : ℕ :=
  #((A ×ˢ A ×ˢ A ×ˢ A).filter fun t => t.1 + t.2.1 = t.2.2.1 + t.2.2.2)

/-- `|{(a₁, a₂, a₃, a₄) ∈ A₁ × A₂ × A₃ × A₄ : a₁ + a₂ = a₃ + a₄}|`. -/
def solutions4 {G : Type*} [AddCommGroup G] [DecidableEq G] (A₁ A₂ A₃ A₄ : Finset G) : ℕ :=
  #((A₁ ×ˢ A₂ ×ˢ A₃ ×ˢ A₄).filter fun t => t.1 + t.2.1 = t.2.2.1 + t.2.2.2)

/-- `A ⊆ {0,1}ⁿ`: every vector of `A` has entries `0` and `1`. -/
def InCube {n : ℕ} (A : Finset (Fin n → ℤ)) : Prop :=
  ∀ a ∈ A, ∀ i, a i = 0 ∨ a i = 1

end Kane2017Challenge
-- END SHARED DEFINITIONS

namespace Kane2017Challenge

open Finset

/-- `p = log₃(27/4) = 1.73814…` and `3/p = 1.72598…` (Theorem 1 and the sentence after it). -/
theorem p_value : 1.73814 ≤ p ∧ p < 1.73815 ∧ 1.72598 ≤ 3 / p ∧ 3 / p < 1.72599 := by
  sorry

/-- **Theorem 1.** For a finite collection `X` of sets,
`|{(A₁, A₂, A) ∈ X × X × X : A = A₁ ⊎ A₂}| ≤ |X|^{3/p}`. -/
theorem theorem1 {α : Type*} (X : Finset (Set α)) :
    (#(partitionTriples X X X) : ℝ) ≤ (#X : ℝ) ^ (3 / p) := by
  sorry

/-- **Theorem 1**, its second part: the exponent `p` cannot be replaced by any larger quantity. -/
theorem theorem1_sharp {q : ℝ} (hq : p < q) :
    ∃ (n : ℕ) (X : Finset (Set (Fin n))), (#X : ℝ) ^ (3 / q) < #(partitionTriples X X X) := by
  sorry

/-- **Equation (2)**, the trivial bound. -/
theorem trivial_bound {α : Type*} (X : Finset (Set α)) : #(partitionTriples X X X) ≤ #X ^ 2 := by
  sorry

/-- **Remark 4.** For finite collections `X`, `X₁`, `X₂` of sets,
`|{(A₁, A₂, A) ∈ X × X₁ × X₂ : A = A₁ ⊎ A₂}| ≤ |X|^{1/p} |X₁|^{1/p} |X₂|^{1/p}`. -/
theorem remark4 {α : Type*} (X X₁ X₂ : Finset (Set α)) :
    (#(partitionTriples X X₁ X₂) : ℝ) ≤
      (#X : ℝ) ^ (1 / p) * (#X₁ : ℝ) ^ (1 / p) * (#X₂ : ℝ) ^ (1 / p) := by
  sorry

/-- **Theorem 2** (Convolution). For `n ≥ 1` and `f, g, h : {0,1}ⁿ → ℝ`,
`f * g * h (1ⁿ) ≤ ‖f‖_{ℓᵖ} ‖g‖_{ℓᵖ} ‖h‖_{ℓᵖ}`. -/
theorem theorem2 {n : ℕ} (_hn : 1 ≤ n) (f g h : Cube n → ℝ) :
    conv f g h (ones n) ≤ lpNorm p f * lpNorm p g * lpNorm p h := by
  sorry

/-- **Inequality (4).** For `0 ≤ a, b, c ≤ 1`,
`(ab(1-c))^{1/p} + (bc(1-a))^{1/p} + (ca(1-b))^{1/p} ≤ 1`. -/
theorem inequality4 {a b c : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hc : 0 ≤ c)
    (hc1 : c ≤ 1) :
    (a * b * (1 - c)) ^ (1 / p) + (b * c * (1 - a)) ^ (1 / p) + (c * a * (1 - b)) ^ (1 / p) ≤ 1 := by
  sorry

/-- Equality in (4) at `(0,1,1)`, `(1,0,1)`, `(1,1,0)` and `(2/3,2/3,2/3)`. -/
theorem inequality4_eq :
    ∀ t ∈ ({(0, 1, 1), (1, 0, 1), (1, 1, 0), (2 / 3, 2 / 3, 2 / 3)} : Set (ℝ × ℝ × ℝ)),
      (t.1 * t.2.1 * (1 - t.2.2)) ^ (1 / p) + (t.2.1 * t.2.2 * (1 - t.1)) ^ (1 / p) +
        (t.2.2 * t.1 * (1 - t.2.1)) ^ (1 / p) = 1 := by
  sorry

/-- (4) fails at `(2/3, 2/3, 2/3)` when `p` is replaced by any larger quantity. -/
theorem inequality4_sharp {q : ℝ} (hq : p < q) :
    1 < 3 * ((2 / 3 : ℝ) * (2 / 3) * (1 - 2 / 3)) ^ (1 / q) := by
  sorry

/-- **Remark 6**, the convolution bound: for `k ≥ 3`, `n ≥ 1` and `f₁, …, f_k : {0,1}ⁿ → ℝ`,
`f₁ * ⋯ * f_k (1ⁿ) ≤ ‖f₁‖_{ℓ^{p_k}} ⋯ ‖f_k‖_{ℓ^{p_k}}`. -/
theorem remark6_conv {k n : ℕ} (_hk : 3 ≤ k) (_hn : 1 ≤ n) (f : Fin k → Cube n → ℝ) :
    convK f (ones n) ≤ ∏ j, lpNorm (pK k) (f j) := by
  sorry

/-- **Remark 6**, the bound on partitions into `k - 1` parts: for `k ≥ 3` and a finite collection `X`
of sets, `|{(A₁, …, A_{k-1}, A) ∈ Xᵏ : A = A₁ ⊎ ⋯ ⊎ A_{k-1}}| ≤ |X|^{k/p_k}`. -/
theorem remark6_sets {α : Type*} {k : ℕ} (_hk : 3 ≤ k) (X : Finset (Set α)) :
    (#(partitionTuples k X) : ℝ) ≤ (#X : ℝ) ^ ((k : ℝ) / pK k) := by
  sorry

/-- `log₂ 6 = 2.58496…` (Theorem 7). -/
theorem pE_value : 2.58496 ≤ pE ∧ pE < 2.58497 := by
  sorry

/-- The trivial bound `E(A) ≤ |A|³` (Section 2). -/
theorem energy_trivial {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    energy A ≤ #A ^ 3 := by
  sorry

/-- `E(A) = |A|³` when `A` is a finite group (Section 2). -/
theorem energy_group {G : Type*} [AddCommGroup G] [DecidableEq G] (H : AddSubgroup G)
    (A : Finset G) (hA : (A : Set G) = H) : energy A = #A ^ 3 := by
  sorry

/-- **Theorem 7.** For `n ≥ 0` and `A ⊆ {0,1}ⁿ`, `E(A) ≤ |A|^p`, `p = log₂ 6`. -/
theorem theorem7 {n : ℕ} (A : Finset (Fin n → ℤ)) (hA : InCube A) :
    (energy A : ℝ) ≤ (#A : ℝ) ^ pE := by
  sorry

/-- **Theorem 7**, its second part: the exponent cannot be replaced by any smaller quantity. -/
theorem theorem7_sharp {q : ℝ} (hq : q < pE) :
    ∃ (n : ℕ) (A : Finset (Fin n → ℤ)), InCube A ∧ (#A : ℝ) ^ q < energy A := by
  sorry

/-- **Lemma 8** (Elementary inequality). For `a₀, a₁ ≥ 0`,
`a₀ᵖ + 4 (a₀ a₁)^{p/2} + a₁ᵖ ≤ (a₀ + a₁)ᵖ`, `p = log₂ 6`. -/
theorem lemma8 {a₀ a₁ : ℝ} (h₀ : 0 ≤ a₀) (h₁ : 0 ≤ a₁) :
    a₀ ^ pE + 4 * (a₀ * a₁) ^ (pE / 2) + a₁ ^ pE ≤ (a₀ + a₁) ^ pE := by
  sorry

/-- **Remark 9.** For `f : {0,1}ⁿ → ℂ`, `‖f * f‖_{ℓ²} ≤ ‖f‖²_{ℓ^{4/p}}`, `p = log₂ 6`. -/
theorem remark9_l2 {n : ℕ} (f : Cube n → ℂ) :
    l2Norm3 (selfConv f) ≤ lpNormC (4 / pE) f ^ 2 := by
  sorry

/-- **Remark 9.** For `f₁, f₂, f₃, f₄ : {0,1}ⁿ → ℂ`,
`|∑_{a₁ + a₂ = a₃ + a₄} f₁(a₁) f₂(a₂) f₃(a₃) f₄(a₄)| ≤ ∏ ‖fᵢ‖_{ℓ^{4/p}}`. -/
theorem remark9_four {n : ℕ} (f₁ f₂ f₃ f₄ : Cube n → ℂ) :
    ‖quadSum f₁ f₂ f₃ f₄‖ ≤
      lpNormC (4 / pE) f₁ * lpNormC (4 / pE) f₂ * lpNormC (4 / pE) f₃ * lpNormC (4 / pE) f₄ := by
  sorry

/-- **Remark 9.** For `A₁, A₂, A₃, A₄ ⊆ {0,1}ⁿ`, the number of solutions of `a₁ + a₂ = a₃ + a₄` with
`aᵢ ∈ Aᵢ` is at most `|A₁|^{p/4} |A₂|^{p/4} |A₃|^{p/4} |A₄|^{p/4}`. -/
theorem remark9_count {n : ℕ} (A₁ A₂ A₃ A₄ : Finset (Fin n → ℤ)) (h₁ : InCube A₁)
    (h₂ : InCube A₂) (h₃ : InCube A₃) (h₄ : InCube A₄) :
    (solutions4 A₁ A₂ A₃ A₄ : ℝ) ≤
      (#A₁ : ℝ) ^ (pE / 4) * (#A₂ : ℝ) ^ (pE / 4) * (#A₃ : ℝ) ^ (pE / 4) * (#A₄ : ℝ) ^ (pE / 4) := by
  sorry

/-- Compared theorem: `p_3 = p`. -/
theorem pK_three : pK 3 = p := by
  sorry

/-- Compared theorem: for `n = 1`, `f * g * h (1) = f(1)g(0)h(0) + f(0)g(1)h(0) + f(0)g(0)h(1)`. -/
theorem conv_one (f g h : Cube 1 → ℝ) :
    conv f g h (ones 1) =
      f (fun _ => 1) * g (fun _ => 0) * h (fun _ => 0) +
        f (fun _ => 0) * g (fun _ => 1) * h (fun _ => 0) +
        f (fun _ => 0) * g (fun _ => 0) * h (fun _ => 1) := by
  sorry

/-- Compared theorem: `E({0,1}) = 6` in `ℤ`. -/
theorem energy_cube_one : energy ({0, 1} : Finset ℤ) = 6 := by
  sorry

end Kane2017Challenge
