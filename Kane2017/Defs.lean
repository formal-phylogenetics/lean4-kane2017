module

public import Mathlib

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Kane2017/Challenge.lean` (formalize-math-paper, `references/palomar.md`, Section 2). They
are in the namespace `Kane2017Challenge`, with the Challenge's theorems.

This module imports exactly what the Challenge imports: Lean and Mathlib. The library states the
paper's results with its own objects (`Kane2017.Section1.Defs`: the discrete cube as the subsets of a
finite set of coordinates) and proves that they agree with these (`Kane2017.Section1.Cube`).

## Conventions

* The discrete cube `{0,1}ⁿ` is `Cube n = Fin n → Fin 2`; for sums it is read inside `ℤⁿ` by
  `toInt`, as in the paper ("which we view as a subset of `ℤⁿ` for the purposes of defining
  convolution"). `ones n` is `1ⁿ = (1, …, 1)`.
* `conv f g h w = ∑_{x + y + z = w} f(x) g(y) h(z)` over `x, y, z ∈ {0,1}ⁿ`, and `convK f w` the same
  for `k` functions; the paper evaluates them at `1ⁿ`.
* `lpNorm q f = (∑ₓ |f x|^q)^{1/q}`, and `lpNormC` the same for complex-valued functions.
* `p = log₃(27/4)` (Section 1), `pK k = log_k(k^k/(k-1)^{k-1})` (Remark 6, `pK 3 = p`) and
  `pE = log₂ 6` (Section 2); `Real.logb b x = log x / log b`.
* A finite collection of sets is a `Finset (Set α)`; the sets themselves may be infinite.
  `partitionTriples X X₁ X₂` is `{(A₁, A₂, A) ∈ X × X₁ × X₂ : A = A₁ ⊎ A₂}`, `A₁` and `A₂` disjoint
  with union `A`; `partitionTuples k X` is `{(A₁, …, A_{k-1}, A) ∈ Xᵏ : A = A₁ ⊎ ⋯ ⊎ A_{k-1}}`.
* `energy A` is the additive energy `|{(a₁, a₂, a₃, a₄) ∈ A⁴ : a₁ + a₂ = a₃ + a₄}|` of a finite subset of
  an additive group (Tao, Vu); a subset of `{0,1}ⁿ` is a finite set of vectors of `ℤⁿ` with entries
  `0` and `1`.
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
