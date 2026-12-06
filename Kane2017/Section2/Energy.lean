module

public import Kane2017.Section2.Lemma8

/-!
# Kane, Tao 2017: Theorem 7, the additive energy of a subset of the cube

The additive energy `E(A) = |{(a₁, a₂, a₃, a₄) ∈ A⁴ : a₁ + a₂ = a₃ + a₄}|` of a finite subset of an
additive group (Tao, Vu, *Additive combinatorics*) satisfies `E(A) ≤ |A|³`, with equality when `A` is a
finite group. Theorem 7: in `{0,1}ⁿ ⊂ ℤⁿ`, `E(A) ≤ |A|^p`, `p = log₂ 6`, and no smaller exponent works
(`E({0,1}ⁿ) = 6ⁿ`, `|{0,1}ⁿ| = 2ⁿ`). The paper's proof: by induction on `n`, splitting `A` by its last
coordinate, `A = (A₀ × {0}) ⊎ (A₁ × {1})` (the paper writes `A₀, A₁ ⊂ {0,1}ⁿ` for `{0,1}^{n-1}`),
`E(A) = E(A₀) + 4|{(a₀, a₁, a₀', a₁') ∈ A₀ × A₁ × A₀ × A₁ : a₀ + a₁ = a₀' + a₁'}| + E(A₁)`, the middle
count at most `E(A₀)^{1/2} E(A₁)^{1/2}` by the Cauchy-Schwarz inequality, and Lemma 8.
-/

@[expose] public noncomputable section

namespace Kane2017

open Finset Kane2017Challenge

/-- (`energy:triv`) `E(A) ≤ |A|³`: `a₁, a₂, a₃` determine `a₄`. -/
theorem energy_le_cube {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    energy A ≤ #A ^ 3 := by
  sorry

/-- (`energy:group`) `E(A) = |A|³` when `A` is a finite group. -/
theorem energy_subgroup {G : Type*} [AddCommGroup G] [DecidableEq G] (H : AddSubgroup G)
    (A : Finset G) (hA : (A : Set G) = H) : energy A = #A ^ 3 := by
  sorry

/-- The slice of `A ⊆ ℤ^{n+1}` at last coordinate `e`, as a subset of `ℤⁿ`. -/
def lastSlice {n : ℕ} (A : Finset (Fin (n + 1) → ℤ)) (e : ℤ) : Finset (Fin n → ℤ) :=
  (A.filter fun a => a (Fin.last n) = e).image Fin.init

/-- The slices of a subset of `{0,1}^{n+1}` lie in `{0,1}ⁿ`, and `|A| = |A₀| + |A₁|`. -/
theorem slice_inCube {n : ℕ} {A : Finset (Fin (n + 1) → ℤ)} (hA : InCube A) :
    InCube (lastSlice A 0) ∧ InCube (lastSlice A 1) ∧ #A = #(lastSlice A 0) + #(lastSlice A 1) := by
  sorry

/-- **The splitting** (`energy:split`):
`E(A) = E(A₀) + 4|{(a₀, a₁, a₀', a₁') ∈ A₀ × A₁ × A₀ × A₁ : a₀ + a₁ = a₀' + a₁'}| + E(A₁)`. -/
theorem energy_split {n : ℕ} {A : Finset (Fin (n + 1) → ℤ)} (hA : InCube A) :
    energy A = energy (lastSlice A 0) + 4 * solutions4 (lastSlice A 0) (lastSlice A 1) (lastSlice A 0) (lastSlice A 1) +
      energy (lastSlice A 1) := by
  sorry

/-- **Cauchy-Schwarz** (`energy:cs`), writing `a₀ + a₁ = a₀' + a₁'` as `a₀ - a₀' = a₁' - a₁`:
`|{(a₀, a₁, a₀', a₁') ∈ A₀ × A₁ × A₀ × A₁ : a₀ + a₁ = a₀' + a₁'}| ≤ E(A₀)^{1/2} E(A₁)^{1/2}`. -/
theorem solutions4_le_sqrt {G : Type*} [AddCommGroup G] [DecidableEq G] (A₀ A₁ : Finset G) :
    (solutions4 A₀ A₁ A₀ A₁ : ℝ) ≤ Real.sqrt (energy A₀) * Real.sqrt (energy A₁) := by
  sorry

/-- **Theorem 7** (`energy`). For `n ≥ 0` and `A ⊆ {0,1}ⁿ`, `E(A) ≤ |A|^p`, `p = log₂ 6`. -/
theorem theorem7 {n : ℕ} (A : Finset (Fin n → ℤ)) (hA : InCube A) :
    (energy A : ℝ) ≤ (#A : ℝ) ^ pE := by
  sorry

/-- The cube `{0,1}ⁿ` as a subset of `ℤⁿ`. -/
def cubeSet (n : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => {0, 1}

/-- (`energy:cube`) `|{0,1}ⁿ| = 2ⁿ` and `E({0,1}ⁿ) = E({0,1})ⁿ = 6ⁿ`. -/
theorem energy_cubeSet (n : ℕ) : InCube (cubeSet n) ∧ #(cubeSet n) = 2 ^ n ∧
    energy (cubeSet n) = energy ({0, 1} : Finset ℤ) ^ n ∧ energy (cubeSet n) = 6 ^ n := by
  sorry

/-- `E({0,1}) = 6` in `ℤ`. -/
theorem energy_cube_one : energy ({0, 1} : Finset ℤ) = 6 := by
  sorry

/-- **Theorem 7**, its second part (`energy:sharp`): the exponent cannot be replaced by any smaller
quantity. -/
theorem theorem7_sharp {q : ℝ} (hq : q < pE) :
    ∃ (n : ℕ) (A : Finset (Fin n → ℤ)), InCube A ∧ (#A : ℝ) ^ q < energy A := by
  sorry

end Kane2017
