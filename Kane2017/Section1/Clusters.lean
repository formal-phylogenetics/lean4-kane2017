module

public import Kane2017.Section1.Cube

/-!
# Kane, Tao 2017: Theorem 1 for any finite collection of sets

Theorem 1 is stated for a finite collection `X` of sets, which may themselves be infinite. The paper
first reduces it to finite sets (Section 1, after Theorem 2): `X` partitions
`Ω = ⋃_{A ∈ X} A` into at most `2^{|X|}` cells, the sets of points that lie in the same members of `X`;
replacing each infinite cell by a single point changes neither side of (1), and afterwards every set
of `X` is finite. Then the sets are subsets of a finite set, and Theorem 1 for finite sets applies
(`Kane2017.theorem1_finset`). The same reduction gives Remark 4, the trivial bound (2), and the count
of the pairs of disjoint clusters whose union is a cluster, which bounds the running time of ASTRAL's
dynamic program in the paper's introduction.
-/

@[expose] public noncomputable section

namespace Kane2017

open Finset

variable {α : Type*}

open Classical in
/-- The cell of `ω`: the members of `Y` that contain it. Two points are in the same cell when they lie
in the same members of `Y`. -/
def cellOf (Y : Finset (Set α)) (ω : α) : Finset (Set α) := Y.filter (ω ∈ ·)

/-- **The cells** (`main:cells`): the points of `Ω = ⋃ Y` fall into at most `2^{|Y|}` cells. -/
theorem card_cells_le (Y : Finset (Set α)) :
    (cellOf Y '' {ω | ∃ A ∈ Y, ω ∈ A}).ncard ≤ 2 ^ #Y := by
  sorry

open Classical in
/-- The replacement of each infinite cell by a single point (part of main:finite): a point whose cell is
finite stays, and the points of an infinite cell all go to the point named by the cell. -/
def collapse (Y : Finset (Set α)) (ω : α) : α ⊕ Finset (Set α) :=
  if {ω' | cellOf Y ω' = cellOf Y ω}.Finite then Sum.inl ω else Sum.inr (cellOf Y ω)

/-- (part of main:finite) The replacement keeps the membership in the members of `Y`. -/
theorem mem_image_collapse_iff {Y : Finset (Set α)} {A : Set α} (hA : A ∈ Y) (ω : α) :
    collapse Y ω ∈ collapse Y '' A ↔ ω ∈ A := by
  sorry

/-- (part of main:finite) After the replacement, every member of `Y` is finite. -/
theorem finite_image_collapse {Y : Finset (Set α)} {A : Set α} (hA : A ∈ Y) :
    (collapse Y '' A).Finite := by
  sorry

/-- (part of main:finite) The replacement is one-to-one on `Y`: it does not change `|Y|`. -/
theorem injOn_image_collapse (Y : Finset (Set α)) : Set.InjOn (fun A => collapse Y '' A) Y := by
  sorry

/-- (`main:finite`) The replacement keeps the relation `A = A₁ ⊎ A₂` among members of `Y`: it does not
change the left-hand side of (1). -/
theorem partition_collapse_iff {Y : Finset (Set α)} {A₁ A₂ A : Set α} (h₁ : A₁ ∈ Y) (h₂ : A₂ ∈ Y)
    (h : A ∈ Y) :
    (Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = A) ↔
      (Disjoint (collapse Y '' A₁) (collapse Y '' A₂) ∧
        collapse Y '' A₁ ∪ collapse Y '' A₂ = collapse Y '' A) := by
  sorry

/-- **Theorem 1** (`main`). For a finite collection `X` of sets,
`|{(A₁, A₂, A) ∈ X × X × X : A = A₁ ⊎ A₂}| ≤ |X|^{3/p}`. -/
theorem theorem1 (X : Finset (Set α)) :
    (#(Kane2017Challenge.partitionTriples X X X) : ℝ) ≤ (#X : ℝ) ^ (3 / p) := by
  sorry

/-- **The trivial bound (2)** (`aaa-triv`): there are `|X|²` pairs `(A₁, A₂)`, and the pair determines
`A`. -/
theorem trivial_bound_sets (X : Finset (Set α)) :
    #(Kane2017Challenge.partitionTriples X X X) ≤ #X ^ 2 := by
  sorry

/-- **Remark 4** (`rem:three`). For finite collections `X`, `X₁`, `X₂` of sets,
`|{(A₁, A₂, A) ∈ X × X₁ × X₂ : A = A₁ ⊎ A₂}| ≤ |X|^{1/p} |X₁|^{1/p} |X₂|^{1/p}`. -/
theorem remark4 (X X₁ X₂ : Finset (Set α)) :
    (#(Kane2017Challenge.partitionTriples X X₁ X₂) : ℝ) ≤
      (#X : ℝ) ^ (1 / p) * (#X₁ : ℝ) ^ (1 / p) * (#X₂ : ℝ) ^ (1 / p) := by
  sorry

open Classical in
/-- **ASTRAL's dynamic program** (`astral:pairs`): the pairs of clusters `x, y ∈ X` with `x ∩ y = ∅`
and `x ∪ y ∈ X`, which the paper's introduction says ASTRAL considers once each, number at most
`|X|^{3/p}`, with `3/p < 1.72599`: "we can now improve that analysis to `O(|X|^{1.72598…})`". -/
theorem astral_pairs (X : Finset (Set α)) :
    (#((X ×ˢ X).filter fun q => Disjoint q.1 q.2 ∧ q.1 ∪ q.2 ∈ X) : ℝ) ≤ (#X : ℝ) ^ (3 / p) ∧
      3 / p < 1.72599 := by
  sorry

end Kane2017
