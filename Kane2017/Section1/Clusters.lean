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

open Classical in
/-- Membership in a cell. -/
theorem sets_mem_cellOf {Y : Finset (Set α)} {ω : α} {A : Set α} :
    A ∈ cellOf Y ω ↔ A ∈ Y ∧ ω ∈ A := by
  unfold cellOf
  exact mem_filter

/-- A cell is a subcollection of `Y`. -/
theorem sets_cellOf_subset (Y : Finset (Set α)) (ω : α) : cellOf Y ω ⊆ Y :=
  fun _ hA => (sets_mem_cellOf.1 hA).1

/-- **The cells** (`main:cells`): the points of `Ω = ⋃ Y` fall into at most `2^{|Y|}` cells. -/
theorem card_cells_le (Y : Finset (Set α)) :
    (cellOf Y '' {ω | ∃ A ∈ Y, ω ∈ A}).ncard ≤ 2 ^ #Y := by
  calc (cellOf Y '' {ω | ∃ A ∈ Y, ω ∈ A}).ncard
      ≤ (↑Y.powerset : Set (Finset (Set α))).ncard := by
        refine Set.ncard_le_ncard ?_ Y.powerset.finite_toSet
        rintro _ ⟨ω, -, rfl⟩
        exact mem_coe.2 (mem_powerset.2 (sets_cellOf_subset Y ω))
    _ = 2 ^ #Y := by rw [Set.ncard_coe_finset, card_powerset]

open Classical in
/-- The replacement of each infinite cell by a single point (part of main:finite): a point whose cell is
finite stays, and the points of an infinite cell all go to the point named by the cell. -/
def collapse (Y : Finset (Set α)) (ω : α) : α ⊕ Finset (Set α) :=
  if {ω' | cellOf Y ω' = cellOf Y ω}.Finite then Sum.inl ω else Sum.inr (cellOf Y ω)

/-- Two points with the same image under the replacement lie in the same cell. -/
theorem sets_cellOf_eq_of_collapse_eq {Y : Finset (Set α)} {ω ω' : α}
    (h : collapse Y ω = collapse Y ω') : cellOf Y ω = cellOf Y ω' := by
  unfold collapse at h
  split_ifs at h
  · rw [Sum.inl.inj h]
  · exact Sum.inr.inj h

/-- (part of main:finite) The replacement keeps the membership in the members of `Y`. -/
theorem mem_image_collapse_iff {Y : Finset (Set α)} {A : Set α} (hA : A ∈ Y) (ω : α) :
    collapse Y ω ∈ collapse Y '' A ↔ ω ∈ A := by
  refine ⟨?_, fun h => Set.mem_image_of_mem _ h⟩
  rintro ⟨ω', hω', he⟩
  have hmem : A ∈ cellOf Y ω' := sets_mem_cellOf.2 ⟨hA, hω'⟩
  rw [sets_cellOf_eq_of_collapse_eq he] at hmem
  exact (sets_mem_cellOf.1 hmem).2

/-- (part of main:finite) After the replacement, every set is finite, the members of `Y` among them: the
points of finite cells lie in finitely many finite cells, and each infinite cell is one point. -/
theorem finite_image_collapse (Y : Finset (Set α)) (A : Set α) :
    (collapse Y '' A).Finite := by
  -- the image of any set is finite: the points whose cell is finite lie in the finitely many
  -- finite cells, and the others go to the finitely many cells
  set F : Set α := {ω | {ω' | cellOf Y ω' = cellOf Y ω}.Finite} with hF
  have hFfin : F.Finite := by
    refine ((Y.powerset.finite_toSet.inter_of_left {s | {ω' | cellOf Y ω' = s}.Finite}).biUnion
      fun s hs => hs.2).subset fun ω hω => ?_
    exact Set.mem_biUnion (x := cellOf Y ω)
      ⟨mem_coe.2 (mem_powerset.2 (sets_cellOf_subset Y ω)), hω⟩ rfl
  refine ((hFfin.image Sum.inl).union (Y.powerset.finite_toSet.image Sum.inr)).subset ?_
  rintro _ ⟨ω, -, rfl⟩
  unfold collapse
  split_ifs with h
  · exact Or.inl ⟨ω, h, rfl⟩
  · exact Or.inr ⟨cellOf Y ω, mem_coe.2 (mem_powerset.2 (sets_cellOf_subset Y ω)), rfl⟩

/-- (part of main:finite) The replacement is one-to-one on `Y`: it does not change `|Y|`. -/
theorem injOn_image_collapse (Y : Finset (Set α)) : Set.InjOn (fun A => collapse Y '' A) Y := by
  intro A hA B hB h
  have h' : collapse Y '' A = collapse Y '' B := h
  ext ω
  rw [← mem_image_collapse_iff hA, ← mem_image_collapse_iff hB, h']

/-- (`main:finite`) The replacement keeps the relation `A = A₁ ⊎ A₂` among members of `Y`: it does not
change the left-hand side of (1). -/
theorem partition_collapse_iff {Y : Finset (Set α)} {A₁ A₂ A : Set α} (h₁ : A₁ ∈ Y) (h₂ : A₂ ∈ Y)
    (h : A ∈ Y) :
    (Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = A) ↔
      (Disjoint (collapse Y '' A₁) (collapse Y '' A₂) ∧
        collapse Y '' A₁ ∪ collapse Y '' A₂ = collapse Y '' A) := by
  constructor
  · rintro ⟨hd, rfl⟩
    refine ⟨Set.disjoint_left.2 ?_, (Set.image_union _ _ _).symm⟩
    rintro _ ⟨ω, hω, rfl⟩ hω₂
    exact Set.disjoint_left.1 hd hω ((mem_image_collapse_iff h₂ ω).1 hω₂)
  · rintro ⟨hd, hu⟩
    refine ⟨Set.disjoint_left.2 fun ω hω₁ hω₂ =>
      Set.disjoint_left.1 hd (Set.mem_image_of_mem _ hω₁) (Set.mem_image_of_mem _ hω₂), ?_⟩
    ext ω
    rw [Set.mem_union, ← mem_image_collapse_iff h₁, ← mem_image_collapse_iff h₂,
      ← mem_image_collapse_iff h, ← hu, Set.mem_union]

/-- The points of the members of `Y` after the replacement: a finite set (`finite_image_collapse`),
the coordinates of the reduction to finite sets. -/
def sets_points (Y : Finset (Set α)) : Finset (α ⊕ Finset (Set α)) :=
  (Y.finite_toSet.biUnion fun A _ => finite_image_collapse Y A).toFinset

open Classical in
/-- A set after the replacement, as a subset of the finite set of coordinates `sets_points Y`. -/
def sets_reduce (Y : Finset (Set α)) (A : Set α) : Finset (sets_points Y) :=
  univ.filter fun t => (t : α ⊕ Finset (Set α)) ∈ collapse Y '' A

/-- For a member `A` of `Y`, `sets_reduce Y A` is the replaced set `collapse Y '' A`. -/
theorem sets_image_val_reduce {Y : Finset (Set α)} {A : Set α} (hA : A ∈ Y) :
    Subtype.val '' (↑(sets_reduce Y A) : Set (sets_points Y)) = collapse Y '' A := by
  ext b
  simp only [sets_reduce, coe_filter, mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · intro hb
    refine ⟨⟨b, ?_⟩, hb, rfl⟩
    simp only [sets_points, Set.Finite.mem_toFinset, Set.mem_iUnion]
    exact ⟨A, hA, hb⟩

/-- The reduction is one-to-one on `Y`. -/
theorem sets_reduce_injOn (Y : Finset (Set α)) : Set.InjOn (sets_reduce Y) Y := by
  intro A hA B hB h
  apply injOn_image_collapse Y hA hB
  simp only
  rw [← sets_image_val_reduce hA, ← sets_image_val_reduce hB, h]

/-- The reduction keeps disjointness among members of `Y`. -/
theorem sets_reduce_disjoint_iff {Y : Finset (Set α)} {A B : Set α} (hA : A ∈ Y) (hB : B ∈ Y) :
    Disjoint (sets_reduce Y A) (sets_reduce Y B) ↔ Disjoint A B := by
  rw [← disjoint_coe, ← Set.disjoint_image_iff Subtype.val_injective, sets_image_val_reduce hA,
    sets_image_val_reduce hB]
  constructor
  · intro hd
    exact Set.disjoint_left.2 fun ω hω₁ hω₂ =>
      Set.disjoint_left.1 hd (Set.mem_image_of_mem _ hω₁) (Set.mem_image_of_mem _ hω₂)
  · intro hd
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨ω, hω, rfl⟩ hω₂
    exact Set.disjoint_left.1 hd hω ((mem_image_collapse_iff hB ω).1 hω₂)

open Classical in
/-- (Part of main:finite.) The reduction keeps the relation `A = A₁ ⊎ A₂` among members of `Y`. -/
theorem sets_reduce_partition_iff {Y : Finset (Set α)} {A₁ A₂ A : Set α} (h₁ : A₁ ∈ Y)
    (h₂ : A₂ ∈ Y) (h : A ∈ Y) :
    (Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = A) ↔
      (Disjoint (sets_reduce Y A₁) (sets_reduce Y A₂) ∧
        sets_reduce Y A₁ ∪ sets_reduce Y A₂ = sets_reduce Y A) := by
  rw [partition_collapse_iff h₁ h₂ h, ← disjoint_coe, ← coe_inj, coe_union,
    ← (Set.image_injective.2 Subtype.val_injective).eq_iff, Set.image_union,
    ← Set.disjoint_image_iff Subtype.val_injective, sets_image_val_reduce h₁,
    sets_image_val_reduce h₂, sets_image_val_reduce h]

/-- Through a map `Φ` that is one-to-one on `Y ⊇ X ∪ X₁ ∪ X₂` and keeps the relation `A = A₁ ⊎ A₂`
among members of `Y`, the triples of `X × X₁ × X₂` correspond to those of the images. -/
private theorem sets_card_partitionTriples_eq {γ : Type*} [DecidableEq γ] (Y : Finset (Set α))
    (Φ : Set α → Finset γ) (hinj : Set.InjOn Φ Y)
    (hrel : ∀ A₁ ∈ Y, ∀ A₂ ∈ Y, ∀ A ∈ Y,
      (Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = A ↔ Disjoint (Φ A₁) (Φ A₂) ∧ Φ A₁ ∪ Φ A₂ = Φ A))
    {X X₁ X₂ : Finset (Set α)} (hX : X ⊆ Y) (hX₁ : X₁ ⊆ Y) (hX₂ : X₂ ⊆ Y) :
    #(Kane2017Challenge.partitionTriples X X₁ X₂) =
      #((X.image Φ ×ˢ X₁.image Φ ×ˢ X₂.image Φ).filter
        fun t => Disjoint t.1 t.2.1 ∧ t.1 ∪ t.2.1 = t.2.2) := by
  refine card_bij (fun t _ => (Φ t.1, Φ t.2.1, Φ t.2.2)) ?_ ?_ ?_
  · rintro ⟨A₁, A₂, A⟩ ht
    simp only [Kane2017Challenge.partitionTriples, mem_filter, mem_product] at ht ⊢
    obtain ⟨⟨h₁, h₂, h⟩, hr⟩ := ht
    exact ⟨⟨mem_image_of_mem _ h₁, mem_image_of_mem _ h₂, mem_image_of_mem _ h⟩,
      (hrel A₁ (hX h₁) A₂ (hX₁ h₂) A (hX₂ h)).1 hr⟩
  · rintro ⟨A₁, A₂, A⟩ ht ⟨B₁, B₂, B⟩ ht' he
    simp only [Kane2017Challenge.partitionTriples, mem_filter, mem_product] at ht ht'
    simp only [Prod.mk.injEq] at he ⊢
    exact ⟨hinj (hX ht.1.1) (hX ht'.1.1) he.1, hinj (hX₁ ht.1.2.1) (hX₁ ht'.1.2.1) he.2.1,
      hinj (hX₂ ht.1.2.2) (hX₂ ht'.1.2.2) he.2.2⟩
  · rintro ⟨a, b, c⟩ hb
    simp only [mem_filter, mem_product, mem_image] at hb
    obtain ⟨⟨⟨A₁, h₁, rfl⟩, ⟨A₂, h₂, rfl⟩, ⟨A, h, rfl⟩⟩, hr⟩ := hb
    refine ⟨(A₁, A₂, A), ?_, rfl⟩
    simp only [Kane2017Challenge.partitionTriples, mem_filter, mem_product]
    exact ⟨⟨h₁, h₂, h⟩, (hrel A₁ (hX h₁) A₂ (hX₁ h₂) A (hX₂ h)).2 hr⟩

/-- The triples of `Y × Y₁ × Y₂` with `z = x ⊎ y` correspond to the disjoint pairs `(x, y) ∈ Y × Y₁`
with `x ∪ y ∈ Y₂`. -/
private theorem sets_card_triples_pairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y Y₁ Y₂ : Finset (Finset ι)) :
    #((Y ×ˢ Y₁ ×ˢ Y₂).filter fun t => Disjoint t.1 t.2.1 ∧ t.1 ∪ t.2.1 = t.2.2) =
      #((univ : Finset (Finset ι × Finset ι)).filter
        fun q => Disjoint q.1 q.2 ∧ q.1 ∈ Y ∧ q.2 ∈ Y₁ ∧ q.1 ∪ q.2 ∈ Y₂) := by
  refine card_nbij' (fun t => (t.1, t.2.1)) (fun q => (q.1, q.2, q.1 ∪ q.2)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ ht
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at ht ⊢
    obtain ⟨⟨hx, hy, hz⟩, hd, rfl⟩ := ht
    exact ⟨mem_univ _, hd, hx, hy, hz⟩
  · rintro ⟨x, y⟩ hq
    simp only [coe_filter, mem_product, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
    exact ⟨⟨hq.2.1, hq.2.2.1, hq.2.2.2⟩, hq.1, trivial⟩
  · rintro ⟨x, y, z⟩ ht
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at ht
    obtain ⟨-, -, rfl⟩ := ht
    rfl
  · rintro ⟨x, y⟩ -
    rfl

/-- With `f = 1_Y`, `g = 1_{Y₁}` and `h(z) = 1_{zᶜ ∈ Y₂}`, the convolution counts the disjoint pairs
`(x, y) ∈ Y × Y₁` with `x ∪ y ∈ Y₂`. -/
private theorem sets_conv_indicator3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y Y₁ Y₂ : Finset (Finset ι)) :
    conv (fun x => if x ∈ Y then (1 : ℝ) else 0) (fun y => if y ∈ Y₁ then (1 : ℝ) else 0)
      (fun z => if zᶜ ∈ Y₂ then (1 : ℝ) else 0) =
      #((univ : Finset (Finset ι × Finset ι)).filter
        fun q => Disjoint q.1 q.2 ∧ q.1 ∈ Y ∧ q.2 ∈ Y₁ ∧ q.1 ∪ q.2 ∈ Y₂) := by
  have hz : ∀ x y : Finset ι, ∑ z : Finset ι,
      (if Disjoint x y ∧ Disjoint x z ∧ Disjoint y z ∧ x ∪ y ∪ z = univ then
        (if x ∈ Y then (1 : ℝ) else 0) * (if y ∈ Y₁ then (1 : ℝ) else 0) *
          (if zᶜ ∈ Y₂ then (1 : ℝ) else 0) else 0) =
      if Disjoint x y ∧ x ∈ Y ∧ y ∈ Y₁ ∧ x ∪ y ∈ Y₂ then 1 else 0 := by
    intro x y
    simp only [cond_iff_compl]
    rw [Fintype.sum_eq_single (x ∪ y)ᶜ fun z hz => ite_eq_right_iff.2 fun h => absurd h.2 hz]
    simp only [compl_compl, and_true]
    by_cases h1 : Disjoint x y <;> by_cases h2 : x ∈ Y <;> by_cases h3 : y ∈ Y₁ <;>
      by_cases h4 : x ∪ y ∈ Y₂ <;> simp [h1, h2, h3, h4]
  unfold conv
  simp only [hz]
  rw [← Fintype.sum_prod_type (fun q : Finset ι × Finset ι =>
    if Disjoint q.1 q.2 ∧ q.1 ∈ Y ∧ q.2 ∈ Y₁ ∧ q.1 ∪ q.2 ∈ Y₂ then (1 : ℝ) else 0), sum_boole]

/-- **Theorem 1** (`main`). For a finite collection `X` of sets,
`|{(A₁, A₂, A) ∈ X × X × X : A = A₁ ⊎ A₂}| ≤ |X|^{3/p}`. -/
theorem theorem1 (X : Finset (Set α)) :
    (#(Kane2017Challenge.partitionTriples X X X) : ℝ) ≤ (#X : ℝ) ^ (3 / p) := by
  classical
  have h := theorem1_finset (X.image (sets_reduce X))
  rw [card_image_of_injOn (sets_reduce_injOn X)] at h
  rw [sets_card_partitionTriples_eq X (sets_reduce X) (sets_reduce_injOn X)
    (fun _ h₁ _ h₂ _ h => sets_reduce_partition_iff h₁ h₂ h) subset_rfl subset_rfl subset_rfl]
  exact h

/-- **The trivial bound (2)** (`aaa-triv`): there are `|X|²` pairs `(A₁, A₂)`, and the pair determines
`A`. -/
theorem trivial_bound_sets (X : Finset (Set α)) :
    #(Kane2017Challenge.partitionTriples X X X) ≤ #X ^ 2 := by
  rw [sq, ← card_product]
  refine card_le_card_of_injOn (fun t => (t.1, t.2.1)) (fun t ht => ?_) (fun t ht t' ht' htt => ?_)
  · simp only [Kane2017Challenge.partitionTriples, mem_coe, mem_filter, mem_product] at ht
    simp only [coe_product, Set.mem_prod, mem_coe]
    exact ⟨ht.1.1, ht.1.2.1⟩
  · simp only [Kane2017Challenge.partitionTriples, mem_coe, mem_filter] at ht ht'
    simp only [Prod.mk.injEq] at htt
    obtain ⟨a, b, c⟩ := t
    obtain ⟨a', b', c'⟩ := t'
    simp only at htt ht ht' ⊢
    obtain ⟨rfl, rfl⟩ := htt
    rw [← ht.2.2, ← ht'.2.2]

/-- **Remark 4** (`rem:three`). For finite collections `X`, `X₁`, `X₂` of sets,
`|{(A₁, A₂, A) ∈ X × X₁ × X₂ : A = A₁ ⊎ A₂}| ≤ |X|^{1/p} |X₁|^{1/p} |X₂|^{1/p}`. -/
theorem remark4 (X X₁ X₂ : Finset (Set α)) :
    (#(Kane2017Challenge.partitionTriples X X₁ X₂) : ℝ) ≤
      (#X : ℝ) ^ (1 / p) * (#X₁ : ℝ) ^ (1 / p) * (#X₂ : ℝ) ^ (1 / p) := by
  classical
  -- the reduction to finite sets, applied to `X ∪ X₁ ∪ X₂`
  set Y := X ∪ X₁ ∪ X₂ with hY
  have hX : X ⊆ Y := subset_union_left.trans subset_union_left
  have hX₁ : X₁ ⊆ Y := subset_union_right.trans subset_union_left
  have hX₂ : X₂ ⊆ Y := subset_union_right
  have hinj := sets_reduce_injOn Y
  -- the indicator functions on the subsets of the coordinates `sets_points Y`
  have h := theorem2 (sets_points Y) (fun x => if x ∈ X.image (sets_reduce Y) then (1 : ℝ) else 0)
    (fun y => if y ∈ X₁.image (sets_reduce Y) then (1 : ℝ) else 0)
    (fun z => if zᶜ ∈ X₂.image (sets_reduce Y) then (1 : ℝ) else 0)
  rw [sets_conv_indicator3, (lpNorm_indicator _).1, (lpNorm_indicator _).1, (lpNorm_indicator _).2,
    card_image_of_injOn (hinj.mono (coe_subset.2 hX)),
    card_image_of_injOn (hinj.mono (coe_subset.2 hX₁)),
    card_image_of_injOn (hinj.mono (coe_subset.2 hX₂)), ← sets_card_triples_pairs,
    ← sets_card_partitionTriples_eq Y (sets_reduce Y) hinj
      (fun _ h₁ _ h₂ _ h => sets_reduce_partition_iff h₁ h₂ h) hX hX₁ hX₂] at h
  exact h

open Classical in
/-- **ASTRAL's dynamic program** (`astral:pairs`): the pairs of clusters `x, y ∈ X` with `x ∩ y = ∅`
and `x ∪ y ∈ X`, which the paper's introduction says ASTRAL considers once each, number at most
`|X|^{3/p}`, with `3/p < 1.72599`: "we can now improve that analysis to `O(|X|^{1.72598…})`". -/
theorem astral_pairs (X : Finset (Set α)) :
    (#((X ×ˢ X).filter fun q => Disjoint q.1 q.2 ∧ q.1 ∪ q.2 ∈ X) : ℝ) ≤ (#X : ℝ) ^ (3 / p) ∧
      3 / p < 1.72599 := by
  refine ⟨?_, ?_⟩
  · -- the pair `(x, y)` is the triple `(x, y, x ∪ y)`
    have e : #((X ×ˢ X).filter fun q => Disjoint q.1 q.2 ∧ q.1 ∪ q.2 ∈ X) =
        #(Kane2017Challenge.partitionTriples X X X) := by
      refine card_nbij' (fun q => (q.1, q.2, q.1 ∪ q.2)) (fun t => (t.1, t.2.1)) ?_ ?_ ?_ ?_
      · rintro ⟨x, y⟩ hq
        simp only [Kane2017Challenge.partitionTriples, coe_filter, mem_product,
          Set.mem_ofPred_eq] at hq ⊢
        exact ⟨⟨hq.1.1, hq.1.2, hq.2.2⟩, hq.2.1, trivial⟩
      · rintro ⟨x, y, z⟩ ht
        simp only [Kane2017Challenge.partitionTriples, coe_filter, mem_product,
          Set.mem_ofPred_eq] at ht ⊢
        obtain ⟨⟨hx, hy, hz⟩, hd, rfl⟩ := ht
        exact ⟨⟨hx, hy⟩, hd, hz⟩
      · rintro ⟨x, y⟩ -
        rfl
      · rintro ⟨x, y, z⟩ ht
        simp only [Kane2017Challenge.partitionTriples, coe_filter, mem_product,
          Set.mem_ofPred_eq] at ht
        obtain ⟨-, -, rfl⟩ := ht
        rfl
    rw [e]
    exact theorem1 X
  · -- `p > 1.73814`, from `p log 3 = 3 log 3 - 2 log 2`
    have h2a := Real.log_two_gt_d9
    have h2b := Real.log_two_lt_d9
    have h3a := Real.log_three_gt_d9
    have h3b := Real.log_three_lt_d9
    have hl : p * Real.log 3 = 3 * Real.log 3 - 2 * Real.log 2 := by
      rw [p_mul_log_three, show (27 / 4 : ℝ) = 3 ^ 3 / 2 ^ 2 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hp0 := p_pos
    have hlo : 1.73814 < p := by
      by_contra h
      have := mul_le_mul_of_nonneg_right (not_lt.1 h) (by linarith : (0 : ℝ) ≤ Real.log 3)
      norm_num at h2a h2b h3a h3b this
      linarith
    rw [div_lt_iff₀ hp0]
    linarith

end Kane2017
