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

/-- The `k`-fold covering condition: every coordinate lies in exactly one of the `k` sets. -/
private theorem sets_condK_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (x : Fin k → Finset ι) :
    (Pairwise (Function.onFun Disjoint x) ∧ univ.sup x = univ) ↔ ∀ a, ∃! j, a ∈ x j := by
  constructor
  · rintro ⟨hd, hs⟩ a
    have ha : a ∈ univ.sup x := hs ▸ mem_univ a
    obtain ⟨j, -, hj⟩ := mem_sup.1 ha
    refine ⟨j, hj, fun j' hj' => ?_⟩
    by_contra hne
    exact disjoint_left.1 (hd hne) hj' hj
  · intro h
    refine ⟨fun i j hij => disjoint_left.2 fun a hi hj => hij ((h a).unique hi hj),
      eq_univ_iff_forall.2 fun a => ?_⟩
    obtain ⟨j, hj, -⟩ := h a
    exact mem_sup.2 ⟨j, mem_univ _, hj⟩

open Classical in
/-- **The splitting of the `k`-fold convolution**: on `ι ⊕ κ`, the sum over the tuples on `ι`
of the convolutions of the slices. -/
private theorem sets_convK_sum {k : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (f : Fin k → Finset (ι ⊕ κ) → ℝ) :
    convK f = ∑ x₁ : Fin k → Finset ι,
      if Pairwise (Function.onFun Disjoint x₁) ∧ univ.sup x₁ = univ then
        convK (fun j => slice (f j) (x₁ j)) else 0 := by
  classical
  let Φ : (Fin k → Finset ι) × (Fin k → Finset κ) ≃ (Fin k → Finset (ι ⊕ κ)) :=
    { toFun := fun u j => (u.1 j).disjSum (u.2 j)
      invFun := fun x => (fun j => (x j).toLeft, fun j => (x j).toRight)
      left_inv := fun u => by simp
      right_inv := fun x => by funext j; simp [Finset.toLeft_disjSum_toRight] }
  have hc : ∀ x₁ x₂, (Pairwise (Function.onFun Disjoint (Φ (x₁, x₂))) ∧
      univ.sup (Φ (x₁, x₂)) = univ) ↔
      (Pairwise (Function.onFun Disjoint x₁) ∧ univ.sup x₁ = univ) ∧
        (Pairwise (Function.onFun Disjoint x₂) ∧ univ.sup x₂ = univ) := by
    intro x₁ x₂
    rw [sets_condK_iff, sets_condK_iff, sets_condK_iff]
    simp only [Φ, Equiv.coe_fn_mk, Sum.forall, inl_mem_disjSum, inr_mem_disjSum]
  unfold convK
  rw [← Equiv.sum_comp Φ, Fintype.sum_prod_type]
  refine sum_congr rfl fun x₁ _ => ?_
  by_cases h₁ : Pairwise (Function.onFun Disjoint x₁) ∧ univ.sup x₁ = univ
  · rw [ite_eq_left h₁]
    refine sum_congr rfl fun x₂ _ => ?_
    by_cases h₂ : Pairwise (Function.onFun Disjoint x₂) ∧ univ.sup x₂ = univ
    · rw [ite_eq_left ((hc x₁ x₂).2 ⟨h₁, h₂⟩), ite_eq_left h₂]
      rfl
    · rw [ite_eq_right (fun h => h₂ ((hc x₁ x₂).1 h).2), ite_eq_right h₂]
  · rw [ite_eq_right h₁]
    exact sum_eq_zero fun x₂ _ => ite_eq_right fun h => h₁ ((hc x₁ x₂).1 h).1

/-- The `ℓ^q` norm of the norms of the slices is the `ℓ^q` norm. -/
private theorem sets_lpNorm_slice {q : ℝ} (hq : 0 < q) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : Finset (ι ⊕ κ) → ℝ) : lpNorm q (fun x₁ => lpNorm q (slice F x₁)) = lpNorm q F := by
  unfold lpNorm
  congr 1
  have h1 : ∀ x₁ : Finset ι, |(∑ x₂, |slice F x₁ x₂| ^ q) ^ (1 / q)| ^ q =
      ∑ x₂, |slice F x₁ x₂| ^ q := by
    intro x₁
    have hs : 0 ≤ ∑ x₂, |slice F x₁ x₂| ^ q := by positivity
    rw [abs_of_nonneg (by positivity), one_div, Real.rpow_inv_rpow hs hq.ne']
  simp only [h1]
  rw [← Fintype.sum_prod_type (fun u : Finset ι × Finset κ => |slice F u.1 u.2| ^ q)]
  exact Fintype.sum_equiv Finset.sumEquiv.symm.toEquiv _ _ fun u => rfl

/-- (`rem:k:tensor`) Proposition 5 for `k` functions: the estimate for `ι` and for `κ` gives it for
`ι ⊕ κ`. -/
theorem convKEstimate_sum {k : ℕ} {q : ℝ} (hq : 0 < q) {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hι : ConvKEstimate k q ι) (hκ : ConvKEstimate k q κ) :
    ConvKEstimate k q (ι ⊕ κ) := by
  classical
  intro f
  calc convK f
      = ∑ x₁ : Fin k → Finset ι,
          if Pairwise (Function.onFun Disjoint x₁) ∧ univ.sup x₁ = univ then
            convK (fun j => slice (f j) (x₁ j)) else 0 := sets_convK_sum f
    _ ≤ ∑ x₁ : Fin k → Finset ι,
          if Pairwise (Function.onFun Disjoint x₁) ∧ univ.sup x₁ = univ then
            ∏ j, lpNorm q (slice (f j) (x₁ j)) else 0 := by
        refine sum_le_sum fun x₁ _ => ?_
        split_ifs
        · exact hκ _
        · exact le_rfl
    _ = convK (fun j x₁ => lpNorm q (slice (f j) x₁)) := rfl
    _ ≤ ∏ j, lpNorm q (fun x₁ => lpNorm q (slice (f j) x₁)) := hι _
    _ = ∏ j, lpNorm q (f j) := by simp only [sets_lpNorm_slice hq]

/-- The estimate transfers along a bijection of the coordinates. -/
private theorem sets_convKEstimate_of_equiv {k : ℕ} {q : ℝ} {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (h : ConvKEstimate k q ι) :
    ConvKEstimate k q κ := by
  classical
  intro f
  have hcond : ∀ x : Fin k → Finset ι,
      (Pairwise (Function.onFun Disjoint fun j => e.finsetCongr (x j)) ∧
        univ.sup (fun j => e.finsetCongr (x j)) = univ) ↔
      (Pairwise (Function.onFun Disjoint x) ∧ univ.sup x = univ) := by
    intro x
    rw [sets_condK_iff, sets_condK_iff]
    simp only [Equiv.finsetCongr_apply, mem_map_equiv]
    exact (e.forall_congr_left (p := fun a => ∃! j, a ∈ x j)).symm
  have hconv : convK (fun j => f j ∘ e.finsetCongr) = convK f := by
    unfold convK
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e.finsetCongr) _ _ fun x => ?_
    simp only [Equiv.piCongrRight_apply, Function.comp_apply]
    exact if_congr (hcond x).symm rfl rfl
  have hnorm : ∀ F : Finset κ → ℝ, lpNorm q (F ∘ e.finsetCongr) = lpNorm q F := fun F => by
    unfold lpNorm
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp e.finsetCongr (fun x => |F x| ^ q)]
  rw [← hconv, ← prod_congr rfl fun j _ => hnorm (f j)]
  exact h _

/-- The case `n = 0`: `f₁ * ⋯ * f_k = f₁(∅) ⋯ f_k(∅)` and `‖f‖_{ℓ^q} = |f(∅)|`. -/
private theorem sets_convKEstimate_fin_zero {k : ℕ} {q : ℝ} (hq : q ≠ 0) :
    ConvKEstimate k q (Fin 0) := by
  classical
  intro f
  have hU : (univ : Finset (Finset (Fin 0))) = {∅} := by decide
  have hn : ∀ F : Finset (Fin 0) → ℝ, lpNorm q F = |F ∅| := fun F => by
    rw [lpNorm, hU, sum_singleton, one_div, Real.rpow_rpow_inv (abs_nonneg _) hq]
  simp only [hn]
  unfold convK
  rw [Fintype.sum_eq_single (fun _ => ∅) fun x hx =>
    absurd (funext fun j => Finset.eq_empty_of_isEmpty (x j)) hx]
  rw [ite_eq_left ⟨fun i j _ => disjoint_empty_left _, by ext a; exact a.elim0⟩, ← abs_prod]
  exact le_abs_self _

/-- For one coordinate, the tuples of disjoint sets covering it have one coordinate `{()}` and the
others `∅`: `f₁ * ⋯ * f_k (1) = ∑ⱼ fⱼ(1) ∏_{i ≠ j} fᵢ(0)`. -/
private theorem sets_convK_unit {k : ℕ} (f : Fin k → Finset Unit → ℝ) :
    convK f = ∑ j, f j univ * ∏ i ∈ univ.erase j, f i ∅ := by
  classical
  set e : Fin k → (Fin k → Finset Unit) := fun j i => if i = j then univ else ∅ with he_def
  have hu : (univ : Finset Unit) ≠ ∅ := univ_nonempty.ne_empty
  have he : Function.Injective e := by
    intro j j' h
    have := congrFun h j
    simp only [e, ite_true] at this
    by_contra hne
    exact hu (by rw [this, ite_eq_right hne])
  have hcond : ∀ x : Fin k → Finset Unit,
      (Pairwise (Function.onFun Disjoint x) ∧ univ.sup x = univ) ↔ ∃ j, e j = x := by
    intro x
    rw [sets_condK_iff]
    constructor
    · intro h
      obtain ⟨j, hj, hu'⟩ := h ()
      refine ⟨j, funext fun i => ?_⟩
      by_cases hij : i = j
      · subst hij
        simp only [e, ite_true]
        exact (eq_univ_iff_forall.2 fun a => hj).symm
      · simp only [e, ite_eq_right hij]
        exact (eq_empty_iff_forall_notMem.2 fun a ha => hij (hu' i ha)).symm
    · rintro ⟨j, rfl⟩ a
      refine ⟨j, by simp [e], fun i hi => ?_⟩
      by_contra hij
      simp [e, hij] at hi
  unfold convK
  rw [← sum_filter, show univ.filter (fun x : Fin k → Finset Unit =>
      Pairwise (Function.onFun Disjoint x) ∧ univ.sup x = univ) = univ.image e by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_image, hcond]]
  rw [sum_image fun j _ j' _ h => he h]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_prod_erase univ (fun i => f i (e j i)) (mem_univ j)]
  simp only [e, ite_true]
  congr 1
  exact prod_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi)]

/-- `p_k > 0` for `k ≥ 2`. -/
private theorem sets_pK_pos {k : ℕ} (hk : 2 ≤ k) : 0 < pK k := by
  rcases eq_or_lt_of_le hk with h | h
  · subst h
    rw [pK_two]
    norm_num
  · linarith [(pK_bounds (show 3 ≤ k by omega)).1]

/-- The case `n = 1` for nonnegative values: dividing by the norms reduces it to the
one-dimensional inequality. -/
private theorem sets_unitK_bound {k : ℕ} (hp : 0 < pK k)
    (h : ∀ a : Fin k → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) → lhsK k a ≤ 1)
    (u₀ u₁ : Fin k → ℝ) (hu₀ : ∀ j, 0 ≤ u₀ j) (hu₁ : ∀ j, 0 ≤ u₁ j) :
    ∑ j, u₁ j * ∏ i ∈ univ.erase j, u₀ i ≤
      ∏ j, (u₀ j ^ pK k + u₁ j ^ pK k) ^ (1 / pK k) := by
  have hrhs : 0 ≤ ∏ j, (u₀ j ^ pK k + u₁ j ^ pK k) ^ (1 / pK k) :=
    prod_nonneg fun j _ => Real.rpow_nonneg
      (add_nonneg (Real.rpow_nonneg (hu₀ j) _) (Real.rpow_nonneg (hu₁ j) _)) _
  by_cases hz : ∃ j, u₀ j ^ pK k + u₁ j ^ pK k = 0
  · -- a vanishing norm makes every term vanish
    obtain ⟨j₀, hj₀⟩ := hz
    have h0 : u₀ j₀ ^ pK k = 0 := by
      linarith [Real.rpow_nonneg (hu₀ j₀) (pK k), Real.rpow_nonneg (hu₁ j₀) (pK k)]
    have h1 : u₁ j₀ ^ pK k = 0 := by
      linarith [Real.rpow_nonneg (hu₀ j₀) (pK k), Real.rpow_nonneg (hu₁ j₀) (pK k)]
    rw [Real.rpow_eq_zero (hu₀ j₀) hp.ne'] at h0
    rw [Real.rpow_eq_zero (hu₁ j₀) hp.ne'] at h1
    have : ∑ j, u₁ j * ∏ i ∈ univ.erase j, u₀ i = 0 := sum_eq_zero fun j _ => by
      by_cases hj : j = j₀
      · rw [hj, h1, zero_mul]
      · rw [prod_eq_zero (mem_erase.2 ⟨Ne.symm hj, mem_univ _⟩) h0, mul_zero]
    linarith
  simp only [not_exists] at hz
  have hS : ∀ j, 0 < u₀ j ^ pK k + u₁ j ^ pK k := fun j =>
    lt_of_le_of_ne (add_nonneg (Real.rpow_nonneg (hu₀ j) _) (Real.rpow_nonneg (hu₁ j) _))
      (Ne.symm (hz j))
  set N : Fin k → ℝ := fun j => (u₀ j ^ pK k + u₁ j ^ pK k) ^ (1 / pK k) with hN_def
  have hN : ∀ j, 0 < N j := fun j => Real.rpow_pos_of_pos (hS j) _
  set a : Fin k → ℝ := fun j => u₀ j ^ pK k / (u₀ j ^ pK k + u₁ j ^ pK k) with ha_def
  have ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1 := fun j =>
    ⟨div_nonneg (Real.rpow_nonneg (hu₀ j) _) (hS j).le,
      div_le_one_of_le₀ (by linarith [Real.rpow_nonneg (hu₁ j) (pK k)]) (hS j).le⟩
  -- `(x^p / S)^{1/p} = x / S^{1/p}`
  have hn : ∀ x T : ℝ, 0 ≤ x → 0 < T → (x ^ pK k / T) ^ (1 / pK k) = x / T ^ (1 / pK k) := by
    intro x T hx hT
    rw [Real.div_rpow (by positivity) hT.le, one_div, Real.rpow_rpow_inv hx hp.ne']
  have h1a : ∀ j, 1 - a j = u₁ j ^ pK k / (u₀ j ^ pK k + u₁ j ^ pK k) := fun j => by
    have := (hS j).ne'
    simp only [a]
    field_simp
    ring
  have hterm : ∀ j, ((1 - a j) * ∏ i ∈ univ.erase j, a i) ^ (1 / pK k) =
      (u₁ j * ∏ i ∈ univ.erase j, u₀ i) / ∏ i, N i := by
    intro j
    rw [Real.mul_rpow (by rw [h1a]; exact div_nonneg (Real.rpow_nonneg (hu₁ j) _) (hS j).le)
      (prod_nonneg fun i _ => (ha i).1), h1a, hn _ _ (hu₁ j) (hS j),
      ← Real.finsetProd_rpow _ _ (fun i _ => (ha i).1)]
    simp only [a, hn _ _ (hu₀ _) (hS _)]
    rw [prod_div_distrib, ← mul_prod_erase univ N (mem_univ j)]
    have hN' : ∀ i, (u₀ i ^ pK k + u₁ i ^ pK k) ^ (1 / pK k) ≠ 0 := fun i => (hN i).ne'
    have hP : ∏ i ∈ univ.erase j, N i ≠ 0 := prod_ne_zero_iff.2 fun i _ => (hN i).ne'
    simp only [N] at hP ⊢
    field_simp
  have hl : lhsK k a = (∑ j, u₁ j * ∏ i ∈ univ.erase j, u₀ i) / ∏ i, N i := by
    unfold lhsK
    simp only [hterm]
    rw [sum_div]
  have key := h a ha
  rw [hl, div_le_one (prod_pos fun i _ => hN i)] at key
  exact key

/-- (`rem:k:n1`) The case `n = 1`: normalizing the norms, the estimate for one coordinate is the
one-dimensional inequality. As for `k = 3` (`convEstimate_unit`), the normalization
`fⱼ(0) = aⱼ^{1/p}`, `fⱼ(1) = (1 - aⱼ)^{1/p}` takes nonnegative functions with nonzero norms; the
proof passes to `|fⱼ|` (the convolution can only grow, the norms are unchanged), and a zero norm
makes both sides vanish. -/
theorem convKEstimate_unit_of {k : ℕ} (hk : 2 ≤ k)
    (h : ∀ a : Fin k → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) → lhsK k a ≤ 1) : ConvKEstimate k (pK k) Unit := by
  intro f
  have hp := sets_pK_pos hk
  have hU : (univ : Finset (Finset Unit)) = {∅, univ} := by decide
  have hne : (∅ : Finset Unit) ≠ univ := by decide
  have hnorm : ∀ j, lpNorm (pK k) (f j) = (|f j ∅| ^ pK k + |f j univ| ^ pK k) ^ (1 / pK k) :=
    fun j => by rw [lpNorm, hU, sum_pair hne]
  rw [sets_convK_unit]
  simp only [hnorm]
  refine le_trans (sum_le_sum fun j _ => ?_) (sets_unitK_bound hp h (fun j => |f j ∅|)
    (fun j => |f j univ|) (fun _ => abs_nonneg _) (fun _ => abs_nonneg _))
  rw [← abs_prod, ← abs_mul]
  exact le_abs_self _

/-- Theorem 2 for `k` functions on the subsets of any finite set of coordinates, by induction on the
dimension from the cases `n = 0` and `n = 1`. -/
private theorem sets_convKEstimate {k : ℕ} (hk : 3 ≤ k) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ConvKEstimate k (pK k) ι := by
  have hp := sets_pK_pos (show 2 ≤ k by omega)
  have hunit := convKEstimate_unit_of (show 2 ≤ k by omega) fun a ha =>
    inequalityK (show 2 ≤ k by omega) a ha
  have hfin : ∀ n : ℕ, ConvKEstimate k (pK k) (Fin n) := by
    intro n
    induction n with
    | zero => exact sets_convKEstimate_fin_zero hp.ne'
    | succ n ih =>
      exact sets_convKEstimate_of_equiv
        ((Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv)
        (convKEstimate_sum hp ih hunit)
  exact sets_convKEstimate_of_equiv (Fintype.equivFin ι).symm (hfin _)

/-- A sum of `k` values in `{0, 1}` is `1` exactly when one of them is `1`. -/
private theorem sets_sum_fin_two_eq_one_iff {k : ℕ} (v : Fin k → Fin 2) :
    ∑ j, ((v j : ℕ) : ℤ) = 1 ↔ ∃! j, v j = 1 := by
  classical
  have h01 : ∀ b : Fin 2, ((b : ℕ) : ℤ) = if b = 1 then 1 else 0 := by decide
  simp only [h01]
  rw [sum_boole, Nat.cast_eq_one, card_eq_one_iff_existsUnique]
  simp only [mem_filter, mem_univ, true_and]

open Classical in
/-- The `k`-fold convolution at `1ⁿ`, carried by `supp`. -/
private theorem sets_convK_cube {k n : ℕ} (f : Fin k → Kane2017Challenge.Cube n → ℝ) :
    Kane2017Challenge.convK f (Kane2017Challenge.ones n) =
      convK (fun j => f j ∘ (cubeEquiv n).symm) := by
  unfold Kane2017Challenge.convK convK
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => cubeEquiv n) _ _ fun x => ?_
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, Function.comp_apply, Equiv.symm_apply_apply]
  refine if_congr ?_ rfl rfl
  have hsupp : ∀ (y : Kane2017Challenge.Cube n) (i : Fin n), i ∈ cubeEquiv n y ↔ y i = 1 :=
    fun y i => by simp [cubeEquiv, supp]
  rw [sets_condK_iff, funext_iff]
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, hsupp]
  refine forall_congr' fun i => ?_
  rw [Finset.sum_apply]
  exact sets_sum_fin_two_eq_one_iff (fun j => x j i)

/-- **Remark 6**, the convolution bound (`rem:k`), in the paper's terms. -/
theorem remark6_conv {k n : ℕ} (hk : 3 ≤ k) (f : Fin k → Kane2017Challenge.Cube n → ℝ) :
    Kane2017Challenge.convK f (Kane2017Challenge.ones n) ≤
      ∏ j, Kane2017Challenge.lpNorm (pK k) (f j) := by
  rw [sets_convK_cube]
  simp only [lpNorm_cube]
  exact sets_convKEstimate hk (Fin n) _

/-- The `ℓ^q` norm of an indicator function `1_Y` is `|Y|^{1/q}`, also for `z ↦ 1_{zᶜ ∈ Y}`. -/
private theorem sets_lpNorm_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℝ} (hq : 0 < q)
    (Y : Finset (Finset ι)) :
    lpNorm q (fun x => if x ∈ Y then (1 : ℝ) else 0) = (#Y : ℝ) ^ (1 / q) ∧
      lpNorm q (fun z => if zᶜ ∈ Y then (1 : ℝ) else 0) = (#Y : ℝ) ^ (1 / q) := by
  have hind : ∀ (P : Prop) [Decidable P],
      |(if P then (1 : ℝ) else 0)| ^ q = if P then 1 else 0 := by
    intro P _
    split_ifs <;> simp [Real.zero_rpow hq.ne']
  have hsum : ∑ x : Finset ι, (if x ∈ Y then (1 : ℝ) else 0) = #Y := by
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  refine ⟨?_, ?_⟩ <;> unfold lpNorm <;> simp only [hind]
  · rw [hsum]
  · rw [← hsum]
    congr 1
    exact Fintype.sum_equiv (compl_involutive.toPerm _) _ _ fun z => rfl

/-- The covering condition for `k = m + 1` sets: the first `m` are pairwise disjoint and the last
is the complement of their union. -/
private theorem sets_condK_snoc_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (y : Fin (m + 1) → Finset ι) :
    (Pairwise (Function.onFun Disjoint y) ∧ univ.sup y = univ) ↔
      Pairwise (Function.onFun Disjoint (Fin.init y)) ∧
        y (Fin.last m) = (univ.sup (Fin.init y))ᶜ := by
  rw [sets_condK_iff]
  constructor
  · intro h
    refine ⟨fun i j hij => disjoint_left.2 fun a hi hj =>
      hij (Fin.castSucc_injective _ ((h a).unique hi hj)), ?_⟩
    ext a
    simp only [mem_compl, mem_sup, mem_univ, true_and, Fin.init, not_exists]
    obtain ⟨j₀, hj₀, hu⟩ := h a
    constructor
    · intro ha i hi
      exact Fin.castSucc_ne_last i ((hu _ hi).trans (hu _ ha).symm)
    · intro hn
      rcases j₀.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl
      · exact absurd hj₀ (hn i)
      · exact hj₀
  · rintro ⟨hd, hl⟩ a
    by_cases ha : ∃ i : Fin m, a ∈ y i.castSucc
    · obtain ⟨i, hi⟩ := ha
      refine ⟨i.castSucc, hi, fun j hj => ?_⟩
      rcases j.eq_castSucc_or_eq_last with ⟨j', rfl⟩ | rfl
      · by_contra hne
        have hji : j' ≠ i := fun h => hne (h ▸ rfl)
        exact disjoint_left.1 (hd hji) hj hi
      · rw [hl, mem_compl, mem_sup] at hj
        exact absurd ⟨i, mem_univ _, hi⟩ hj
    · refine ⟨Fin.last m, ?_, fun j hj => ?_⟩
      · show a ∈ y (Fin.last m)
        rw [hl, mem_compl, mem_sup]
        rintro ⟨i, -, hi⟩
        exact ha ⟨i, hi⟩
      · rcases j.eq_castSucc_or_eq_last with ⟨j', rfl⟩ | rfl
        · exact absurd ⟨j', hj⟩ ha
        · rfl

open Classical in
/-- Through `Subtype.val`, the union of the replaced sets is the union of their images. -/
private theorem sets_image_val_sup {α : Type*} (Y : Finset (Set α)) {m : ℕ}
    (F : Fin m → Finset (sets_points Y)) :
    Subtype.val '' (↑(univ.sup F) : Set (sets_points Y)) =
      ⋃ j, Subtype.val '' (↑(F j) : Set (sets_points Y)) := by
  ext b
  simp only [Set.mem_image, mem_coe, mem_sup, mem_univ, true_and, Set.mem_iUnion]
  constructor
  · rintro ⟨t, ⟨j, hj⟩, rfl⟩
    exact ⟨j, t, hj, rfl⟩
  · rintro ⟨j, t, hj, rfl⟩
    exact ⟨t, ⟨j, hj⟩, rfl⟩

open Classical in
/-- (`main:finite`, for `k - 1` sets) The reduction to finite sets keeps the relation
`A = A₁ ⊎ ⋯ ⊎ A_{k-1}` among members of `Y`: the union. -/
private theorem sets_reduce_sup_iff {α : Type*} {Y : Finset (Set α)} {m : ℕ} {B : Fin m → Set α}
    {A : Set α} (hB : ∀ j, B j ∈ Y) (hA : A ∈ Y) :
    univ.sup (fun j => sets_reduce Y (B j)) = sets_reduce Y A ↔ (⋃ j, B j) = A := by
  have hBj : ∀ j, Subtype.val '' (↑(sets_reduce Y (B j)) : Set (sets_points Y)) =
      collapse Y '' B j := fun j => sets_image_val_reduce (hB j)
  rw [← coe_inj, ← (Set.image_injective.2 Subtype.val_injective).eq_iff, sets_image_val_sup,
    sets_image_val_reduce hA]
  simp only [hBj]
  rw [← Set.image_iUnion]
  constructor
  · intro h
    ext ω
    rw [← mem_image_collapse_iff hA, ← h, Set.image_iUnion, Set.mem_iUnion, Set.mem_iUnion]
    exact exists_congr fun j => (mem_image_collapse_iff (hB j) ω).symm
  · intro h
    rw [h]

/-- **Remark 6**, the partitions into `k - 1` parts (`rem:k:sets`): for `k ≥ 3` and a finite
collection `X` of sets, `|{(A₁, …, A_{k-1}, A) ∈ Xᵏ : A = A₁ ⊎ ⋯ ⊎ A_{k-1}}| ≤ |X|^{k/p_k}`. -/
theorem remark6_sets {α : Type*} {k : ℕ} (hk : 3 ≤ k) (X : Finset (Set α)) :
    (#(Kane2017Challenge.partitionTuples k X) : ℝ) ≤ (#X : ℝ) ^ ((k : ℝ) / pK k) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hp := sets_pK_pos (show 2 ≤ m + 1 by omega)
  -- the reduction to finite sets: the members of `X` as subsets of the finite set `T`
  set T := sets_points X
  set X' := X.image (sets_reduce X) with hX'_def
  have hX' : #X' = #X := card_image_of_injOn (sets_reduce_injOn X)
  set W := ((Fintype.piFinset fun _ : Fin m => X') ×ˢ X').filter
    fun t : (Fin m → Finset T) × Finset T =>
      Pairwise (Function.onFun Disjoint t.1) ∧ univ.sup t.1 = t.2 with hW
  have hA : #(Kane2017Challenge.partitionTuples (m + 1) X) = #W := by
    refine card_bij (fun t _ => (fun j => sets_reduce X (t.1 j), sets_reduce X t.2)) ?_ ?_ ?_
    · rintro ⟨B, A⟩ ht
      simp only [Kane2017Challenge.partitionTuples, mem_filter, mem_product,
        Fintype.mem_piFinset] at ht
      obtain ⟨⟨hB, hA⟩, hd, hU⟩ := ht
      simp only [hW, mem_filter, mem_product, Fintype.mem_piFinset]
      exact ⟨⟨fun j => mem_image_of_mem _ (hB j), mem_image_of_mem _ hA⟩,
        fun i j hij => (sets_reduce_disjoint_iff (hB i) (hB j)).2 (hd hij),
        (sets_reduce_sup_iff hB hA).2 hU⟩
    · rintro ⟨B, A⟩ ht ⟨B', A'⟩ ht' he
      simp only [Kane2017Challenge.partitionTuples, mem_filter, mem_product,
        Fintype.mem_piFinset] at ht ht'
      simp only [Prod.mk.injEq] at he ⊢
      exact ⟨funext fun j => sets_reduce_injOn X (ht.1.1 j) (ht'.1.1 j) (congrFun he.1 j),
        sets_reduce_injOn X ht.1.2 ht'.1.2 he.2⟩
    · rintro ⟨x, A'⟩ hb
      simp only [hW, mem_filter, mem_product, Fintype.mem_piFinset] at hb
      obtain ⟨⟨hx, hA'⟩, hd, hU⟩ := hb
      choose B hB hBx using fun j => mem_image.1 (hx j)
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
      have hx' : (fun j => sets_reduce X (B j)) = x := funext hBx
      refine ⟨(B, A), ?_, by simp only [hx']⟩
      simp only [Kane2017Challenge.partitionTuples, mem_filter, mem_product, Fintype.mem_piFinset]
      refine ⟨⟨hB, hA⟩, fun i j hij => (sets_reduce_disjoint_iff (hB i) (hB j)).1 ?_,
        (sets_reduce_sup_iff hB hA).1 (hx' ▸ hU)⟩
      rw [hBx, hBx]
      exact hd hij
  -- the indicator functions `f₁ = ⋯ = f_{k-1} = 1_X`, `f_k = 1_{complement ∈ X}`
  set ind : Finset T → ℝ := fun x => if x ∈ X' then 1 else 0 with hind
  set indc : Finset T → ℝ := fun z => if zᶜ ∈ X' then 1 else 0 with hindc
  set f : Fin (m + 1) → Finset T → ℝ := fun j => if j = Fin.last m then indc else ind with hf
  have hconv : convK f = #W := by
    unfold convK
    have hprod : ∀ y : Fin (m + 1) → Finset T, ∏ j, f j (y j) =
        if (∀ i : Fin m, y i.castSucc ∈ X') ∧ (y (Fin.last m))ᶜ ∈ X' then 1 else 0 := by
      intro y
      rw [Fin.prod_univ_castSucc]
      simp only [hf, Fin.castSucc_ne_last, ite_false, ite_true, hind, hindc]
      rw [Fintype.prod_boole, ite_and]
      split_ifs <;> simp
    simp only [hprod, ← ite_and]
    rw [sum_boole]
    congr 1
    refine card_nbij' (fun y => (Fin.init y, (y (Fin.last m))ᶜ)) (fun t => Fin.snoc t.1 t.2ᶜ)
      ?_ ?_ ?_ ?_
    · intro y hy
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, sets_condK_snoc_iff] at hy
      obtain ⟨⟨hd, hl⟩, hX, hc⟩ := hy
      simp only [hW, coe_filter, mem_product, Fintype.mem_piFinset, Set.mem_ofPred_eq]
      refine ⟨⟨hX, hc⟩, hd, ?_⟩
      rw [hl, compl_compl]
    · rintro ⟨x, A⟩ ht
      simp only [hW, coe_filter, mem_product, Fintype.mem_piFinset, Set.mem_ofPred_eq] at ht
      obtain ⟨⟨hx, hA⟩, hd, hU⟩ := ht
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, sets_condK_snoc_iff,
        Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc, compl_compl]
      exact ⟨⟨hd, by rw [hU]⟩, hx, hA⟩
    · intro y hy
      simp only [compl_compl, Fin.snoc_init_self]
    · rintro ⟨x, A⟩ -
      simp only [Fin.init_snoc, Fin.snoc_last, compl_compl]
  -- Theorem 2 for `k` functions, and the norms `|X|^{1/p_k}`
  have hest := sets_convKEstimate hk T f
  have hnorm : ∀ j, lpNorm (pK (m + 1)) (f j) = (#X : ℝ) ^ (1 / pK (m + 1)) := by
    intro j
    rw [← hX']
    by_cases hj : j = Fin.last m
    · simp only [hf, hj, ite_true]
      exact (sets_lpNorm_indicator hp X').2
    · simp only [hf, hj, ite_false]
      exact (sets_lpNorm_indicator hp X').1
  rw [hconv, prod_congr rfl fun j _ => hnorm j, prod_const, card_univ, Fintype.card_fin] at hest
  rw [hA]
  refine hest.trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring

end Kane2017
