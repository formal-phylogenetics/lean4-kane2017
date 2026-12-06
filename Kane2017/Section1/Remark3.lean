module

public import Kane2017.Section1.Cube
public import Kane2017.External.Young.Young

/-!
# Kane, Tao 2017: Remark 3, Young's inequality

"Young's convolution inequality establishes (3) with `p` replaced by `3/2` (or any exponent less than
`3/2`). This corresponds to the trivial bound (2)."
-/

@[expose] public noncomputable section

namespace Kane2017

open Finset

/-- `x ↦ x` as a vector of `ℤⁿ` is one-to-one on `{0,1}ⁿ`. -/
private theorem sets_toInt_injective {n : ℕ} :
    Function.Injective (Kane2017Challenge.toInt (n := n)) := by
  intro x y hxy
  funext i
  have := congrFun hxy i
  simp only [Kane2017Challenge.toInt, Nat.cast_inj] at this
  exact Fin.ext this

/-- **Remark 3** (`rem:young`): by Young's inequality, (3) holds with `3/2` in place of `p`. -/
theorem remark3 {n : ℕ} (f g h : Kane2017Challenge.Cube n → ℝ) :
    Kane2017Challenge.conv f g h (Kane2017Challenge.ones n) ≤
      Kane2017Challenge.lpNorm (3 / 2) f * Kane2017Challenge.lpNorm (3 / 2) g *
        Kane2017Challenge.lpNorm (3 / 2) h := by
  -- Young's inequality on `ℤⁿ`, for functions supported on `{0,1}ⁿ`
  have hY := External.Young.young_three_halves Kane2017Challenge.toInt sets_toInt_injective f g h
    (Kane2017Challenge.ones n)
  have e : (1 / (3 / 2 : ℝ)) = 2 / 3 := by norm_num
  unfold Kane2017Challenge.conv Kane2017Challenge.lpNorm
  rw [e]
  convert hY

/-- **Remark 3** (`rem:young:lt`): (3) holds with any exponent `q ∈ (0, 3/2]` in place of `p`. -/
theorem remark3_le {n : ℕ} {q : ℝ} (hq : 0 < q) (hq2 : q ≤ 3 / 2) (f g h : Kane2017Challenge.Cube n → ℝ) :
    Kane2017Challenge.conv f g h (Kane2017Challenge.ones n) ≤
      Kane2017Challenge.lpNorm q f * Kane2017Challenge.lpNorm q g * Kane2017Challenge.lpNorm q h := by
  -- the `ℓ^q` norms decrease in `q`: `‖F‖_{3/2} ≤ ‖F‖_q`
  have hmono : ∀ F : Kane2017Challenge.Cube n → ℝ,
      Kane2017Challenge.lpNorm (3 / 2) F ≤ Kane2017Challenge.lpNorm q F := fun F =>
    Real.rpow_sum_rpow_le univ (f := fun x => |F x|) (fun _ _ => abs_nonneg _) hq hq2
  have hnn : ∀ (r : ℝ) (F : Kane2017Challenge.Cube n → ℝ), 0 ≤ Kane2017Challenge.lpNorm r F :=
    fun r F => Real.rpow_nonneg (sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _) _
  refine (remark3 f g h).trans (mul_le_mul (mul_le_mul (hmono f) (hmono g) (hnn _ _) (hnn _ _))
    (hmono h) (hnn _ _) (mul_nonneg (hnn _ _) (hnn _ _)))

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

/-- The triples of `X` with `z = x ⊎ y` correspond to the disjoint pairs `(x, y) ∈ X × X` with
`x ∪ y ∈ X`. -/
private theorem sets_card_partitionTriples_pairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Finset (Finset ι)) :
    #(partitionTriples X) = #((univ : Finset (Finset ι × Finset ι)).filter
      fun q => Disjoint q.1 q.2 ∧ q.1 ∈ X ∧ q.2 ∈ X ∧ q.1 ∪ q.2 ∈ X) := by
  refine card_nbij' (fun t => (t.1, t.2.1)) (fun q => (q.1, q.2, q.1 ∪ q.2)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ ht
    simp only [partitionTriples, coe_filter, mem_product, Set.mem_ofPred_eq] at ht ⊢
    obtain ⟨⟨hx, hy, hz⟩, hd, rfl⟩ := ht
    exact ⟨mem_univ _, hd, hx, hy, hz⟩
  · rintro ⟨x, y⟩ hq
    simp only [partitionTriples, coe_filter, mem_product, mem_univ, true_and,
      Set.mem_ofPred_eq] at hq ⊢
    exact ⟨⟨hq.2.1, hq.2.2.1, hq.2.2.2⟩, hq.1, trivial⟩
  · rintro ⟨x, y, z⟩ ht
    simp only [partitionTriples, coe_filter, mem_product, Set.mem_ofPred_eq] at ht
    obtain ⟨-, -, rfl⟩ := ht
    rfl
  · rintro ⟨x, y⟩ -
    rfl

/-- **Remark 3** (`rem:young:triv`): Young's inequality applied to the indicator functions of the
proof of Theorem 1 gives the trivial bound (2), `|X|^{3/(3/2)} = |X|²`. -/
theorem remark3_trivial {n : ℕ} (X : Finset (Finset (Fin n))) :
    (#(partitionTriples X) : ℝ) ≤ (#X : ℝ) ^ (3 / (3 / 2 : ℝ)) ∧ (#X : ℝ) ^ (3 / (3 / 2 : ℝ)) = (#X : ℝ) ^ 2 := by
  have h2 : (#X : ℝ) ^ (3 / (3 / 2 : ℝ)) = (#X : ℝ) ^ 2 := by
    rw [show (3 / (3 / 2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨?_, h2⟩
  -- Young's inequality for the indicator functions of the proof of Theorem 1
  have hY := remark3 ((fun x => if x ∈ X then (1 : ℝ) else 0) ∘ cubeEquiv n)
    ((fun y => if y ∈ X then (1 : ℝ) else 0) ∘ cubeEquiv n)
    ((fun z => if zᶜ ∈ X then (1 : ℝ) else 0) ∘ cubeEquiv n)
  simp only [conv_cube, lpNorm_cube, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id] at hY
  have hq : (0 : ℝ) < 3 / 2 := by norm_num
  rw [conv_indicator, (sets_lpNorm_indicator hq X).1, (sets_lpNorm_indicator hq X).2] at hY
  have h3 : (#X : ℝ) ^ (3 / (3 / 2 : ℝ)) = ((#X : ℝ) ^ (1 / (3 / 2 : ℝ))) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    norm_num
  rw [sets_card_partitionTriples_pairs, h3]
  linarith [show ((#X : ℝ) ^ (1 / (3 / 2 : ℝ))) ^ (3 : ℕ) =
    (#X : ℝ) ^ (1 / (3 / 2 : ℝ)) * (#X : ℝ) ^ (1 / (3 / 2 : ℝ)) * (#X : ℝ) ^ (1 / (3 / 2 : ℝ)) by
      ring]

end Kane2017
