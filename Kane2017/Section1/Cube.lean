module

public import Kane2017.Section1.Theorem1
public import Kane2017.Defs

/-!
# Kane, Tao 2017: the discrete cube as vectors and as subsets

The paper's discrete cube `{0,1}ⁿ ⊂ ℤⁿ` (`Kane2017Challenge.Cube n = Fin n → Fin 2`, with sums in
`ℤⁿ`) and the library's (`Finset (Fin n)`, a point as its support, `x + y + z = 1ⁿ` as a partition of
the coordinates into three disjoint sets) are the same: `supp` is a bijection that carries the
convolution and the `ℓ^q` norms of the one to those of the other. Theorem 2 in the paper's terms
follows.
-/

@[expose] public noncomputable section

namespace Kane2017

open Finset

/-- `p` of the Challenge is `p`. -/
theorem p_challenge : Kane2017Challenge.p = p := rfl

/-- The support `{i : xᵢ = 1}` of a point of `{0,1}ⁿ`. -/
def supp {n : ℕ} (x : Kane2017Challenge.Cube n) : Finset (Fin n) := univ.filter fun i => x i = 1

/-- `supp` is a bijection from `{0,1}ⁿ` onto the subsets of the coordinates. -/
def cubeEquiv (n : ℕ) : Kane2017Challenge.Cube n ≃ Finset (Fin n) where
  toFun := supp
  invFun s := fun i => if i ∈ s then 1 else 0
  left_inv x := by
    funext i
    simp only [supp, mem_filter, mem_univ, true_and]
    split_ifs with h
    · exact h.symm
    · omega
  right_inv s := by
    ext i
    simp only [supp, mem_filter, mem_univ, true_and]
    split_ifs with h <;> simp [h]

/-- `x + y + z = 1ⁿ` in `ℤⁿ` if and only if the supports of `x`, `y`, `z` are pairwise disjoint and
cover the coordinates. -/
theorem toInt_add_eq_ones_iff {n : ℕ} (x y z : Kane2017Challenge.Cube n) :
    Kane2017Challenge.toInt x + Kane2017Challenge.toInt y + Kane2017Challenge.toInt z =
        Kane2017Challenge.ones n ↔
      Disjoint (supp x) (supp y) ∧ Disjoint (supp x) (supp z) ∧ Disjoint (supp y) (supp z) ∧
        supp x ∪ supp y ∪ supp z = univ := by
  have key : ∀ a b c : Fin 2, ((a : ℕ) : ℤ) + ((b : ℕ) : ℤ) + ((c : ℕ) : ℤ) = 1 ↔
      ¬(a = 1 ∧ b = 1) ∧ ¬(a = 1 ∧ c = 1) ∧ ¬(b = 1 ∧ c = 1) ∧ (a = 1 ∨ b = 1 ∨ c = 1) := by
    decide
  rw [funext_iff]
  simp only [Pi.add_apply, Kane2017Challenge.toInt, Kane2017Challenge.ones, key, disjoint_left,
    supp, mem_filter, mem_univ, true_and, eq_univ_iff_forall, mem_union, forall_and, not_and,
    or_assoc]

/-- The convolution at `1ⁿ`, carried by `supp`. -/
theorem conv_cube {n : ℕ} (f g h : Kane2017Challenge.Cube n → ℝ) :
    Kane2017Challenge.conv f g h (Kane2017Challenge.ones n) =
      conv (f ∘ (cubeEquiv n).symm) (g ∘ (cubeEquiv n).symm) (h ∘ (cubeEquiv n).symm) := by
  unfold Kane2017Challenge.conv conv
  refine Fintype.sum_equiv (cubeEquiv n) _ _ fun x => ?_
  refine Fintype.sum_equiv (cubeEquiv n) _ _ fun y => ?_
  refine Fintype.sum_equiv (cubeEquiv n) _ _ fun z => ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  exact if_congr (toInt_add_eq_ones_iff x y z) rfl rfl

/-- The `ℓ^q` norm, carried by `supp`. -/
theorem lpNorm_cube {n : ℕ} (q : ℝ) (f : Kane2017Challenge.Cube n → ℝ) :
    Kane2017Challenge.lpNorm q f = lpNorm q (f ∘ (cubeEquiv n).symm) := by
  unfold Kane2017Challenge.lpNorm lpNorm
  congr 1
  exact Fintype.sum_equiv (cubeEquiv n) _ _ fun x => by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- **Theorem 2** (`conv`), in the paper's terms: for `n ≥ 1` and `f, g, h : {0,1}ⁿ → ℝ`,
`f * g * h (1ⁿ) ≤ ‖f‖_{ℓᵖ} ‖g‖_{ℓᵖ} ‖h‖_{ℓᵖ}`. -/
theorem theorem2_cube {n : ℕ} (_hn : 1 ≤ n) (f g h : Kane2017Challenge.Cube n → ℝ) :
    Kane2017Challenge.conv f g h (Kane2017Challenge.ones n) ≤
      Kane2017Challenge.lpNorm p f * Kane2017Challenge.lpNorm p g * Kane2017Challenge.lpNorm p h := by
  rw [conv_cube, lpNorm_cube, lpNorm_cube, lpNorm_cube]
  exact theorem2 (Fin n) _ _ _

/-- For `n = 1`, `f * g * h (1)` is the sum of the three products with one coordinate `1`: the
left-hand side of (3) in the case `n = 1`. -/
theorem conv_one (f g h : Kane2017Challenge.Cube 1 → ℝ) :
    Kane2017Challenge.conv f g h (Kane2017Challenge.ones 1) =
      f (fun _ => 1) * g (fun _ => 0) * h (fun _ => 0) +
        f (fun _ => 0) * g (fun _ => 1) * h (fun _ => 0) +
        f (fun _ => 0) * g (fun _ => 0) * h (fun _ => 1) := by
  have hsum : ∀ F : Kane2017Challenge.Cube 1 → ℝ, ∑ x, F x = F (fun _ => 0) + F (fun _ => 1) :=
    fun F => by
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) F (fun a => F (fun _ => a))
        fun x => congrArg F (funext fun i => congrArg x (Subsingleton.elim i default)),
        Fin.sum_univ_two]
  unfold Kane2017Challenge.conv
  simp only [hsum, funext_iff, Fin.forall_fin_one, Pi.add_apply, Kane2017Challenge.toInt,
    Kane2017Challenge.ones]
  norm_num
  ring

end Kane2017
