module

public import Kane2017.Section1.Clusters
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Kane, Tao 2017: the exponent `p` is best possible

The second part of Theorem 1 and the paper's proof of it (Section 1): for `n = 3m`, the collection `X`
of the subsets of `{1, …, n}` of size `n/3` or `2n/3` has `|X| = C(n, n/3) + C(n, 2n/3) =
2 n!/((n/3)!(2n/3)!)`; a member of size `2n/3` splits in `C(2n/3, n/3)` ways and one of size `n/3` in
none, so the left-hand side of (1) is `C(n, 2n/3) C(2n/3, n/3) = n!/((n/3)!)³`. By Stirling's
approximation `n! = nⁿ e^{-n+o(n)}`, it is `exp(n(log 3 + o(1)))`, while `|X| = exp((n/3)(log(27/4) +
o(1)))` (the paper writes `|S|`), and (1) fails for every `p' > p` once `n` is large.
-/

@[expose] public noncomputable section

namespace Kane2017

open Finset Filter Topology

/-- The paper's collection: the subsets of `{1, …, 3m}` of size `m` or `2m`. -/
def sharpFamily (m : ℕ) : Finset (Finset (Fin (3 * m))) :=
  univ.filter fun A => #A = m ∨ #A = 2 * m

/-- **Stirling's approximation** (`stirling`) as the paper uses it, `n! = nⁿ e^{-n+o(n)}`:
`(log n! - (n log n - n))/n → 0` (from Mathlib's `Stirling.tendsto_stirlingSeq_sqrt_pi`). -/
theorem stirling_log :
    Tendsto (fun n : ℕ => (Real.log (n.factorial : ℝ) - (n * Real.log n - n)) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n) / n) atTop (𝓝 0) :=
    ((Real.continuousAt_log (by positivity : √Real.pi ≠ 0)).tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi).div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => 1 / 2 * (Real.log (2 * n) / n)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_log_div_mul_add_atTop (1 / 2) 0 1 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_mul (1 / 2)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, pow_one]
    congr 2
    ring
  have h := h1.add h2
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Stirling.log_stirlingSeq_formula, Real.log_div hn' (Real.exp_pos 1).ne', Real.log_exp]
  field_simp
  ring

/-- The sets of size `k` in `Fin n` number `C(n, k)`. -/
private theorem sets_card_filter_card (n k : ℕ) :
    #((univ : Finset (Finset (Fin n))).filter fun A => #A = k) = n.choose k := by
  rw [show ((univ : Finset (Finset (Fin n))).filter fun A => #A = k) = powersetCard k univ by
    ext A; simp, card_powersetCard, card_univ, Fintype.card_fin]

/-- (`sharp:card`) `|X| = C(3m, m) + C(3m, 2m) = 2 (3m)!/(m!(2m)!)`. -/
theorem card_sharpFamily (m : ℕ) (hm : 1 ≤ m) :
    #(sharpFamily m) = (3 * m).choose m + (3 * m).choose (2 * m) ∧
      ((3 * m).choose m + (3 * m).choose (2 * m) : ℝ) =
        2 * (3 * m).factorial / (m.factorial * (2 * m).factorial) := by
  refine ⟨?_, ?_⟩
  · rw [sharpFamily, filter_or, card_union_of_disjoint, sets_card_filter_card,
      sets_card_filter_card]
    rw [disjoint_filter]
    intro A _ h1 h2
    omega
  · rw [Nat.cast_choose ℝ (by omega : m ≤ 3 * m), Nat.cast_choose ℝ (by omega : 2 * m ≤ 3 * m),
      show 3 * m - m = 2 * m by omega, show 3 * m - 2 * m = m by omega]
    field_simp
    ring

/-- (`sharp:splits`) A member of size `2m` splits into two members in `C(2m, m)` ways; one of size `m`
in none. -/
theorem splits_sharpFamily (m : ℕ) (hm : 1 ≤ m) (A : Finset (Fin (3 * m))) :
    (#A = 2 * m → #((sharpFamily m ×ˢ sharpFamily m).filter fun q =>
        Disjoint q.1 q.2 ∧ q.1 ∪ q.2 = A) = (2 * m).choose m) ∧
      (#A = m → #((sharpFamily m ×ˢ sharpFamily m).filter fun q =>
        Disjoint q.1 q.2 ∧ q.1 ∪ q.2 = A) = 0) := by
  have hmem : ∀ B, B ∈ sharpFamily m ↔ #B = m ∨ #B = 2 * m := fun B => by simp [sharpFamily]
  -- the sizes of the two parts add up to `|A|`
  have hsize : ∀ B C : Finset (Fin (3 * m)), Disjoint B C → B ∪ C = A → #B + #C = #A := by
    rintro B C hd rfl
    exact (card_union_of_disjoint hd).symm
  refine ⟨fun hA => ?_, fun hA => ?_⟩
  · -- both parts have size `m`: the split is the choice of `A₁ ⊆ A` of size `m`
    rw [show (2 * m).choose m = #(A.powersetCard m) by rw [card_powersetCard, hA]]
    refine card_nbij' (fun q => q.1) (fun B => (B, A \ B)) ?_ ?_ ?_ ?_
    · rintro ⟨B, C⟩ hq
      simp only [mem_coe, mem_filter, mem_product, hmem] at hq
      obtain ⟨⟨hB, hC⟩, hd, hU⟩ := hq
      have hs := hsize B C hd hU
      simp only [mem_coe, mem_powersetCard]
      exact ⟨hU ▸ subset_union_left, by omega⟩
    · intro B hB
      simp only [mem_coe, mem_powersetCard] at hB
      simp only [mem_coe, mem_filter, mem_product, hmem]
      refine ⟨⟨Or.inl hB.2, Or.inl ?_⟩, disjoint_sdiff, union_sdiff_of_subset hB.1⟩
      rw [card_sdiff_of_subset hB.1, hA, hB.2]
      omega
    · rintro ⟨B, C⟩ hq
      simp only [mem_coe, mem_filter, mem_product] at hq
      obtain ⟨-, hd, rfl⟩ := hq
      simp only [union_sdiff_cancel_left hd]
    · intro B _
      rfl
  · -- the parts would have sizes at least `m` each, adding up to `m`
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨B, C⟩ hq ⟨hd, hU⟩
    simp only [mem_product, hmem] at hq
    have := hsize B C hd hU
    omega

/-- (`sharp:count`) The left-hand side of (1) is `C(3m, 2m) C(2m, m) = (3m)!/(m!)³`. -/
theorem card_partitionTriples_sharpFamily (m : ℕ) (hm : 1 ≤ m) :
    #(partitionTriples (sharpFamily m)) = (3 * m).choose (2 * m) * (2 * m).choose m ∧
      ((3 * m).choose (2 * m) * (2 * m).choose m : ℝ) = (3 * m).factorial / (m.factorial) ^ 3 := by
  refine ⟨?_, ?_⟩
  · -- the triples, grouped by `A`: the splits of each `A`
    rw [card_eq_sum_card_fiberwise (s := partitionTriples (sharpFamily m)) (f := fun t => t.2.2)
      (t := sharpFamily m) fun t ht => by
        simp only [partitionTriples, mem_coe, mem_filter, mem_product] at ht ⊢
        exact ht.1.2.2]
    have hfib : ∀ A ∈ sharpFamily m,
        #((partitionTriples (sharpFamily m)).filter fun t => t.2.2 = A) =
          if #A = 2 * m then (2 * m).choose m else 0 := by
      intro A hA
      have e : #((partitionTriples (sharpFamily m)).filter fun t => t.2.2 = A) =
          #((sharpFamily m ×ˢ sharpFamily m).filter fun q => Disjoint q.1 q.2 ∧ q.1 ∪ q.2 = A) := by
        refine card_nbij' (fun t => (t.1, t.2.1)) (fun q => (q.1, q.2, A)) ?_ ?_ ?_ ?_
        · rintro ⟨B, C, D⟩ ht
          simp only [partitionTriples, mem_coe, mem_filter, mem_product] at ht ⊢
          obtain ⟨⟨⟨hB, hC, -⟩, hd, hU⟩, rfl⟩ := ht
          exact ⟨⟨hB, hC⟩, hd, hU⟩
        · rintro ⟨B, C⟩ hq
          simp only [partitionTriples, mem_coe, mem_filter, mem_product] at hq ⊢
          exact ⟨⟨⟨hq.1.1, hq.1.2, hA⟩, hq.2⟩, trivial⟩
        · rintro ⟨B, C, D⟩ ht
          simp only [partitionTriples, mem_coe, mem_filter, mem_product] at ht
          obtain ⟨-, rfl⟩ := ht
          rfl
        · rintro ⟨B, C⟩ -
          rfl
      rw [e]
      split_ifs with h
      · exact (splits_sharpFamily m hm A).1 h
      · have : #A = m := by
          simp only [sharpFamily, mem_filter, mem_univ, true_and] at hA
          tauto
        exact (splits_sharpFamily m hm A).2 this
    rw [sum_congr rfl hfib, ← sum_filter, sum_const, smul_eq_mul, sharpFamily, filter_filter]
    congr 1
    rw [← sets_card_filter_card]
    congr 1
    refine filter_congr fun A _ => ?_
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨Or.inr h, h⟩
  · rw [Nat.cast_choose ℝ (by omega : 2 * m ≤ 3 * m), Nat.cast_choose ℝ (by omega : m ≤ 2 * m),
      show 3 * m - 2 * m = m by omega, show 2 * m - m = m by omega]
    field_simp

/-- (`sharp:asym`) By Stirling: with `n = 3m`, the left-hand side of (1) is `exp(n(log 3 + o(1)))` and
`|X| = exp((n/3)(log(27/4) + o(1)))`. -/
theorem sharp_asymptotics :
    Tendsto (fun m : ℕ => Real.log (#(partitionTriples (sharpFamily m)) : ℝ) / (3 * m)) atTop
        (𝓝 (Real.log 3)) ∧
      Tendsto (fun m : ℕ => Real.log (#(sharpFamily m) : ℝ) / (3 * m)) atTop
        (𝓝 (Real.log (27 / 4) / 3)) := by
  -- `log n! = n log n - n + n ε(n)` with `ε(n) → 0` (Stirling)
  set ε : ℕ → ℝ := fun n => (Real.log (n.factorial : ℝ) - (n * Real.log n - n)) / n with hεdef
  have hε : ∀ n : ℕ, 1 ≤ n → Real.log (n.factorial : ℝ) = n * Real.log n - n + n * ε n := by
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [hεdef]
    field_simp
    ring
  have hε0 : Tendsto ε atTop (𝓝 0) := stirling_log
  have hεk : ∀ k : ℕ, 1 ≤ k → Tendsto (fun m : ℕ => ε (k * m)) atTop (𝓝 0) := fun k hk =>
    hε0.comp (tendsto_atTop_mono (fun m => show m ≤ k * m by nlinarith) tendsto_id)
  have hm3 : Tendsto (fun m : ℕ => (3 : ℝ) * m) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  -- `log(km) = log k + log m`
  have hlog : ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → Real.log ((k * m : ℕ) : ℝ) = Real.log k + Real.log m :=
    fun k m hk hm => by
      push_cast
      exact Real.log_mul (Nat.cast_ne_zero.2 (by omega)) (Nat.cast_ne_zero.2 (by omega))
  have hfac : ∀ n : ℕ, (n.factorial : ℝ) ≠ 0 := fun n =>
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  refine ⟨?_, ?_⟩
  · -- the left-hand side of (1) is `(3m)!/(m!)³`: `exp(3m(log 3 + o(1)))`
    have h := ((hεk 3 (by norm_num)).sub (hεk 1 le_rfl)).const_add (Real.log 3)
    rw [sub_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hT := card_partitionTriples_sharpFamily m hm
    rw [hT.1, Nat.cast_mul, hT.2, Real.log_div (hfac _) (pow_ne_zero _ (hfac _)), Real.log_pow,
      hε (3 * m) (by omega), hε m hm, hlog 3 m (by norm_num) hm]
    simp only [one_mul]
    push_cast
    field_simp
    ring
  · -- `|X| = 2 (3m)!/(m!(2m)!)`: `exp(m(log(27/4) + o(1)))`
    have hl : Real.log (27 / 4) / 3 =
        0 + (Real.log 3 - 2 / 3 * Real.log 2) + 0 - 0 / 3 - 2 / 3 * 0 := by
      rw [show (27 / 4 : ℝ) = 3 ^ 3 / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    have h := ((((tendsto_const_nhds (x := Real.log 2)).div_atTop hm3).add
      (tendsto_const_nhds (x := Real.log 3 - 2 / 3 * Real.log 2))).add (hεk 3 (by norm_num))).sub
      ((hεk 1 le_rfl).div_const 3) |>.sub ((hεk 2 (by norm_num)).const_mul (2 / 3))
    rw [hl]
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hX := card_sharpFamily m hm
    rw [hX.1, Nat.cast_add, hX.2, Real.log_div (mul_ne_zero two_ne_zero (hfac _))
      (mul_ne_zero (hfac _) (hfac _)), Real.log_mul two_ne_zero (hfac _),
      Real.log_mul (hfac _) (hfac _), hε (3 * m) (by omega), hε m hm, hε (2 * m) (by omega),
      hlog 3 m (by norm_num) hm, hlog 2 m (by norm_num) hm]
    simp only [one_mul]
    push_cast
    field_simp
    ring

open Classical in
/-- A collection of finite sets, read as a collection of sets, has the same triples. -/
private theorem sets_card_partitionTriples_coe {β : Type*} [DecidableEq β] (S : Finset (Finset β)) :
    #(Kane2017Challenge.partitionTriples (S.image fun A : Finset β => (A : Set β))
      (S.image fun A : Finset β => (A : Set β)) (S.image fun A : Finset β => (A : Set β))) =
      #(partitionTriples S) := by
  symm
  refine card_bij (fun t _ => ((t.1 : Set β), (t.2.1 : Set β), (t.2.2 : Set β))) ?_ ?_ ?_
  · rintro ⟨A₁, A₂, A⟩ ht
    simp only [partitionTriples, mem_filter, mem_product] at ht
    simp only [Kane2017Challenge.partitionTriples, mem_filter, mem_product, mem_image]
    obtain ⟨⟨h₁, h₂, h⟩, hd, rfl⟩ := ht
    exact ⟨⟨⟨A₁, h₁, rfl⟩, ⟨A₂, h₂, rfl⟩, ⟨A₁ ∪ A₂, h, rfl⟩⟩, disjoint_coe.2 hd,
      (coe_union _ _).symm⟩
  · rintro ⟨A₁, A₂, A⟩ _ ⟨B₁, B₂, B⟩ _ he
    simp only [Prod.mk.injEq, coe_inj] at he ⊢
    exact he
  · rintro ⟨a, b, c⟩ hb
    simp only [Kane2017Challenge.partitionTriples, mem_filter, mem_product, mem_image] at hb
    obtain ⟨⟨⟨A₁, h₁, rfl⟩, ⟨A₂, h₂, rfl⟩, ⟨A, h, rfl⟩⟩, hd, hU⟩ := hb
    refine ⟨(A₁, A₂, A), ?_, rfl⟩
    simp only [partitionTriples, mem_filter, mem_product]
    exact ⟨⟨h₁, h₂, h⟩, disjoint_coe.1 hd, coe_inj.1 (by rw [coe_union]; exact hU)⟩

/-- **Theorem 1**, its second part (`main:sharp`): the exponent `p` cannot be replaced by any larger
quantity; for `q > p`, some finite collection of subsets of `{1, …, n}` has more than `|X|^{3/q}`
triples. -/
theorem theorem1_sharp {q : ℝ} (hq : p < q) :
    ∃ (n : ℕ) (X : Finset (Set (Fin n))),
      (#X : ℝ) ^ (3 / q) < #(Kane2017Challenge.partitionTriples X X X) := by
  classical
  have hp0 := p_pos
  have hq0 : 0 < q := hp0.trans hq
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨hT, hX⟩ := sharp_asymptotics
  -- `log|T|/(3m) - (3/q) log|X|/(3m) → log 3 - log(27/4)/q = (1 - p/q) log 3 > 0`
  have hpos : 0 < Real.log 3 - 3 / q * (Real.log (27 / 4) / 3) := by
    rw [← p_mul_log_three]
    have e : 3 / q * (p * Real.log 3 / 3) = p / q * Real.log 3 := by field_simp
    have : p / q < 1 := (div_lt_one hq0).2 hq
    rw [e]
    nlinarith
  obtain ⟨m, hgt, hm⟩ :=
    (((hT.sub (hX.const_mul (3 / q))).eventually (lt_mem_nhds hpos)).and
      (eventually_ge_atTop 1)).exists
  have h3m : (0 : ℝ) < 3 * m := by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith
  rw [sub_pos, mul_div_assoc', div_lt_div_iff_of_pos_right h3m] at hgt
  have hXpos : (0 : ℝ) < #(sharpFamily m) := by
    rw [(card_sharpFamily m hm).1]
    exact Nat.cast_pos.2 (Nat.add_pos_left (Nat.choose_pos (by omega)) _)
  have hTpos : (0 : ℝ) < #(partitionTriples (sharpFamily m)) := by
    rw [(card_partitionTriples_sharpFamily m hm).1]
    exact Nat.cast_pos.2 (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
  -- the paper's collection, as a collection of sets
  refine ⟨3 * m, (sharpFamily m).image fun A : Finset (Fin (3 * m)) => (A : Set (Fin (3 * m))), ?_⟩
  rw [card_image_of_injective _ coe_injective, sets_card_partitionTriples_coe,
    Real.rpow_def_of_pos hXpos, ← Real.exp_log hTpos]
  exact Real.exp_lt_exp.2 (by linarith)

end Kane2017
