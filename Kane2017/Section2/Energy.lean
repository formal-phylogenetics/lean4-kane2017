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

/-- `a₁, a₂, a₃` determine `a₄ = a₁ + a₂ - a₃`: `E(A)` counts the triples `(a₁, a₂, a₃) ∈ A³` with
`a₁ + a₂ - a₃ ∈ A`. -/
private theorem en_energy_eq_triples {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    energy A = #((A ×ˢ A ×ˢ A).filter fun t => t.1 + t.2.1 - t.2.2 ∈ A) := by
  refine card_nbij' (fun t => (t.1, t.2.1, t.2.2.1))
    (fun s => (s.1, s.2.1, s.2.2, s.1 + s.2.1 - s.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ h
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at h ⊢
    refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1⟩, ?_⟩
    rw [h.2, add_sub_cancel_left]
    exact h.1.2.2.2
  · rintro ⟨a, b, c⟩ h
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at h ⊢
    exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩, by abel⟩
  · rintro ⟨a, b, c, d⟩ h
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at h
    simp [h.2]
  · rintro ⟨a, b, c⟩ _
    rfl

/-- (`energy:triv`) `E(A) ≤ |A|³`: `a₁, a₂, a₃` determine `a₄`. -/
theorem energy_le_cube {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    energy A ≤ #A ^ 3 := by
  rw [en_energy_eq_triples]
  exact (card_filter_le _ _).trans_eq (by simp only [card_product]; ring)

/-- (`energy:group`) `E(A) = |A|³` when `A` is a finite group. -/
theorem energy_subgroup {G : Type*} [AddCommGroup G] [DecidableEq G] (H : AddSubgroup G)
    (A : Finset G) (hA : (A : Set G) = H) : energy A = #A ^ 3 := by
  have hm : ∀ x, x ∈ A ↔ x ∈ H := fun x => by rw [← mem_coe, hA]; rfl
  rw [en_energy_eq_triples, filter_true_of_mem]
  · simp only [card_product]
    ring
  · rintro ⟨a, b, c⟩ h
    simp only [mem_product] at h
    simp only [hm] at h ⊢
    exact H.sub_mem (H.add_mem h.1 h.2.1) h.2.2

/-- The slice of `A ⊆ ℤ^{n+1}` at last coordinate `e`, as a subset of `ℤⁿ`. -/
def lastSlice {n : ℕ} (A : Finset (Fin (n + 1) → ℤ)) (e : ℤ) : Finset (Fin n → ℤ) :=
  (A.filter fun a => a (Fin.last n) = e).image Fin.init

/-- `x ∈ A_e` if and only if `(x, e) ∈ A`. -/
private theorem en_mem_lastSlice {n : ℕ} {A : Finset (Fin (n + 1) → ℤ)} {e : ℤ}
    {x : Fin n → ℤ} : x ∈ lastSlice A e ↔ Fin.snoc (α := fun _ => ℤ) x e ∈ A := by
  simp only [lastSlice, mem_image, mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hae⟩, rfl⟩
    rw [← hae, Fin.snoc_init_self]
    exact ha
  · intro h
    exact ⟨_, ⟨h, Fin.snoc_last _ _⟩, Fin.init_snoc _ _⟩

/-- `|A_e|` is the number of points of `A` with last coordinate `e`. -/
private theorem en_card_lastSlice {n : ℕ} (A : Finset (Fin (n + 1) → ℤ)) (e : ℤ) :
    #(lastSlice A e) = #(A.filter fun a => a (Fin.last n) = e) := by
  refine card_image_of_injOn fun a ha b hb h => ?_
  simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
  rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b, ha.2, hb.2]
  exact congrArg (Fin.snoc (α := fun _ => ℤ) · e) h

/-- The slices of a subset of `{0,1}^{n+1}` lie in `{0,1}ⁿ`, and `|A| = |A₀| + |A₁|`. -/
theorem slice_inCube {n : ℕ} {A : Finset (Fin (n + 1) → ℤ)} (hA : InCube A) :
    InCube (lastSlice A 0) ∧ InCube (lastSlice A 1) ∧ #A = #(lastSlice A 0) + #(lastSlice A 1) := by
  have hs : ∀ e, InCube (lastSlice A e) := fun e x hx i => by
    simpa using hA _ (en_mem_lastSlice.1 hx) i.castSucc
  refine ⟨hs 0, hs 1, ?_⟩
  rw [en_card_lastSlice, en_card_lastSlice,
    ← card_filter_add_card_filter_not (s := A) (fun a => a (Fin.last n) = 0)]
  congr 2
  refine filter_congr fun a ha => ?_
  rcases hA a ha (Fin.last n) with h | h <;> simp [h]

/-- `A = (A₀ × {0}) ⊎ (A₁ × {1})` for `A ⊆ {0,1}^{n+1}`: the union. -/
private theorem en_lastSlice_union {n : ℕ} {A : Finset (Fin (n + 1) → ℤ)} (hA : InCube A) :
    A = (lastSlice A 0).image (Fin.snoc (α := fun _ => ℤ) · 0) ∪
      (lastSlice A 1).image (Fin.snoc (α := fun _ => ℤ) · 1) := by
  ext a
  simp only [mem_union, mem_image, en_mem_lastSlice]
  constructor
  · intro ha
    rcases hA a ha (Fin.last n) with h | h
    · exact Or.inl ⟨Fin.init a, by rw [← h, Fin.snoc_init_self]; exact ha,
        by rw [← h, Fin.snoc_init_self]⟩
    · exact Or.inr ⟨Fin.init a, by rw [← h, Fin.snoc_init_self]; exact ha,
        by rw [← h, Fin.snoc_init_self]⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx

/-- `A = (A₀ × {0}) ⊎ (A₁ × {1})`: the two parts are disjoint. -/
private theorem en_disjoint_snoc {n : ℕ} (A₀ A₁ : Finset (Fin n → ℤ)) :
    Disjoint (A₀.image (Fin.snoc (α := fun _ => ℤ) · 0))
      (A₁.image (Fin.snoc (α := fun _ => ℤ) · 1)) := by
  rw [disjoint_left]
  simp only [mem_image, not_exists, not_and]
  rintro _ ⟨x, _, rfl⟩ y _ h
  simp at h

/-- `(x, a) + (y, b) = (x + y, a + b)` in `ℤⁿ × ℤ = ℤ^{n+1}`. -/
private theorem en_snoc_add {n : ℕ} (x y : Fin n → ℤ) (a b : ℤ) :
    Fin.snoc (α := fun _ => ℤ) x a + Fin.snoc (α := fun _ => ℤ) y b =
      Fin.snoc (α := fun _ => ℤ) (x + y) (a + b) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- The count `|{(a₁, a₂, a₃, a₄) ∈ A₁ × A₂ × A₃ × A₄ : a₁ + a₂ = a₃ + a₄}|` as a sum. -/
private theorem en_solutions4_eq_sum {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C D : Finset G) :
    solutions4 A B C D = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, if a + b = c + d then 1 else 0 := by
  rw [solutions4, card_filter]
  simp only [sum_product]

section Split

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The count is additive in its first set. -/
private theorem en_s4_union₁ {X Y : Finset G} (h : Disjoint X Y) (B C D : Finset G) :
    solutions4 (X ∪ Y) B C D = solutions4 X B C D + solutions4 Y B C D := by
  simp only [en_solutions4_eq_sum, sum_union h]

/-- The count is additive in its second set. -/
private theorem en_s4_union₂ {X Y : Finset G} (h : Disjoint X Y) (A C D : Finset G) :
    solutions4 A (X ∪ Y) C D = solutions4 A X C D + solutions4 A Y C D := by
  simp only [en_solutions4_eq_sum, sum_union h, sum_add_distrib]

/-- The count is additive in its third set. -/
private theorem en_s4_union₃ {X Y : Finset G} (h : Disjoint X Y) (A B D : Finset G) :
    solutions4 A B (X ∪ Y) D = solutions4 A B X D + solutions4 A B Y D := by
  simp only [en_solutions4_eq_sum, sum_union h, sum_add_distrib]

/-- The count is additive in its fourth set. -/
private theorem en_s4_union₄ {X Y : Finset G} (h : Disjoint X Y) (A B C : Finset G) :
    solutions4 A B C (X ∪ Y) = solutions4 A B C X + solutions4 A B C Y := by
  simp only [en_solutions4_eq_sum, sum_union h, sum_add_distrib]

/-- Relabelling `(a₁, a₂, a₃, a₄) ↦ (a₂, a₁, a₃, a₄)`. -/
private theorem en_s4_swap₁₂ (A B C D : Finset G) : solutions4 A B C D = solutions4 B A C D := by
  rw [en_solutions4_eq_sum, en_solutions4_eq_sum, sum_comm]
  simp only [add_comm]

/-- Relabelling `(a₁, a₂, a₃, a₄) ↦ (a₁, a₂, a₄, a₃)`. -/
private theorem en_s4_swap₃₄ (A B C D : Finset G) : solutions4 A B C D = solutions4 A B D C := by
  rw [en_solutions4_eq_sum, en_solutions4_eq_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  simp only [add_comm]

end Split

/-- The quadruples whose last coordinates are `(e₁, e₂, e₃, e₄)`: `(a₁, e₁) + (a₂, e₂) = (a₃, e₃) + (a₄, e₄)`
if and only if `a₁ + a₂ = a₃ + a₄` and `e₁ + e₂ = e₃ + e₄`. -/
private theorem en_s4_snoc {n : ℕ} (A B C D : Finset (Fin n → ℤ)) (e₁ e₂ e₃ e₄ : ℤ) :
    solutions4 (A.image (Fin.snoc (α := fun _ => ℤ) · e₁)) (B.image (Fin.snoc (α := fun _ => ℤ) · e₂))
      (C.image (Fin.snoc (α := fun _ => ℤ) · e₃)) (D.image (Fin.snoc (α := fun _ => ℤ) · e₄)) =
      if e₁ + e₂ = e₃ + e₄ then solutions4 A B C D else 0 := by
  have hi : ∀ (e : ℤ) (S : Finset (Fin n → ℤ)),
      Set.InjOn (Fin.snoc (α := fun _ => ℤ) · e) (S : Set (Fin n → ℤ)) :=
    fun e S => (Fin.snoc_left_injective (α := fun _ => ℤ) e).injOn
  simp only [en_solutions4_eq_sum, sum_image (hi _ _), en_snoc_add, Fin.snoc_inj]
  split_ifs with h <;> simp [h]

/-- **The splitting** (`energy:split`):
`E(A) = E(A₀) + 4|{(a₀, a₁, a₀', a₁') ∈ A₀ × A₁ × A₀ × A₁ : a₀ + a₁ = a₀' + a₁'}| + E(A₁)`. -/
theorem energy_split {n : ℕ} {A : Finset (Fin (n + 1) → ℤ)} (hA : InCube A) :
    energy A = energy (lastSlice A 0) + 4 * solutions4 (lastSlice A 0) (lastSlice A 1) (lastSlice A 0) (lastSlice A 1) +
      energy (lastSlice A 1) := by
  have key := en_lastSlice_union hA
  have hd := en_disjoint_snoc (lastSlice A 0) (lastSlice A 1)
  generalize lastSlice A 0 = A₀ at key hd ⊢
  generalize lastSlice A 1 = A₁ at key hd ⊢
  subst key
  -- the sixteen patterns of last coordinates `(e₁, e₂, e₃, e₄) ∈ {0,1}⁴`
  simp only [show ∀ X : Finset (Fin (n + 1) → ℤ), energy X = solutions4 X X X X from fun _ => rfl,
    show ∀ X : Finset (Fin n → ℤ), energy X = solutions4 X X X X from fun _ => rfl,
    en_s4_union₁ hd, en_s4_union₂ hd, en_s4_union₃ hd, en_s4_union₄ hd, en_s4_snoc]
  -- the six with `e₁ + e₂ = e₃ + e₄` remain; the four with sum `1` are relabelled
  norm_num
  rw [en_s4_swap₃₄ A₀ A₁ A₁ A₀, en_s4_swap₁₂ A₁ A₀ A₀ A₁, en_s4_swap₁₂ A₁ A₀ A₁ A₀,
    en_s4_swap₃₄ A₀ A₁ A₁ A₀]
  ring

section CauchySchwarz

variable {G ι κ : Type*} [AddCommGroup G] [DecidableEq G]

/-- The weighted count `∑_{i, i' ∈ s, k, k' ∈ t, u(i) + v(k) = u(i') + v(k')} F(i) H(k) F(i') H(k')`; with
`u = v = id` and `F = H = 1` it is `|{(a, b, a', b') ∈ s × t × s × t : a + b = a' + b'}|`. -/
def en_qs (s : Finset ι) (t : Finset κ) (u : ι → G) (v : κ → G) (F : ι → ℝ) (H : κ → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ k ∈ t, ∑ i' ∈ s, ∑ k' ∈ t,
    if u i + v k = u i' + v k' then F i * H k * F i' * H k' else 0

/-- The representation function `r(d) = ∑_{i, i' ∈ s, u(i) - u(i') = d} F(i) F(i')`; with `u = id` and
`F = 1` it is `|{(a, a') ∈ s² : a - a' = d}|`. -/
private def en_rep (s : Finset ι) (u : ι → G) (F : ι → ℝ) (d : G) : ℝ :=
  ∑ i ∈ s, ∑ i' ∈ s, if u i - u i' = d then F i * F i' else 0

/-- `r(d)` counts `a' - a = d` as well as `a - a' = d` (relabelling `(a, a') ↦ (a', a)`). -/
private theorem en_rep_swap (t : Finset κ) (v : κ → G) (H : κ → ℝ) (d : G) :
    ∑ k ∈ t, ∑ k' ∈ t, (if v k' - v k = d then H k * H k' else 0) = en_rep t v H d := by
  rw [en_rep, sum_comm]
  simp only [mul_comm]

/-- Writing `u(i) + v(k) = u(i') + v(k')` as `u(i) - u(i') = v(k') - v(k) = d`: the weighted count is
`∑_d r_s(d) r_t(d)`, the sum over any `D` containing the differences `u(i) - u(i')`. -/
private theorem en_qs_eq_sum_rep (s : Finset ι) (t : Finset κ) (u : ι → G) (v : κ → G)
    (F : ι → ℝ) (H : κ → ℝ) (D : Finset G) (hD : ∀ i ∈ s, ∀ i' ∈ s, u i - u i' ∈ D) :
    en_qs s t u v F H = ∑ d ∈ D, en_rep s u F d * en_rep t v H d := by
  have hA : ∀ d, en_rep s u F d * en_rep t v H d = ∑ i ∈ s, ∑ k ∈ t, ∑ i' ∈ s, ∑ k' ∈ t,
      if u i - u i' = d ∧ v k' - v k = d then F i * H k * F i' * H k' else 0 := by
    intro d
    rw [← en_rep_swap t v H d, en_rep, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [sum_mul_sum]
    refine sum_congr rfl fun i' _ => sum_congr rfl fun k' _ => ?_
    split_ifs <;> simp_all
    ring
  simp only [hA]
  symm
  rw [sum_comm]; refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun i' hi' => ?_
  rw [sum_comm]; refine sum_congr rfl fun k' _ => ?_
  simp only [ite_and]
  rw [sum_ite_eq]
  simp only [hD i hi i' hi', ↓reduceIte]
  have : v k' - v k = u i - u i' ↔ u i + v k = u i' + v k' := by
    rw [sub_eq_sub_iff_add_eq_add, eq_comm, add_comm (v k')]
  simp only [this]

/-- **The Cauchy-Schwarz inequality** for the weighted count:
`(∑_d r_s(d) r_t(d))² ≤ (∑_d r_s(d)²) (∑_d r_t(d)²)`, where `∑_d r_s(d)²` is the weighted count of `s`
with itself. -/
theorem en_cs (s : Finset ι) (t : Finset κ) (u : ι → G) (v : κ → G) (F : ι → ℝ) (H : κ → ℝ) :
    en_qs s t u v F H ^ 2 ≤ en_qs s s u u F F * en_qs t t v v H H := by
  classical
  set D := (s ×ˢ s).image (fun p => u p.1 - u p.2) ∪ (t ×ˢ t).image (fun p => v p.1 - v p.2)
  have h₁ : ∀ i ∈ s, ∀ i' ∈ s, u i - u i' ∈ D := fun i hi i' hi' =>
    mem_union_left _ (mem_image.2 ⟨(i, i'), mem_product.2 ⟨hi, hi'⟩, rfl⟩)
  have h₂ : ∀ k ∈ t, ∀ k' ∈ t, v k - v k' ∈ D := fun k hk k' hk' =>
    mem_union_right _ (mem_image.2 ⟨(k, k'), mem_product.2 ⟨hk, hk'⟩, rfl⟩)
  rw [en_qs_eq_sum_rep s t u v F H D h₁, en_qs_eq_sum_rep s s u u F F D h₁,
    en_qs_eq_sum_rep t t v v H H D h₂]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq D (en_rep s u F) (en_rep t v H)

end CauchySchwarz

/-- **Cauchy-Schwarz** (`energy:cs`), writing `a₀ + a₁ = a₀' + a₁'` as `a₀ - a₀' = a₁' - a₁`:
`|{(a₀, a₁, a₀', a₁') ∈ A₀ × A₁ × A₀ × A₁ : a₀ + a₁ = a₀' + a₁'}| ≤ E(A₀)^{1/2} E(A₁)^{1/2}`. -/
theorem solutions4_le_sqrt {G : Type*} [AddCommGroup G] [DecidableEq G] (A₀ A₁ : Finset G) :
    (solutions4 A₀ A₁ A₀ A₁ : ℝ) ≤ Real.sqrt (energy A₀) * Real.sqrt (energy A₁) := by
  have hq : ∀ A B : Finset G,
      (solutions4 A B A B : ℝ) = en_qs A B id id (fun _ => 1) (fun _ => 1) := fun A B => by
    rw [en_solutions4_eq_sum, en_qs]
    push_cast
    simp
  have h := en_cs A₀ A₁ id id (fun _ => (1 : ℝ)) (fun _ => 1)
  rw [← hq, ← hq, ← hq] at h
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

/-- `p = log₂ 6 > 0`. -/
theorem en_pE_pos : 0 < pE := Real.logb_pos (by norm_num) (by norm_num)

/-- **Theorem 7** (`energy`). For `n ≥ 0` and `A ⊆ {0,1}ⁿ`, `E(A) ≤ |A|^p`, `p = log₂ 6`. -/
theorem theorem7 {n : ℕ} (A : Finset (Fin n → ℤ)) (hA : InCube A) :
    (energy A : ℝ) ≤ (#A : ℝ) ^ pE := by
  induction n with
  | zero =>
    -- `{0,1}⁰` is a point: `|A| ≤ 1` and `E(A) ≤ |A|³ = |A|^p`
    have hp : pE ≠ 0 := en_pE_pos.ne'
    have h1 : #A ≤ 1 := card_le_one.2 fun a _ b _ => Subsingleton.elim a b
    have h3 : (energy A : ℝ) ≤ (#A : ℝ) ^ 3 := by exact_mod_cast energy_le_cube A
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h | h <;> rw [h] at h3 ⊢ <;>
      simpa [Real.zero_rpow hp] using h3
  | succ n ih =>
    obtain ⟨h₀, h₁, hc⟩ := slice_inCube hA
    rw [energy_split hA, hc]
    set A₀ := lastSlice A 0
    set A₁ := lastSlice A 1
    have a₀ : (0 : ℝ) ≤ #A₀ := Nat.cast_nonneg _
    have a₁ : (0 : ℝ) ≤ #A₁ := Nat.cast_nonneg _
    -- the induction hypothesis, `E(Aᵢ)^{1/2} ≤ |Aᵢ|^{p/2}`
    have hsq : ∀ (B : Finset (Fin n → ℤ)), InCube B →
        Real.sqrt (energy B) ≤ (#B : ℝ) ^ (pE / 2) := fun B hB => by
      rw [Real.sqrt_eq_rpow, div_eq_mul_one_div pE 2, Real.rpow_mul (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (ih B hB) (by norm_num)
    have hcs : (solutions4 A₀ A₁ A₀ A₁ : ℝ) ≤ ((#A₀ : ℝ) * #A₁) ^ (pE / 2) := by
      rw [Real.mul_rpow a₀ a₁]
      exact (solutions4_le_sqrt A₀ A₁).trans
        (mul_le_mul (hsq A₀ h₀) (hsq A₁ h₁) (Real.sqrt_nonneg _) (Real.rpow_nonneg a₀ _))
    push_cast
    calc (energy A₀ : ℝ) + 4 * solutions4 A₀ A₁ A₀ A₁ + energy A₁
        ≤ (#A₀ : ℝ) ^ pE + 4 * ((#A₀ : ℝ) * #A₁) ^ (pE / 2) + (#A₁ : ℝ) ^ pE := by
          have e₀ := ih A₀ h₀
          have e₁ := ih A₁ h₁
          gcongr
      _ ≤ ((#A₀ : ℝ) + #A₁) ^ pE := lemma8 a₀ a₁

/-- The cube `{0,1}ⁿ` as a subset of `ℤⁿ`. -/
def cubeSet (n : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => {0, 1}

/-- The energy of a product is the product of the energies: `(a₁, a₂, a₃, a₄)` is a solution of
`a₁ + a₂ = a₃ + a₄` in `∏ᵢ Sᵢ` if and only if each coordinate is a solution in `Sᵢ`. -/
private theorem en_energy_piFinset {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
    [DecidableEq G] (S : ι → Finset G) :
    energy (Fintype.piFinset S) = ∏ i, energy (S i) := by
  simp only [energy]
  rw [← Fintype.card_piFinset]
  refine card_nbij' (fun t i => (t.1 i, t.2.1 i, t.2.2.1 i, t.2.2.2 i))
    (fun u => (fun i => (u i).1, fun i => (u i).2.1, fun i => (u i).2.2.1, fun i => (u i).2.2.2))
    ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_coe, mem_filter, mem_product, Fintype.mem_piFinset] at h ⊢
    intro i
    exact ⟨⟨h.1.1 i, h.1.2.1 i, h.1.2.2.1 i, h.1.2.2.2 i⟩, congrFun h.2 i⟩
  · intro u h
    simp only [mem_coe, mem_filter, mem_product, Fintype.mem_piFinset] at h ⊢
    exact ⟨⟨fun i => (h i).1.1, fun i => (h i).1.2.1, fun i => (h i).1.2.2.1,
      fun i => (h i).1.2.2.2⟩, funext fun i => (h i).2⟩
  · intro t _
    rfl
  · intro u _
    rfl

/-- (`energy:cube`) `|{0,1}ⁿ| = 2ⁿ` and `E({0,1}ⁿ) = E({0,1})ⁿ = 6ⁿ`. -/
theorem energy_cubeSet (n : ℕ) : InCube (cubeSet n) ∧ #(cubeSet n) = 2 ^ n ∧
    energy (cubeSet n) = energy ({0, 1} : Finset ℤ) ^ n ∧ energy (cubeSet n) = 6 ^ n := by
  have h : energy (cubeSet n) = energy ({0, 1} : Finset ℤ) ^ n := by
    rw [cubeSet, en_energy_piFinset, prod_const, card_univ, Fintype.card_fin]
  refine ⟨fun a ha i => ?_, ?_, h, ?_⟩
  · simpa [cubeSet] using Fintype.mem_piFinset.1 ha i
  · rw [cubeSet, Fintype.card_piFinset_const]
    rfl
  · rw [h]
    congr 1

/-- `E({0,1}) = 6` in `ℤ`. -/
theorem energy_cube_one : energy ({0, 1} : Finset ℤ) = 6 := by
  decide

/-- **Theorem 7**, its second part (`energy:sharp`): the exponent cannot be replaced by any smaller
quantity. -/
theorem theorem7_sharp {q : ℝ} (hq : q < pE) :
    ∃ (n : ℕ) (A : Finset (Fin n → ℤ)), InCube A ∧ (#A : ℝ) ^ q < energy A := by
  -- `A = {0,1}ⁿ`, `n = 1`: `|A|^q = 2^q < 2^p = 6 = E(A)`
  obtain ⟨hA, hc, -, he⟩ := energy_cubeSet 1
  refine ⟨1, cubeSet 1, hA, ?_⟩
  rw [hc, he]
  push_cast
  rw [← two_rpow_pE]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hq

end Kane2017
