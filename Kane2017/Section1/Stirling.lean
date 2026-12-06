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
  sorry

/-- (`sharp:card`) `|X| = C(3m, m) + C(3m, 2m) = 2 (3m)!/(m!(2m)!)`. -/
theorem card_sharpFamily (m : ℕ) (hm : 1 ≤ m) :
    #(sharpFamily m) = (3 * m).choose m + (3 * m).choose (2 * m) ∧
      ((3 * m).choose m + (3 * m).choose (2 * m) : ℝ) =
        2 * (3 * m).factorial / (m.factorial * (2 * m).factorial) := by
  sorry

/-- (`sharp:splits`) A member of size `2m` splits into two members in `C(2m, m)` ways; one of size `m`
in none. -/
theorem splits_sharpFamily (m : ℕ) (hm : 1 ≤ m) (A : Finset (Fin (3 * m))) :
    (#A = 2 * m → #((sharpFamily m ×ˢ sharpFamily m).filter fun q =>
        Disjoint q.1 q.2 ∧ q.1 ∪ q.2 = A) = (2 * m).choose m) ∧
      (#A = m → #((sharpFamily m ×ˢ sharpFamily m).filter fun q =>
        Disjoint q.1 q.2 ∧ q.1 ∪ q.2 = A) = 0) := by
  sorry

/-- (`sharp:count`) The left-hand side of (1) is `C(3m, 2m) C(2m, m) = (3m)!/(m!)³`. -/
theorem card_partitionTriples_sharpFamily (m : ℕ) (hm : 1 ≤ m) :
    #(partitionTriples (sharpFamily m)) = (3 * m).choose (2 * m) * (2 * m).choose m ∧
      ((3 * m).choose (2 * m) * (2 * m).choose m : ℝ) = (3 * m).factorial / (m.factorial) ^ 3 := by
  sorry

/-- (`sharp:asym`) By Stirling: with `n = 3m`, the left-hand side of (1) is `exp(n(log 3 + o(1)))` and
`|X| = exp((n/3)(log(27/4) + o(1)))`. -/
theorem sharp_asymptotics :
    Tendsto (fun m : ℕ => Real.log (#(partitionTriples (sharpFamily m)) : ℝ) / (3 * m)) atTop
        (𝓝 (Real.log 3)) ∧
      Tendsto (fun m : ℕ => Real.log (#(sharpFamily m) : ℝ) / (3 * m)) atTop
        (𝓝 (Real.log (27 / 4) / 3)) := by
  sorry

/-- **Theorem 1**, its second part (`main:sharp`): the exponent `p` cannot be replaced by any larger
quantity; for `q > p`, some finite collection of subsets of `{1, …, n}` has more than `|X|^{3/q}`
triples. -/
theorem theorem1_sharp {q : ℝ} (hq : p < q) :
    ∃ (n : ℕ) (X : Finset (Set (Fin n))),
      (#X : ℝ) ^ (3 / q) < #(Kane2017Challenge.partitionTriples X X X) := by
  sorry

end Kane2017
