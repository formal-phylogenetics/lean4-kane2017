module

public import Kane2017.Section2.Elementary

/-!
# Kane, Tao 2017: the numerical values of Section 2

`p = log₂ 6 = 2.58496…`; at `x = 1`, the second derivatives `p(p-1) + p(p-2) = 5.60917…` and
`p(p-1)2^{p-2} = 6.14560…`; the second solution of (10), `x = 0.131657…`, where the two sides of
Lemma 8's one-variable form are `1.29634…` and `1.376738…` (rounded in the paper).
-/

@[expose] public noncomputable section

namespace Kane2017

open Real

/-- `log₂ 6 = 2.58496…` (`energy:p`). -/
theorem pE_value : 2.58496 ≤ pE ∧ pE < 2.58497 := by
  sorry

/-- (`elem:one:values`) `p(p-1) + p(p-2) = 5.60917…` and `p(p-1)2^{p-2} = 6.14560…`. -/
theorem elem_at_one_values :
    (5.60917 ≤ pE * (pE - 1) + pE * (pE - 2) ∧ pE * (pE - 1) + pE * (pE - 2) < 5.60918) ∧
      (6.14560 ≤ pE * (pE - 1) * 2 ^ (pE - 2) ∧ pE * (pE - 1) * 2 ^ (pE - 2) < 6.14561) := by
  sorry

/-- (`elem:value`) The second solution of (10) is `x = 0.131657…`, where the two sides of the inequality
are `1.29634…` and `1.376738…` (both rounded in the paper: `1.2963389…`, `1.3767377…`). -/
theorem elem_root_values {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (h : elemL x = 1) :
    (0.131657 ≤ x ∧ x < 0.131658) ∧ |elemN x - 1.29634| < 0.000005 ∧
      |(1 + x) ^ pE - 1.376738| < 0.0000005 := by
  sorry

end Kane2017
