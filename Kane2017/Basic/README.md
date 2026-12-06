# General mathematics

Lemmas that say nothing about the paper, named as Mathlib would name them, so that they can be
contributed to Mathlib. They import only Mathlib.

| Module | What it holds |
| --- | --- |
| [`Numerics.lean`](Numerics.lean) | Certified rational enclosures of logarithms, in the namespace `Kane2017.Num`: the partial sums `atanhSum` and tail bounds `atanhTail` of `log((1+y)/(1-y)) = 2 ∑ y^{2k+1}/(2k+1)` (`log_mem_atanh`), `log 2` and `log 3` to `10^{-17}` (`log_two_mem`, `log_three_mem`), and the enclosure of `log t` for `t = 2^a 3^b/(2^c 3^d) · (1+y)/(1-y)` (`log_mem_of_eq`). The paper's decimals use them; `docs/Kane2017/numerics/` generates the instances. |

Before adding one, search Mathlib and lean4-phylogenetics (`Phylogenetics/ForMathlib/`): a lemma
that a second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-phylogenetics, docs/CONVENTIONS.md, Section 4).
