# The results the paper cites

One directory per source, `Kane2017/External/<Source>/`, with modules `Kane2017.External.<Source>.…`,
declarations in the namespace `External.<Source>`, and a [`README.md`](README.md) giving the source, the
statement, how the paper uses it and the argument that proves it. These modules import Mathlib,
[`Kane2017/Basic/`](../Basic) and the libraries this repository requires, never the paper's library.

| Source | Statement | Argument |
| --- | --- | --- |
| [Young](Young/README.md) | Young's convolution inequality for the trilinear form, exponents `3/2, 3/2, 3/2` ([`External.Young.young_three_halves`](Young/Young.lean#L31)), used in Remark 3 | Hölder's inequality, twice |

The paper's other citations used in proofs are in Mathlib: Stirling's formula
(`Stirling.tendsto_stirlingSeq_sqrt_pi`, as [`Kane2017.stirling_log`](../Section1/Stirling.lean#L29)), the Cauchy-Schwarz and
arithmetic-geometric mean inequalities. A source that another repository of the collection already
formalizes is not formalized again: its statement here is proved from that repository's theorem
(lean4-phylogenetics, docs/CONVENTIONS.md, Sections 4 and 6).
