# Young's convolution inequality

Source: W. H. Young, *On the multiplication of successions of Fourier constants*, Proc. R. Soc.
Lond. A 87 (1912), 331–339; for sequences, G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*
(1934), Theorem 383.

## The statement

[`External.Young.young_three_halves`](Young.lean): for an abelian group `G`, functions `f, g, h`
supported on a finite set (an injection `e : ι → G` of a finite type) and `w ∈ G`,
`∑_{x + y + z = w} f(x) g(y) h(z) ≤ ‖f‖_{3/2} ‖g‖_{3/2} ‖h‖_{3/2}`: Young's inequality for the trilinear
form with counting measure and the exponents `3/2, 3/2, 3/2` (`1/q + 1/r + 1/s = 2`).

## How the paper uses it

Remark 3: "Young's convolution inequality establishes (3) with `p` replaced by `3/2` (or any exponent
less than `3/2`). This corresponds to the trivial bound (2)." The cube `{0,1}ⁿ` sits in `ℤⁿ`
([`Kane2017Challenge.toInt`](../../../palomar/Kane2017/Challenge.lean#L74)), and the remark is [`Kane2017.remark3`](../../Section1/Remark3.lean).

## The proof

The standard argument by Hölder's inequality with three exponents `3`: `|f(x) g(y) h(z)|` is the
product of `(|f(x)||g(y)|)^{1/2}`, `(|g(y)||h(z)|)^{1/2}`, `(|h(z)||f(x)|)^{1/2}`, summed over the pairs
`(x, y)` with `z` determined by `w`; each factor's cube sums to at most the product of two
`‖·‖_{3/2}^{3/2}`.
