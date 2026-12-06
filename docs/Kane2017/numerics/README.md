# The certified numerical values

The paper's decimals ([`Kane2017.Section1.Numerics`](../../../Kane2017/Section1/Numerics.lean), [`Kane2017.Section2.Numerics`](../../../Kane2017/Section2/Numerics.lean)) reduce to comparisons
of logarithms of rationals. Each logarithm is enclosed by
[`Kane2017.Num.log_mem_of_eq`](../../../Kane2017/Basic/Numerics.lean): `t = 2^a 3^b/(2^c 3^d) · (1+y)/(1-y)`
and `n` terms of the series `log((1+y)/(1-y)) = 2 ∑ y^{2k+1}/(2k+1)`, with log 2 and log 3 known to
`10^{-17}`; the bounds are rounded outward to 17 decimals and checked by `norm_num`.

- [`gen_logs.py`](gen_logs.py): chooses the factorization, `y` and `n` for each rational `t`, and computes the rounded
  bounds.
- `emit.py 1` and `emit.py 2`: print the generated declarations (the private lemmas `num_log_*`) of
  `Section1/Numerics.lean` and `Section2/Numerics.lean`; the output appears verbatim in those files.
- [`check.py`](check.py): rechecks every final inequality of the proofs with exact fractions.
- [`values.py`](values.py): the true values, with Python's `decimal`.

Run from the repository root, with Python 3 and no other package:

```sh
python3 docs/Kane2017/numerics/emit.py 1
python3 docs/Kane2017/numerics/check.py
```
