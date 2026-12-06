"""Certified enclosures of log t for the rationals t of the Kane-Tao numerics.

For each t, choose c = 2^i 3^j <= t near t, y = (t - c)/(t + c), and n terms of the series of
log((1+y)/(1-y)); the bounds are those of Kane2017.Num.log_mem_of_eq, rounded outward to 17 decimals.
Prints the Lean declarations and checks every inequality exactly with fractions."""
from fractions import Fraction as F
from decimal import Decimal, getcontext
import math, sys
getcontext().prec = 60
l2, h2 = F("0.69314718055994530"), F("0.69314718055994532")
l3, h3 = F("1.09861228866810968"), F("1.09861228866810971")
DIG = 17

def S(y, n): return sum(2 * F(1, 2*k+1) * y**(2*k+1) for k in range(n))
def T(y, n): return 2 * y**(2*n+1) / ((2*n+1) * (1 - y*y))

def floor_dec(x, d=DIG):
    q = F(10**d)
    return F(math.floor(x * q), 10**d)
def ceil_dec(x, d=DIG):
    q = F(10**d)
    return F(math.ceil(x * q), 10**d)
def fmt(x):
    # x is a fraction with denominator dividing 10^DIG
    s = Decimal(x.numerator) / Decimal(x.denominator)
    return format(s, "f")

def choose(t):
    best = None
    for i in range(-20, 21):
        for j in range(-12, 13):
            if abs(i) + abs(j) > 20: continue
            c = F(2)**i * F(3)**j
            if c > t: continue
            y = (t - c) / (t + c)
            if y >= F(1, 10): continue
            n = 1
            while T(y, n) > F(1, 10**19): n += 1
            cost = n * (len(str(y.denominator)) + len(str(y.numerator))) + 3 * (abs(i) + abs(j))
            if best is None or cost < best[0]:
                best = (cost, i, j, y, n)
    return best

def bounds(t):
    _, i, j, y, n = choose(t)
    a, c = (i, 0) if i >= 0 else (0, -i)
    b, d = (j, 0) if j >= 0 else (0, -j)
    lo_exact = a*l2 + b*l3 - (c*h2 + d*h3) + S(y, n)
    hi_exact = a*h2 + b*h3 - (c*l2 + d*l3) + S(y, n) + T(y, n)
    lo, hi = floor_dec(lo_exact), ceil_dec(hi_exact)
    assert t == F(2)**a * F(3)**b / (F(2)**c * F(3)**d) * ((1 + y) / (1 - y))
    assert lo <= lo_exact and hi_exact <= hi
    return dict(a=a, b=b, c=c, d=d, n=n, y=y, lo=lo, hi=hi)

def lean(name, expr, t, doc):
    r = bounds(t)
    y = r["y"]
    s = (f"/-- {doc} -/\n"
         f"private lemma {name} : ({fmt(r['lo'])} : ℝ) ≤ log ({expr}) ∧ log ({expr}) ≤ {fmt(r['hi'])} :=\n"
         f"  Num.log_mem_of_eq {r['a']} {r['b']} {r['c']} {r['d']} {r['n']} (y := {y.numerator} / {y.denominator})"
         f" (by norm_num) (by norm_num) (by norm_num)\n"
         f"    (by norm_num [Num.atanhSum, Finset.sum_range_succ])\n"
         f"    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])\n")
    return s, r

if __name__ == "__main__":
    pass
