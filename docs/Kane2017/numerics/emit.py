import sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_logs import *
a, b = F("10.70297"), F("10.7029705")
S1 = [("num_log_c1", "0.67113", F("0.67113")), ("num_log_c2", "0.67114", F("0.67114")),
      ("num_log_ah", "10.70297 / 2", a/2), ("num_log_am1", "10.70297 - 1", a-1),
      ("num_log_bh", "10.7029705 / 2", b/2), ("num_log_bm1", "10.7029705 - 1", b-1),
      ("num_log_a", "10.70297", a), ("num_log_b", "10.7029705", b),
      ("num_log_xlo", "0.2556806", F("0.2556806")), ("num_log_xhi", "0.2556807", F("0.2556807")),
      ("num_log_ia", "1 + 10.70297⁻¹", 1 + 1/a), ("num_log_ib", "1 + 10.7029705⁻¹", 1 + 1/b),
      ("num_log_za", "1 + (10.70297 - 1) / 2", 1 + (a-1)/2),
      ("num_log_zb", "1 + (10.7029705 - 1) / 2", 1 + (b-1)/2),
      ("num_log_1a", "1 + 10.70297", 1 + a), ("num_log_1b", "1 + 10.7029705", 1 + b),
      ("num_log_2a", "2 * 10.70297", 2*a), ("num_log_2b", "2 * 10.7029705", 2*b)]
S2 = [("num_log_xlo", "0.1316574", F("0.1316574")), ("num_log_xhi", "0.1316575", F("0.1316575")),
      ("num_log_T1", "0.5526552", F("0.5526552")), ("num_log_T2", "0.5526553", F("0.5526553")),
      ("num_log_1xlo", "1 + 0.1316574", 1 + F("0.1316574")),
      ("num_log_1xhi", "1 + 0.1316575", 1 + F("0.1316575")),
      ("num_log_D1", "1.3767375", F("1.3767375")), ("num_log_D2", "1.3767385", F("1.3767385"))]
SUP = str.maketrans("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹")
def factor(r):
    num = [f"2{str(r['a']).translate(SUP)}" if r['a'] > 1 else ("2" if r['a'] == 1 else ""),
           f"3{str(r['b']).translate(SUP)}" if r['b'] > 1 else ("3" if r['b'] == 1 else "")]
    den = [f"2{str(r['c']).translate(SUP)}" if r['c'] > 1 else ("2" if r['c'] == 1 else ""),
           f"3{str(r['d']).translate(SUP)}" if r['d'] > 1 else ("3" if r['d'] == 1 else "")]
    n = " ".join(x for x in num if x) or "1"
    d = " ".join(x for x in den if x)
    return n if not d else f"{n}/{d}" if " " not in d else f"{n}/({d})"
which = S1 if sys.argv[1] == "1" else S2
for name, expr, t in which:
    r = bounds(t)
    arg = f"({expr})" if " " in expr else expr
    y = r["y"]
    l1 = f"/-- Bounds on `log {arg}`, from `{expr} = {factor(r)} · (1 + y)/(1 - y)`,"
    if len(l1) <= 100:
        print(l1)
        print(f"`y = {y.numerator}/{y.denominator}`. -/")
    else:
        print(f"/-- Bounds on `log {arg}`, from")
        print(f"`{expr} = {factor(r)} · (1 + y)/(1 - y)`, `y = {y.numerator}/{y.denominator}`. -/")
    print(f"private lemma {name} :")
    line = f"    ({fmt(r['lo'])} : ℝ) ≤ log {arg} ∧ log {arg} ≤ {fmt(r['hi'])} :="
    if len(line) <= 100:
        print(line)
    else:
        print(f"    ({fmt(r['lo'])} : ℝ) ≤ log {arg} ∧")
        print(f"      log {arg} ≤ {fmt(r['hi'])} :=")
    print(f"  Num.log_mem_of_eq {r['a']} {r['b']} {r['c']} {r['d']} {r['n']} (y := {y.numerator} / {y.denominator})"
          f" (by norm_num) (by norm_num)")
    print(f"    (by norm_num) (by norm_num [Num.atanhSum, Finset.sum_range_succ])")
    print(f"    (by norm_num [Num.atanhSum, Num.atanhTail, Finset.sum_range_succ])")
    print()
