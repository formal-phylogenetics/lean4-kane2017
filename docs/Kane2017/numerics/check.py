import sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_logs import *
P_LO, P_HI = F("1.738140492857085"), F("1.738140492857086")
PE_LO, PE_HI = F("2.584962500721156"), F("2.584962500721157")
a, b = F("10.70297"), F("10.7029705")
XLO, XHI = F("0.2556806"), F("0.2556807")
c1, c2 = F("0.67113"), F("0.67114")
xlo, xhi = F("0.1316574"), F("0.1316575")
T1, T2 = F("0.5526552"), F("0.5526553")
def chk(name, cond): print(("OK  " if cond else "FAIL"), name)
# p
chk("p_lo", 2*h2 <= (3 - P_LO)*l3); chk("p_hi", (3 - P_HI)*h3 <= 2*l2)
chk("p claims", F("1.73814") <= P_LO and P_HI < F("1.73815") and P_HI <= 3/F("1.72598") and 3/F("1.72599") < P_LO)
L = {}
for key, t in [("c1", c1), ("c2", c2), ("ah", a/2), ("am1", a-1), ("bh", b/2), ("bm1", b-1), ("a", a), ("b", b),
               ("xlo", XLO), ("xhi", XHI), ("ia", 1 + 1/a), ("ib", 1 + 1/b), ("za", 1 + (a-1)/2), ("zb", 1 + (b-1)/2),
               ("1a", 1 + a), ("1b", 1 + b), ("2a", 2*a), ("2b", 2*b),
               ("x2lo", xlo), ("x2hi", xhi), ("T1", T1), ("T2", T2), ("1xlo", 1 + xlo), ("1xhi", 1 + xhi),
               ("D1", F("1.3767375")), ("D2", F("1.3767385"))]:
    r = bounds(t); L[key] = (r["lo"], r["hi"]); print(key, r["a"], r["b"], r["c"], r["d"], r["n"], float(r["y"]), len(str(r["y"].denominator)))
lo = lambda k: L[k][0]; hi = lambda k: L[k][1]
chk("crit_first lo", hi("c1") * P_LO <= -h2)
chk("crit_first hi", -l2 < lo("c2") * P_HI)
chk("gU a < a", hi("ah") < lo("am1") * (P_LO - 1)); print(float(lo("am1") * (P_LO - 1) - hi("ah")))
chk("gU b > b", hi("bm1") * (P_HI - 1) < lo("bh")); print(float(lo("bh") - hi("bm1") * (P_HI - 1)))
chk("x >= XLO", P_LO * hi("xlo") <= -hi("b")); chk("x <= XHI", -lo("a") <= P_HI * lo("xhi"))
chk("x claims", F("0.25568") <= XLO and XHI < F("0.25569"))
chk("z claims", F("2.48086") <= XLO*(a-1) and XHI*(b-1) < F("2.48087")); print(float(XLO*(a-1)), float(XHI*(b-1)))
chk("fx", F("0.089321") <= lo("ib") and hi("ia") < F("0.089322"))
chk("fz", F("1.766695") <= lo("za") and hi("zb") < F("1.766696")); print(float(lo("za")), float(hi("zb")))
chk("F lo", F("0.040307") <= (3 - P_HI)*lo("1a") - hi("2b")); chk("F hi", (3 - P_LO)*hi("1b") - lo("2a") < F("0.040308"))
print(float((3 - P_HI)*lo("1a") - hi("2b")), float((3 - P_LO)*hi("1b") - lo("2a")))
# section 2
chk("pE lo", (PE_LO - 1)*h2 <= l3); chk("pE hi", h3 <= (PE_HI - 1)*l2)
chk("pE claims", F("2.58496") <= PE_LO and PE_HI < F("2.58497"))
chk("elem one", F("5.60917") <= 2*PE_LO**2 - 3*PE_LO and 2*PE_HI**2 - 3*PE_HI < F("5.60918") and F("6.14560") <= F(3,2)*PE_LO*(PE_LO-1) and F(3,2)*PE_HI*(PE_HI-1) < F("6.14561"))
QLO, QHI = (PE_LO - 2)/2, (PE_HI - 2)/2
chk("t(xlo) <= T1", QLO*hi("x2lo") <= lo("T1")); chk("t(xhi) >= T2", hi("T2") <= QHI*lo("x2hi"))
chk("L(xlo) < 1", xlo*T1**2 + 2*(1-xlo)*T1 < 1); chk("L(xhi) > 1", xhi*T2**2 + 2*(1-xhi)*T2 > 1)
Nlo = 1 + xlo + 2*xlo*(1+xlo)*T1; Nhi = 1 + xhi + 2*xhi*(1+xhi)*T2
chk("N", F("1.29634") - F("0.000005") < Nlo and Nhi < F("1.29634") + F("0.000005")); print(float(Nlo), float(Nhi))
chk("D lo", hi("D1") < PE_LO*lo("1xlo")); chk("D hi", PE_HI*hi("1xhi") < lo("D2"))
