from decimal import Decimal as D, getcontext
getcontext().prec = 50
L2 = D(2).ln(); L3 = D(3).ln(); L32 = (D(3)/2).ln()
p = (D(27)/4).ln()/L3
print("L2", L2); print("L3", L3); print("p", p, "3/p", 3/p)
print("2^-1/p", (-(L2/p)).exp())
def g(u): return 1 + ((u/2).ln()/(p-1)).exp()
lo, hi = D(3), D(20)
for _ in range(200):
    m = (lo+hi)/2
    if g(m) - m < 0: lo = m
    else: hi = m
u2 = lo
print("u2", u2)
for a in ["10.70297", "10.70298", "10.7029702", "10.7029705", "10.702971"]:
    a = D(a); print("h(", a, ")=", g(a)-a, " logdiff", (D(2)*L32*(a-1).ln() - (a/2).ln()*L3))
x = (-(u2.ln())/p).exp(); z = x*(u2-1)
print("x", x, "z", z, "(2x)^(1/(1-p))", ((2*x).ln()/(1-p)).exp())
print("fx", (1+1/u2).ln(), "fz", ((u2+1)/2).ln(), "F", (3-p)*(1+u2).ln() - (2*u2).ln())
print("F direct", 2*(1+(p*x.ln()).exp()).ln() + (1+(p*z.ln()).exp()).ln() - p*(2*x+z).ln())
pE = 1 + L3/L2
print("pE", pE, "p(2p-3)", pE*(2*pE-3), "1.5p(p-1)", D(3)/2*pE*(pE-1))
def rp(x, q): return (q*x.ln()).exp()
def L(x): return rp(x, pE-1) + 2*rp(x, (pE-2)/2) - 2*rp(x, pE/2)
lo, hi = D("0.05"), D("0.5")
for _ in range(200):
    m = (lo+hi)/2
    if L(m) < 1: lo = m
    else: hi = m
x2 = lo
print("x2", x2, "N", rp(x2,pE)+4*rp(x2,pE/2)+1, "Dv", rp(1+x2, pE))
for xx in ["0.1316574", "0.1316575"]:
    xx = D(xx); print("L-1 at", xx, L(xx)-1, "t", rp(xx,(pE-2)/2), "N", rp(xx,pE)+4*rp(xx,pE/2)+1, "D", rp(1+xx,pE))
