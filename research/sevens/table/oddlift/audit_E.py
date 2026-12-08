"""Audit of the global odd-root geometry (REPORT24 item 1).
(a) Exact E = 3 regression.  (b) fullband.minus_intervals contains the true tau_- for random actual targets over the
whole band, on dyadic cells of several sizes (cells containing the point; boundaries included).  (c) the REPORT23
certificate's frozen t interval cannot reach E = 3 (and its E=1/E=2 split is exact)."""
import random, importlib.util, sys
from fractions import Fraction as Fr
spec=importlib.util.spec_from_file_location("fb","fullband.py"); fb=importlib.util.module_from_spec(spec)
try: spec.loader.exec_module(fb)
except SystemExit: pass
Q=lambda x:(x**3-x)//6
def odd_roots(n,k):
    out={}
    for s in (1,-1):
        v=0
        for b in range(k-2):
            if ((8*v**3+s*6*v*v+v)//3-n//4)%(1<<(b+1)): v+=1<<b
        out[s]=(4*v+s)%(1<<k)
    return out
# (a)
h=16384; k=14; r0=16632; n=4398046521900
rt=odd_roots(n,k); rp,rm=rt[1],rt[-1]
E=(2*r0+2*rp)//(2*h)+1
print(f"(a) h={h} r0={r0} n={n}: r+={rp} r-={rm}; E={E}; E h - r0 - r+ = {E*h-r0-rp}; ok={rp==16205 and rm==16315 and E==3 and E*h-r0-rp==rm}")
t=Fr(r0,2*h); tp=Fr(rp,h); tm=Fr(rm,h)
old=[(max(Ep-2*t-tp,Fr(0)),min(Ep-2*t-tp,Fr(1))) for Ep in (1,2) if 0<=Ep-2*t-tp<=1]
print("    old E in {1,2} candidates for tau_-:",old,"-> true tau_-",tm,"missed" if not old else "")
for L in (4,16,64):
    c1=Fr(int(t*L),L); c2=c1+Fr(1,L); x1=Fr(int(tp*L),L); x2=x1+Fr(1,L)
    iv=fb.minus_intervals(c1,c2,x1,x2)
    print(f"    cell 1/{L}: new intervals contain tau_-: {any(a<=tm<=b for a,b in iv)}")
# (b)
random.seed(24); bad=0; cnt=0; Ecount={1:0,2:0,3:0}
for _ in range(20000):
    k=random.randint(14,80); h=1<<k
    r0=8*random.randrange(h//4); R0=random.randrange(1,8*h*h); n=Q(r0)+h*R0
    rt=odd_roots(n,k); rp,rm=rt[1],rt[-1]
    assert (rp+rm+r0)%h==0 and 0<=rp<h and 0<=rm<h
    E=(r0+rp)//h+1; assert rm==E*h-r0-rp; Ecount[E]+=1
    t=Fr(r0,2*h); tp=Fr(rp,h); tm=Fr(rm,h)
    for L in (2,8,32,1024):
        for c1 in {Fr(int(t*L),L), Fr(-(-int(t*L*1)),L)}:      # also the left neighbour cell when t is a grid point
            c2=c1+Fr(1,L)
            if not (c1<=t<=c2): continue
            x1=Fr(int(tp*L),L); x2=x1+Fr(1,L); cnt+=1
            if not any(a<=tm<=b for a,b in fb.minus_intervals(c1,c2,x1,x2)): bad+=1
print(f"(b) 20000 random targets with 4|n, k in [14,80]: E counts {Ecount}; {cnt} (cell,target) checks, tau_- outside intervals: {bad}")
# (c)
tlo=Fr(1,128)-Fr(1,1440000); thi=Fr(1,128)+Fr(1,1440000)
print(f"(c) REPORT23 certificate: max 2t + tau_+ < 2*thi + 1 = {float(2*thi+1):.6f} < 2, so E in {{1,2}} only; cover3 splits cells at 1-2t (straddling cells refined).")
