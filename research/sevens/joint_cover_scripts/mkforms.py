# Write a form list file for mcx: all T/S forms obtained from d*Kim (any d), gamma <= G.
# usage: mkforms.py G smooth(0/1) out
import sys, itertools
from kim import KIM
from common import *
from forms import classify, parity_forced, smooth23
G=float(sys.argv[1]); sm=int(sys.argv[2]); out=sys.argv[3]
res={}
for t in KIM:
    d=1
    while True:
        cs=[d*c for c in t]
        if min(cs)**3/24>G: break
        if (not sm) or all(smooth23(c) for c in cs):
            f=classify(cs)
            if f and parity_forced(f) and gamma(f)<=G: res.setdefault(f,(t,d))
            g=tuple(sorted(('S',c) for c in cs))
            if gamma(g)<=G: res.setdefault(g,(t,d))
        d+=1
L=sorted(res,key=gamma)
with open(out,'w') as o:
    for f in L: o.write(" ".join("%d %d"%(1 if t=='T' else 0,k) for t,k in f)+"\n")
print(len(L),"forms ->",out)
