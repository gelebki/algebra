"""Coverage of the 100%-interval (strips q=310,311 i.e. n in [8160 D^3, 8192 D^3), n = 1 mod 4 <=> t = 1 mod 4)
under the checked rule menu: per (q, tau), covered fraction of (a = t mod 1024 with a%4==1, b = S mod 1024)."""
import numpy as np
from export import box_witnesses, covered
tot=0; den=0
for q in (310,311):
    for tau in range(16):
        ws=box_witnesses(q,tau)
        c=0
        for a in range(1,1024,4):
            c+=int(covered(ws,a).sum())
        tot+=c; den+=256*1024
        print(q,tau,len(ws),round(c/(256*1024),4))
print('interval coverage',tot/den, 'uncovered pairs',den-tot,'of',den)
