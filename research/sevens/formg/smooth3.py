"""All 3-smooth physical scales H = 2^a 3^b (b <= BMAX, a >= AMIN) with a usable window, every raw frame, exact mode."""
import sys
from rules2 import load_raw, witnesses, icbrt
raw=load_raw()
hi=max(sum(x**3 for x in r['c'])/3+r['cmin']**3 for r in raw)
BMAX=int(sys.argv[2]); AMIN=int(sys.argv[3])
for n in map(int,sys.argv[4:]):
    Hmin=icbrt(int(n/hi)); Hmax=icbrt(n)+1
    Hs=sorted(2**a*3**b for b in range(BMAX+1) for a in range(AMIN,200) if Hmin<=2**a*3**b<=Hmax)
    hits=[]
    for H in Hs:
        w=witnesses(n,H,raw,'exact')
        if w:
            a=0
            while H%2**(a+1)==0: a+=1
            hits.append((a,H//2**a,w[0][1]))
    print('n =',n,': 3-smooth scales tested',len(Hs),'; certifying scales (2-exp, 3-part, frame):',hits[:6],flush=True)
