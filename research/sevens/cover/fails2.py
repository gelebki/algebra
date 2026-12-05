"""Failure states of cell 1853 with depth-2 centres in the extended tier: residue families that survive."""
import sys, signal, pickle
from fractions import Fraction as Fr
from collections import Counter
from mjoint2 import solve, FAILS, av
from geo3 import roots_cells
from tree3 import root_state
from masks2 import two_adic
from masks3 import three_mask
MOD=81; FULL=(1<<MOD)-1
cells=list(roots_cells(Fr(935),Fr(1873,2)))
idx=int(sys.argv[1]); FAILS.clear()
def h(s,f): raise KeyboardInterrupt
signal.signal(signal.SIGALRM,h); signal.alarm(int(sys.argv[2]))
try: solve(cells[idx],root_state())
except KeyboardInterrupt: pass
signal.alarm(0)
boxes=FAILS[:int(sys.argv[3])]
AA=Counter(); NN=Counter(); I0=Counter(); TR=Counter(); first=None; nstates=0
for G,S in boxes:
    A=av(G,1); ok2=[c for c in A if two_adic(c,S,G['g'])[0]=='ok']
    I0[tuple(G['I'])]+=1
    for aa in range(54):
        target=(G['cs']*pow(2,aa,MOD))%MOD
        for nn in range(27):
            OK=[0,0,0]
            for c in ok2: OK[c[3]]|=three_mask(c,nn,aa,MOD)
            B=[FULL&~x for x in OK]
            for b0 in range(MOD):
                if not (B[0]>>b0)&1: continue
                for b1 in range(MOD):
                    b2=(target-b0-b1)%MOD
                    if (B[1]>>b1)&1 and (B[2]>>b2)&1:
                        nstates+=1; AA[aa]+=1; NN[nn]+=1; TR[(b0%27,b1%27,b2%27)]+=1
                        if first is None: first=(G,S,aa,nn,(b0,b1,b2),len(A),len(ok2))
print('boxes',len(FAILS),'analysed',len(boxes),'bad (box,aa,nn,triple)',nstates)
print('I',dict(I0)); print('aa mod 54',sorted(AA.items())); print('nn mod 27',sorted(NN.items()))
print('distinct triples mod 27',len(TR),TR.most_common(8))
G,S,aa,nn,tr,nA,nok=first
print('FIRST: I',G['I'],'g',G['g'],'cs',G['cs'],'f',[ (float(x[0]),float(x[1])) for x in G.get('f',[])] if 'f' in G else '', 'aa',aa,'nn',nn,'triple',tr,'cands',nA,'2adic ok',nok)
print('S',{k:v for k,v in S.items() if k in ('Z','ell','rho')})
pickle.dump(boxes,open(f'fails2_{idx}.pkl','wb'))
