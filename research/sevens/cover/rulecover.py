"""Coverage of mask-failure residue combinations by the 27H/4 A111 rules (s in {13,14}, all roots)."""
import sys, signal, pickle, time
from fractions import Fraction as Fr
import mjoint2
from mjoint2 import solve, FAILS, av
from geo3 import roots_cells
from tree3 import root_state, tetmod
from masks2 import two_adic
from masks3 import three_mask
MOD=81; FULL=(1<<MOD)-1
def rule_mask(i,I,nn,aa):
    """residues rho (mod 81) of root i for which a 27H/4 rule applies (given Omega_i mod 4 = I mod 4)."""
    H=pow(2,aa,MOD); m=0
    for s in (13,14):
        if i==0 and (I-s)%4: continue
        if i>0 and (I-s)%2: continue
        for rho in range(MOD):
            if (tetmod((rho+s*H)%MOD,27)-nn)%27==0: m|=1<<rho
    return m
def bad_triples(B,target):
    cnt=0
    for b0 in range(MOD):
        if not (B[0]>>b0)&1: continue
        for b1 in range(MOD):
            if (B[1]>>b1)&1 and (B[2]>>((target-b0-b1)%MOD))&1: cnt+=1
    return cnt
cells=list(roots_cells(Fr(935),Fr(1873,2)))
for idx in map(int,sys.argv[1].split(',')):
    FAILS.clear()
    def h(s,f): raise KeyboardInterrupt
    signal.signal(signal.SIGALRM,h); signal.alarm(int(sys.argv[2]))
    try: solve(cells[idx],root_state())
    except KeyboardInterrupt: pass
    signal.alarm(0)
    boxes=FAILS[:int(sys.argv[3])]
    before=after=0; states_before=states_after=0
    for G,S in boxes:
        A=av(G,1); ok2=[c for c in A if two_adic(c,S,G['g'])[0]=='ok']
        for aa in range(54):
            Hm=pow(2,aa,MOD); target=(G['cs']*Hm)%MOD
            for nn in range(27):
                OK=[0,0,0]
                for c in ok2: OK[c[3]]|=three_mask(c,nn,aa,MOD)
                B=[FULL&~x for x in OK]
                nb=bad_triples(B,target)
                if nb==0: continue
                states_before+=1; before+=nb
                B2=[B[i]&~rule_mask(i,G['I'][i],nn,aa) for i in range(3)]
                na=bad_triples(B2,target); after+=na; states_after+=(na>0)
    print(f'cell {idx}: failure boxes {len(FAILS)} (analysed {len(boxes)}); bad (nn,aa) states {states_before} -> {states_after}; bad residue triples {before} -> {after}',flush=True)
