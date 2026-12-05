import pickle, sys
from fractions import Fraction as Fr
import replay
from menu import roots2
cells=replay.all_cells(Fr(935),Fr(1873,2))
trees=pickle.load(open('cert_935_9365.pkl','rb'))
aff=0; broken=0; tot=0
orig=replay.residues_ok
def fixed_ok(G,S,e,f,F,i,k,rule):
    # same as replay.residues_ok but with even-root U precision reduced by one bit
    if i!=0: return orig(G,S,e,f,F,i,k,rule)
    (z0,n0),_=S['Z']
    # emulate by temporarily reducing known Z0 bits? not equivalent; recompute directly
    g=G['g']; I=G['I'][0]; d=1; ed=e+d
    Ival=I>>ed; sh=5-ed; nz=n0
    ell,L=S['ell']
    if L<3: return False
    R=roots2(ell,L); cand=[x for x in R if x%2==0]
    s=min(sh+nz, L+1, 12)          # corrected: U/2 known mod 2^(sh+nz)
    if s<1: return False
    Sc=sum(F); M=2**s
    for om in cand:
        Uh=(k-Ival-2**sh*z0)          # U/2
        X=Uh*(3*om*om-1)
        num=(3**f*Sc-X)%M
        m=(num*pow(3**(f+1),-1,M))%M
        if rule in ('A112','L112'):
            if not replay.good112(m,s): return False
            if rule=='L112' and m%2: return False
        else:
            if not replay.good3(m,s): return False
            if rule=='L122a' and (s<2 or m%4 not in (0,3)): return False
    # 3-adic part unchanged: reuse original for that (call orig and AND)
    return orig(G,S,e,f,F,i,k,rule)
bad=[]
def walk(t,G,S):
    global tot,aff
    k=t[0]
    if k=='leaf':
        e,f,F,i,kk,rule,I,beta=t[1]; tot+=1
        if i==0:
            if not fixed_ok(G,S,e,f,F,i,kk,rule): bad.append((G,S,t[1]))
        return
    if k=='d':
        for K,c in zip(replay.refine(S,t[1]),t[2]): walk(c,G,K)
    elif k=='g':
        for K,c in zip(replay.bisect(G),t[1]): walk(c,K,S)
for idx,G in enumerate(cells): walk(trees[idx],G,replay.root_state())
print('leaves',tot,'even-root leaves failing corrected precision:',len(bad))
pickle.dump(bad[:1000],open('bugleaves.pkl','wb'))
