"""Search with residue-mask leaves: splits only on 2-adic data (Z bits, ell) and geometry."""
import sys, time, signal
from fractions import Fraction as Fr
from collections import Counter
import geo3, joint
from geo3 import roots_cells
from joint import gsplit
from tree3 import status, dsplit, root_state
from masks import three_adic_state
from masks2 import mask_leaf
BASE=[(e,f) for f in (0,1) for e in range(5)]
geo3.ALLOWED[0]=BASE
AVC={}
def av(G):
    key=(G['T'],G['f'],G['g'],G['cs'],G['I'])
    if key not in AVC: AVC[key]=geo3.avail3(G)
    return AVC[key]
def is3dep(c): return c[1]>=1 or c[5][0] in ('B111','F236')
STAT={'nodes':0,'leaf':0,'mask':0,'fail':0,'masktests':0}
FAILS=[]
def node_info(G,S):
    A=av(G)
    if A is None: return 'empty',None,None
    needs=Counter()
    dummy=three_adic_state(S,0,0,0,0,G['cs'])
    for c in A:
        if not is3dep(c):
            st=status(c,S,G['g'],G['cs'])
            if st[0]=='ok': return 'ok',c,None
        else:
            st=status(c,dummy,G['g'],G['cs'])
        if st[0]=='need':
            v=st[1]
            if isinstance(v,tuple) and v[0]=='Z' and v[1]==2: v=('Z',0 if S['Z'][0][1]<=S['Z'][1][1] else 1)
            if v=='ell' or (isinstance(v,tuple) and v[0]=='Z'): needs[v]+=1
    return 'open',A,needs
def solve(G,S,depth=0):
    STAT['nodes']+=1
    k,x,needs=node_info(G,S)
    if k=='empty': return ('empty',)
    if k=='ok': STAT['leaf']+=1; return ('leaf',x)
    STAT['masktests']+=1
    bad=mask_leaf(x,S,G['g'],G['cs'])
    if bad is None: STAT['mask']+=1; return ('mask',)
    if needs:
        v=needs.most_common(1)[0][0]
        if not (v=='ell' and S['ell'][1]>=10) and not (isinstance(v,tuple) and S['Z'][v[1]][1]>=8):
            return ('d',v,[solve(G,K,depth+1) for K in dsplit(S,v)])
    kids=gsplit(G)
    if kids is None or depth>80:
        STAT['fail']+=1; FAILS.append((G,S,bad)); return ('fail',G,S,bad)
    return ('g',[solve(K,S,depth+1) for K in kids])
def size(t):
    if t[0]=='d': return 1+sum(size(c) for c in t[2])
    if t[0]=='g': return 1+sum(size(c) for c in t[1])
    return 1
if __name__=='__main__':
    cells=list(roots_cells(Fr(935),Fr(1873,2)))
    def h(s,f): raise KeyboardInterrupt
    signal.signal(signal.SIGALRM,h)
    for idx in map(int,sys.argv[1].split(',')):
        b=dict(STAT); t0=time.process_time(); signal.alarm(int(sys.argv[2]))
        try:
            t=solve(cells[idx],root_state()); signal.alarm(0); res='done'
        except KeyboardInterrupt: res='TIMEOUT'
        d={k:STAT[k]-b[k] for k in STAT}
        print(idx,res,d,'cpu',round(time.process_time()-t0,1),flush=True)
        if FAILS: print('  first fail',FAILS[0][2]); FAILS.clear()
