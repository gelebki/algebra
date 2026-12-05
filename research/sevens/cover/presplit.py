"""joint3 with the first D levels forced to canonical geometry bisections."""
import sys, time, pickle, signal
from fractions import Fraction as Fr
import geo3, joint3
from joint3 import STAT, FAILS
from joint import gsplit
from tree3 import root_state
sys.setrecursionlimit(100000)
geo3.ALLOWED[0]=[(e,f) for f in (0,1) for e in range(5)]
def psolve(G,S,D):
    if D==0: return joint3.solve(G,S)
    kids=gsplit(G)
    return ('g',[psolve(K,S,D-1) for K in kids])
if __name__=='__main__':
    cells=list(geo3.roots_cells(Fr(sys.argv[1]),Fr(sys.argv[2])))
    D=int(sys.argv[3])
    out=[]
    for idx in map(int,sys.argv[4].split(',')):
        n0=STAT['nodes']; f0=STAT['fail']; t0=time.time()
        t=psolve(cells[idx],root_state(),D)
        print(idx,'D',D,'nodes',STAT['nodes']-n0,'fails',STAT['fail']-f0,round(time.time()-t0,1),flush=True)
        out.append((idx,t))
    if len(sys.argv)>5: pickle.dump((out,[]),open(sys.argv[5],'wb'))
