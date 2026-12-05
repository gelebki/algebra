"""joint tree, lookahead over discrete vars AND the geometry split."""
import sys, time
from fractions import Fraction as Fr
from collections import Counter
import tree3
from tree3 import status, dsplit, root_state
from joint import av, gsplit
from joint2 import evalnode, leafy
def choose(G,S):
    k,c,needs=evalnode(G,S)
    if k!='open': return (k,c)
    opts=[]
    for v,cnt in needs.most_common(6):
        kids=dsplit(S,v)
        opts.append(((sum(1 for K in kids if leafy(G,K))/len(kids), cnt/len(kids)),('d',v)))
    gk=gsplit(G)
    if gk is not None:
        opts.append(((sum(1 for K in gk if leafy(K,S))/len(gk), -1),('g',None)))
    if not opts: return ('fail',None)
    return max(opts,key=lambda o:o[0])[1]
STAT={'nodes':0,'leaves':0,'fail':0}; FAILS=[]
def solve(G,S,depth=0):
    STAT['nodes']+=1
    kind,x=choose(G,S)
    if kind=='empty': return ('empty',)
    if kind=='ok': STAT['leaves']+=1; return ('leaf',(x[0],x[1],x[2],x[3],x[4],x[5][0],x[6],x[7]))
    if kind=='d': return ('d',x,[solve(G,K,depth+1) for K in dsplit(S,x)])
    if kind=='g':
        kids=gsplit(G)
        if kids is not None and depth<=120: return ('g',[solve(K,S,depth+1) for K in kids])
    STAT['fail']+=1; FAILS.append((G,S)); return ('fail',G,S)
if __name__=='__main__':
    import signal
    from geo3 import roots_cells
    cells=list(roots_cells(Fr(sys.argv[1]),Fr(sys.argv[2])))
    def h(s,f): print('TIMEOUT',STAT); raise SystemExit
    signal.signal(signal.SIGALRM,h); signal.alarm(int(sys.argv[4]))
    t0=time.time()
    for idx in map(int,sys.argv[3].split(',')):
        b=dict(STAT); solve(cells[idx],root_state())
        print(idx,{k:STAT[k]-b[k] for k in STAT},round(time.time()-t0,1),flush=True)
