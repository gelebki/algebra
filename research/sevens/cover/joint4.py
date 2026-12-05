"""joint3 with geometry-preference: take the geometry split if its lookahead score >= best - BIAS."""
import joint3
from joint3 import *
from joint2 import evalnode, leafy
from joint import gsplit
from tree3 import dsplit
BIAS=[0.25]
def choose(G,S):
    k,c,needs=evalnode(G,S)
    if k!='open': return (k,c)
    opts=[]
    for v,cnt in needs.most_common(6):
        kids=dsplit(S,v)
        opts.append(((sum(1 for K in kids if leafy(G,K))/len(kids), cnt/len(kids)),('d',v)))
    gk=gsplit(G)
    gopt=None
    if gk is not None:
        gs=sum(1 for K in gk if leafy(K,S))/len(gk)
        gopt=((gs,-1),('g',None))
    if not opts and gopt is None: return ('fail',None)
    if gopt is None: return max(opts,key=lambda o:o[0])[1]
    if not opts: return gopt[1]
    best=max(opts,key=lambda o:o[0])
    if gopt[0][0]>=best[0][0]-BIAS[0]: return gopt[1]
    return best[1]
joint3.choose=choose
