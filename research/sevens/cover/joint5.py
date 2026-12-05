"""joint3 with 3-adic splits deferred: choose among geometry and 2-adic splits first (lookahead), 3-adic only if
no other option gives any immediate leaf."""
import joint3
from joint2 import evalnode, leafy
from joint import gsplit, is3
from tree3 import dsplit
def choose(G,S):
    k,c,needs=evalnode(G,S)
    if k!='open': return (k,c)
    o2=[]; o3=[]
    for v,cnt in needs.most_common(8):
        kids=dsplit(S,v)
        sc=(sum(1 for K in kids if leafy(G,K))/len(kids), cnt/len(kids))
        (o3 if is3(v) else o2).append((sc,('d',v)))
    gk=gsplit(G)
    if gk is not None:
        o2.append(((sum(1 for K in gk if leafy(K,S))/len(gk),-1),('g',None)))
    good2=[o for o in o2 if o[0][0]>0]
    if good2: return max(good2,key=lambda o:o[0])[1]
    if o3: return max(o3,key=lambda o:o[0])[1]
    if o2: return max(o2,key=lambda o:o[0])[1]
    return ('fail',None)
joint3.choose=choose
