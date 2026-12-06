"""Stage 1: count n in [189D^3, 207D^3-5D] for which some selected even k gives s=(n-Q(k))/D satisfying six_class122."""
import sys
def Q(k): return (k*k*k-k)//6
def exc(N):
    if N==0: return False
    while N%4==0: N//=4
    return N%8==7
def ok122(s,D):
    if s%3!=1 or 153*D*D>s+5: return False
    m=(s+5)//3-51*D*D
    return ((m%4 in (0,3)) and not exc(m) and s+5<=234*D*D) or (m%24==2 and s+5<=207*D*D)
def counts(D):
    lo=189*D**3; hi=207*D**3-5*D
    by6={}; byall={}
    for t in range(D): by6.setdefault(Q(6*t)%D,[]).append(6*t)
    for k in range(0,6*D,2): byall.setdefault(Q(k)%D,[]).append(k)
    c6=call=0
    for n in range(lo,hi+1):
        def good(ks): return any(Q(k)<=n and ok122((n-Q(k))//D,D) for k in ks)
        if good(by6.get(n%D,[])): c6+=1
        if good(byall.get(n%D,[])): call+=1
    return hi-lo+1,c6,call
if __name__=='__main__':
    for D in map(int,sys.argv[1:]): print(D,*counts(D),flush=True)
