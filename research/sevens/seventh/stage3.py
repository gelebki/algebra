"""Doubled residues: for u with h=2, the discarded index j2 shares Q mod 3 with j1, so both qualify on the same
progression of n; m2 = m1 - Delta with Delta = (Q(k_j2)-Q(k_j1))/(3D).  Can 'j1 rejected => j2 accepted' hold?"""
import collections
def Q(k): return (k**3-k)//6
def exc(N):
    if N==0: return False
    while N%4==0: N//=4
    return N%8==7
def acc(m): return m%24==2 or (m%4 in (0,3) and not exc(m))
for i in (6,7,8,9):
    D=2**i; deltas=collections.Counter()
    for u in range(D):
        Qs=[Q(2*(u+j*D)) for j in range(3)]
        for a in range(3):
            for b in range(a+1,3):
                if Qs[a]%3==Qs[b]%3:
                    d=(Qs[b]-Qs[a])//(3*D); assert (Qs[b]-Qs[a])%(3*D)==0
                    deltas[d%24]+=1
    # best possible union density over m for each Delta mod 24 (2-adic part beyond mod 8 ignored)
    res={}
    for d24 in deltas:
        both_rej=sum(1 for m in range(24*256) if not acc(m) and not acc(m-d24+24*256*4)) / (24*256)
        res[d24]=round(1-both_rej,4)
    print(f'i={i}: Delta mod 24 distribution {dict(deltas)}; union acceptance density by Delta: {res}')
# explicit failure: D=64, first n in a doubled class where all three indices fail
D=64; lo=189*D**3; hi=207*D**3-5*D
T={}
for u in range(D): T[Q(2*u)%D]=u
for n in range(lo,hi+1):
    u=T[n%D]; ks=[2*(u+j*D) for j in range(3)]
    q=[(k,(n-Q(k))//D) for k in ks if (n-Q(k))%D==0 and Q(k)<=n]
    qual=[(k,s) for k,s in q if s%3==1]
    if len(qual)==2 and not any(acc((s+5)//3-51*D*D) for k,s in qual):
        print('doubled class, both indices fail: n =',n,[(k,s%3,((s+5)//3-51*D*D)%24, exc((s+5)//3-51*D*D)) for k,s in qual]); break
