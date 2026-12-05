"""Regression for six_rule_v12 / six_rule_v16 at D=32: counts, n=D*s mod 5, and six indices rebuilt
from an x^2+y^2+5z^2 representation by the same transformations as the Lean proofs."""
from math import isqrt
def Q(x): return (x**3-x)//6
def exc(N):
    while N and N%4==0: N//=4
    return N%8==7
def Grep(m):
    for z in range(isqrt(m//5)+1):
        r=m-5*z*z
        for x in range(isqrt(r)+1):
            y2=r-x*x; y=isqrt(y2)
            if y*y==y2: return x,y,z
def six(D,v,s,X,Y,Z):
    h=5*D; u=D*v//4; X,Y,Z=abs(X),abs(Y),abs(Z)
    assert X<=h+u and Y<=h and Z<=h-u
    idx=[h+u+X,h+u-X,h+Y,h-Y,h-u+Z,h-u-Z]; assert sum(map(Q,idx))==D*s, (D,v,s)
    return idx
D=32
R12=[s for s in range(215*D*D-5,223*D*D-5+1) if (s+5-215*D*D)%8==7]
R16=[s for s in range(285*D*D-5,286*D*D-5+1) if (s+5-285*D*D)%3==0 and not exc(5*(s+5-285*D*D))]
for name,R in (('v12',R12),('v16',R16)):
    print(name,'count',len(R),'n=D*s with n%5 in {2,3}:',sum(1 for s in R if (D*s)%5 in (2,3)))
ex=[]
for s in R12:
    m=s+5-215*D*D; x,y,z=Grep(m)
    if (x-y)%4: y=-y
    X,Y,Z=(x-y)//4,z,(x+y)//2; assert 8*X*X+5*Y*Y+2*Z*Z==m
    idx=six(D,12,s,X,Y,Z)
    if len(ex)<2 and (D*s)%5 in (2,3): ex.append(('v12',s,(D*s)%5,(x,y,z),idx))
for s in R16:
    m=s+5-285*D*D; x,y,z=Grep(m)
    if x%3: x,y=y,x
    assert x%3==0
    X,Y,Z=x//3,z,y; assert 9*X*X+5*Y*Y+Z*Z==m
    idx=six(D,16,s,X,Y,Z)
    if len(ex)<4 and (D*s)%5 in (2,3): ex.append(('v16',s,(D*s)%5,(x,y,z),idx))
print('all six-index reconstructions verified: v12',len(R12),'v16',len(R16))
for e in ex: print(e)
