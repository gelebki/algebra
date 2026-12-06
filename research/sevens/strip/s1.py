def Q(k): return (k**3-k)//6
n=233405463502471701453; D=2**20; k=3917530
r=n-Q(k); assert r%D==0; s=r//D; m=s+5-135*D*D
print('m',m, m==64602512927978, 0<=m<=64*D*D)
x,y,z=774219,3527176,47
print(4*x*x+5*y*y+6*z*z==m)
idx=[k,4*D+x,4*D-x,5*D+y,5*D-y,6*D+z,6*D-z]; print(idx, sum(Q(t) for t in idx)==n)
# safe residues and 25/24 count
def NotExc(N):
    if N==0: return False
    while N%4==0: N//=4
    return N%8!=7
safe={r for r in range(64) if r%16==10} | {16,24,40,48,56}
inv3=pow(3,-1,64)
for u in range(8):
    d=((1-12*u*u)*inv3)%64
    cnt=sum(1 for m0 in range(64) if any(((m0+j*d)%64) in safe for j in range(3)))
    print('u mod 8 =',u,'delta',d,'accepted',cnt)
