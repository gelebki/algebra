"""End-to-end soundness test of cover3.py on ACTUAL subclass targets: for each target compute its true parameters
(tau_+-, a_+-, mu_+-, rho3), check the cover's model claims (tau_- relation, rho3 transfer, M mod 2^E, M mod 9, size
validity) against the exact quotients, and check that every shot the model calls 'passing' really works (exact
criterion, exact size and index bounds), and that at least one such shot exists.
Usage: verify3.py k N seed"""
import sys, random
sys.argv=[sys.argv[0],'8','4','6']+sys.argv[1:]
exec(open('cover3.py').read().split('if __name__=="__main__":')[0])
import exactcheck as X
k=int(sys.argv[4]); N=int(sys.argv[5]); random.seed(int(sys.argv[6])); h=1<<k
assert k%18==1
lo=Fr(1,64)-Fr(2,1440000); hi=Fr(1,64)+Fr(2,1440000)
a0=int(lo*h)+1; a0+=(88-a0)%1728; cnt=(int(hi*h)-a0)//1728+1
def crit(ri,M):
    return X.crit344(M) if ri==I344 else ROWS[ri]['P'](M)
stats=dict(targets=0,claims=0,claim_fail=0,nopass=0,size_bad=0,mod_bad=0,vieta_bad=0)
for _ in range(N):
    r0=a0+1728*random.randrange(cnt)
    if not (tlo<=Fr(r0,2*h)<=thi): continue
    Rlo=(nu_lo)*h*h-Fr(Q(r0),h); Rhi=(nu_hi)*h*h-Fr(Q(r0),h)
    a=int(Rlo)+1; a+=(150-a)%288; c=(int(Rhi)-a)//288+1
    R0=a+288*random.randrange(c); n=Q(r0)+h*R0; stats['targets']+=1
    rt=X.odd_roots(n,k); rp,rm=rt[1],rt[-1]; tp=Fr(rp,h); t=Fr(r0,2*h)
    Ep=1 if tp<1-2*t else 2
    if rm!=Ep*h-r0-rp: stats['vieta_bad']+=1
    claimed=[]
    for s,rs in ((1,rp),(-1,rm)):
        tau=Fr(rs,h); a=rs%2**(E+1); mu=((n-Q(rs))//h)%MODE; w=((3*a*a-1)//2)%MODE
        L=2**(maxI+maxdepth); cidx=int(tau*L); t1=Fr(cidx,L); t2=Fr(cidx+1,L)
        for (i,ri,mp) in valid_shots(t1,t2):
            g=h>>i; r=rs+mp*g; row=ROWS[ri]; C=sum(2*Q(x*g) for x in row['t'])
            X_=n-C-Q(r); assert X_%g==0; M=X_//g
            if not (r>=0 and (0<M if ri==I344 else 0<=M) and M<=row['m']**3*g*g): stats['size_bad']+=1
            cmod=(-inv3*mp*w+inv3*row['B'])%MODE
            if (2**i*mu+cmod)%MODE!=M%MODE: stats['mod_bad']+=1
            if ri==I344:
                if i<2: continue
                if M9(i,r54(r%27))!=M%9: stats['mod_bad']+=1
                ok=(M%4 in (0,3)) and M9(i,r54(r%27)) not in (0,6)
            else: ok=(M%MODE) in row['G']
            if ok:
                claimed.append(1); stats['claims']+=1
                if not crit(ri,M): stats['claim_fail']+=1
    if not claimed: stats['nopass']+=1
print(f"k={k}:",stats)
