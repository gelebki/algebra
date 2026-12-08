"""End-to-end soundness test of the cover on actual targets from ALL 480 REPORT22 residual classes (as verify3.py).
Usage: verify_all.py N seed kmin kmax"""
import sys, random, pickle
N=int(sys.argv[1]); seed=int(sys.argv[2]); kmin=int(sys.argv[3]); kmax=int(sys.argv[4])
sys.argv=[sys.argv[0],'8','4','6']
exec(open('cover3.py').read().split('if __name__=="__main__":')[0])
import exactcheck as X
H=pickle.load(open('tree_holes_all.pkl','rb'))
random.seed(seed)
def crit(ri,M): return X.crit344(M) if ri==I344 else ROWS[ri]['P'](M)
st=dict(targets=0,claims=0,claim_fail=0,nopass=0,size_bad=0,mod_bad=0,vieta_bad=0,classes=set())
while st['targets']<N:
    kk,R0c,r0c,m9,(tag,tb,ab)=random.choice(H)
    k=random.choice([x for x in range(kmin,kmax+1) if x%18==kk]); h=1<<k
    KK=kk; R0_9=R0c%9; r0_54=r0c%54; h_54=pow(2,kk+54,54); n9=(Q(r0_54)+h_54*R0_9)%9
    lo=2*tlo; hi=2*thi
    a0=int(lo*h)+1; a0+=(r0c-a0)%1728; cnt=(int(hi*h)-a0)//1728+1
    if cnt<=0: continue
    r0=a0+1728*random.randrange(cnt)
    if not (tlo<=Fr(r0,2*h)<=thi): continue
    mod=144*2**ab; R0cl=R0c+144*tb
    Rlo=nu_lo*h*h-Fr(Q(r0),h); Rhi=nu_hi*h*h-Fr(Q(r0),h)
    a=int(Rlo)+1; a+=(R0cl-a)%mod; c=(int(Rhi)-a)//mod+1
    if c<=0: continue
    R0=a+mod*random.randrange(c); n=Q(r0)+h*R0; st['targets']+=1; st['classes'].add((kk,R0c,r0c))
    rt=X.odd_roots(n,k); rp,rm=rt[1],rt[-1]; t=Fr(r0,2*h)
    Ep=1 if Fr(rp,h)<1-2*t else 2
    if rm!=Ep*h-r0-rp: st['vieta_bad']+=1
    claimed=0
    for s,rs in ((1,rp),(-1,rm)):
        tau=Fr(rs,h); aa=rs%2**(E+1); mu=((n-Q(rs))//h)%MODE; w=((3*aa*aa-1)//2)%MODE
        L=2**(maxI+maxdepth); ci=int(tau*L)
        for (i,ri,mp) in valid_shots(Fr(ci,L),Fr(ci+1,L)):
            g=h>>i; r=rs+mp*g; row=ROWS[ri]; C=sum(2*Q(x*g) for x in row['t'])
            Xv=n-C-Q(r); assert Xv%g==0; M=Xv//g
            if not (r>=0 and (0<M if ri==I344 else 0<=M) and M<=row['m']**3*g*g): st['size_bad']+=1
            if (2**i*mu+(-inv3*mp*w+inv3*row['B']))%MODE!=M%MODE: st['mod_bad']+=1
            if ri==I344:
                if i<2: continue
                p9=M9(i,r54(r%27))
                if p9!=M%9: st['mod_bad']+=1
                ok=(M%4 in (0,3)) and p9 not in (0,6)
            else: ok=(M%MODE) in row['G']
            if ok:
                claimed+=1; st['claims']+=1
                if not crit(ri,M): st['claim_fail']+=1
    if not claimed: st['nopass']+=1
st['classes']=len(st['classes']); print(f"k in [{kmin},{kmax}]:",st)
