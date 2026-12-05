"""Exact realization of the first cell-1853 failure state surviving depth-2 centres:
I=(25,14,23), g=cs=2, Z0=1 mod 2^8, Z+=19 mod 32, n=0 mod 2^10, a=5 mod 54, n=1 mod 27, (rho0,rho+)=(64,61) mod 81."""
import random, pickle, sys
from fractions import Fraction as Fr
from fastroots import roots_from_s
from menu import Q
from validate3 import point, exact
import geo3, tree3
geo3.ALLOWED[0]=list(tree3.CENTRES)+tree3.DEPTH2
from tree3 import status
G,S=pickle.load(open('fails2_1853.pkl','rb'))[0]
a=int(sys.argv[1]); assert a%54==5; H=2**a; K=a+5+30; rng=random.Random(int(sys.argv[2]))
(f0a,f0b),(fpa,fpb)=G['f']; I0,Ip,Im=G['I']; T1,T2=G['T']
R0,RP=64,61
step=2**11*81; off=(R0*pow(2**11,-1,81))%81*2**11       # lambda0 = 0 mod 2^11, = R0 mod 81
cnt={'fp':0,'digits':0,'rho+':0,'state':0}; found=[]
for it in range(400000):
    x=int((f0a+(f0b-f0a)*Fr(rng.random()))*H); lam0=x-((x-off)%step)
    if not (f0a<=Fr(lam0,H)<=f0b): continue
    _,wp,_=roots_from_s(lam0//2+(I0%2)*(H//2),a+2)
    if not (fpa<=Fr(wp%H,H)<=fpb): continue
    cnt['fp']+=1
    for _ in range(3000):
        hi=(rng.randrange(2**(K-a-13))<<13)|(1<<5)|I0
        w0=(lam0+H*hi)%2**K
        _,wp2,wm2=roots_from_s(w0//2,K)
        if (wp2>>a)%32==Ip and ((wp2>>(a+5))%32)==19 and (wm2>>a)%32==Im: break
    else: continue
    cnt['digits']+=1
    if (wp2%H)%81!=RP: continue
    cnt['rho+']+=1
    t=Fr(T1)+(Fr(T2)-Fr(T1))*Fr(rng.random()); M=2**(K-2)*27
    base=Q(w0)%2**(K-2); r=(base+2**(K-2)*((1-base)*pow(2**(K-2),-1,27)%27))%M
    n0=int(t*H**3); n=n0-((n0-r)%M)
    Gp,Sp,ws=point(n,a)
    st=(Gp['I'],Gp['g'],Gp['cs'],n%1024,Sp['Z'][0][0]%256,Sp['Z'][1][0]%32,n%27,Sp['rho'][0][0],Sp['rho'][1][0])
    if st!=(G['I'],G['g'],G['cs'],0,1,19,1,R0,RP): print('mismatch',st); continue
    cnt['state']+=1
    av=geo3.avail3(Gp)
    certs=[c for c in av if status(c,Sp,Gp['g'],Gp['cs'])[0]=='ok']
    ex=[c for c in av if exact(n,a,c,ws)]
    print('n',n,'a',a,'tau',float(Fr(n,H**3)),'cands',len(av),'model-ok',len(certs),'exact-ok',len(ex),
          [(c[0],c[1],c[2],c[3],c[4],c[5][0]) for c in ex[:4]],flush=True)
    found.append((n,ex))
    if len(found)>=3: break
print('realized',len(found),cnt)
