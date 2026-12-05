import random, pickle, sys
from fractions import Fraction as Fr
from fastroots import roots_from_s
from menu import Q
from validate3 import point
from check3 import cands as depth0
from cert2 import with_depth
G,S=pickle.load(open('fails1853.pkl','rb'))[0]
a=40; H=2**a; K=a+5+30; rng=random.Random(3)
(f0a,f0b),(fpa,fpb)=G['f']; I0,Ip,Im=G['I']; T1,T2=G['T']
found=[]; cnt={'fp':0,'digits':0,'state':0}
for it in range(150000):
    lam0=(int((f0a+(f0b-f0a)*Fr(rng.random()))*H)>>11)<<11          # omega0 = 0 mod 2^11
    s_lo=lam0//2+(I0%2)*(H//2)
    _,wp,_=roots_from_s(s_lo,a+2)
    if not (fpa<=Fr(wp%H,H)<=fpb): continue
    cnt['fp']+=1
    for _ in range(3000):
        hi=(rng.randrange(2**(K-a-13))<<13)|(1<<5)|I0      # Z0 = 1 mod 2^8 : bits 5..12 of Omega0 = 00000001
        w0=(lam0+H*hi)%2**K
        _,wp2,wm2=roots_from_s(w0//2,K)
        if (wp2>>a)%32==Ip and ((wp2>>(a+5))%32)==19 and (wm2>>a)%32==Im: break
    else: continue
    cnt['digits']+=1
    t=float(T1)+(float(T2)-float(T1))*rng.random()
    base=Q(w0)%(2**(K-2)); n0=int(Fr(t)*H**3); n=n0-((n0-base)%(2**(K-2)))
    Gp,Sp,ws=point(n,a)
    okstate=(Gp['I']==G['I'] and Gp['g']==G['g'] and Gp['cs']==G['cs'] and n%1024==0
             and Sp['Z'][0][0]%256==1 and Sp['Z'][1][0]%32==19)
    if not okstate:
        if cnt['digits']<4: print('state mismatch',Gp['I'],Gp['g'],Gp['cs'],n%1024,Sp['Z'][0][0]%256,Sp['Z'][1][0]%32)
        continue
    cnt['state']+=1
    c0=depth0(n,H)
    c1=[x for x in with_depth(n,H,1,detail=True,lemmas=('A','B','L122a','L112','F236')) if x['ok']]
    print('n',n,'tau',float(Fr(n,H**3)),'depth-0 certs',len(c0),'depth-1 certs',len(c1),
          'e.g.',[(x['j'],x['F'],x['branch'],x['rules'][0]) for x in c0[:2]],[(x['h']/H,x['F']) for x in c1[:2]],flush=True)
    found.append(n)
    if len(found)>=4: break
print('realized',len(found),cnt)
