"""REPORT24 §4: exact per-prime escape fraction e_p of the certified family under the menu
d in {1,3,9} U {p, 3p, 9p} (i <= 12, all rows, standard box + REPORT18 extension).
A subclass is (R0 mod p, r0 mod p, k mod lcm(18, ord_p 2)) inside the family (CRT: equidistributed, all reachable).
e_p = fraction of subclasses where every shot is non-integral, outside its window, or residue-dead.
By CRT the family fraction left by a menu using several primes (and d of the form 3^a p) is the product of the e_p.
Usage: eprime.py p1 p2 ..."""
import sys, math
ps=[int(x) for x in sys.argv[1:]]
sys.argv=[sys.argv[0],'12','4','0','1/100000','1/100000','1']
exec(open('dsplit.py').read().split('ks=subclasses()')[0].replace('SH=geom()','SH=[]'))
for p in ps:
    DS=[1,3,9,p,3*p,9*p]
    SH=geom()
    SHp=[sh for sh in SH if sh[0]%p==0]
    ordp=next(e for e in range(1,p) if pow(2,e,p)==1); per=math.lcm(18,ordp)
    ks=[kk for kk in range(KMIN,KMIN+per) if (kk-60)%18==0]
    M1=W*9; WW=M1*p
    esc=0; tot=0; edge=0
    for kk in ks:
        hh=pow(2,kk,WW*16)
        for a in range(p):
            R0=R0s%M1+M1*(((a-R0s)*pow(M1,-1,p))%p)
            for b in range(p):
                r0=r0s%M1+M1*(((b-r0s)*pow(M1,-1,p))%p)
                sts=[status(sh,R0,r0,hh,WW) for sh in SHp]
                tot+=1
                if 'pass' in sts: continue
                if 'edge' in sts: edge+=1
                else: esc+=1
    print(f"p={p}: shots with p|d: {len(SHp)} (in-box/ext {sum(1 for s in SHp if s[4]!='edge')}); subclasses {tot}; escape {esc} -> e_p = {esc}/{tot} = {esc/tot:.4f}; undecided {edge}",flush=True)
