"""The two REPORT22 witnesses through the certificate: their actual odd roots, cell, and every shot the certificate
model calls passing, each re-checked exactly (index, size, criterion)."""
import sys
from fractions import Fraction as Fr
sys.argv=[sys.argv[0],'8','4','6']
exec(open('cover3.py').read().split('if __name__=="__main__":')[0])
import exactcheck as X
for k,n in ((37,2758407706096627177688322269486588),(55,49691055669250699218925284312361879173793585798652)):
    h=1<<k; rt=X.odd_roots(n,k); rp,rm=rt[1],rt[-1]
    r0=next(r for r in range(0,2*h,2) if (Q(r)-n)%h==0) if k<30 else None
    print(f"k={k}: n={n}\n  odd roots: r_+ = {rp} (tau_+ = {float(Fr(rp,h)):.6f}), r_- = {rm} (tau_- = {float(Fr(rm,h)):.6f})")
    for s,rs in ((1,rp),(-1,rm)):
        tau=Fr(rs,h); a=rs%2**(E+1); mu=((n-Q(rs))//h)%MODE; w=((3*a*a-1)//2)%MODE
        L=2**(maxI+maxdepth); ci=int(tau*L)
        for (i,ri,mp) in valid_shots(Fr(ci,L),Fr(ci+1,L)):
            g=h>>i; r=rs+mp*g; row=ROWS[ri]; M=(n-sum(2*Q(x*g) for x in row['t'])-Q(r))//g
            if ri==I344:
                if i<2: continue
                ok=(M%4 in (0,3)) and M9(i,r54(r%27)) not in (0,6); real=X.crit344(M)
            else: ok=(M%MODE) in row['G']; real=row['P'](M)
            if ok: print(f"   sign {s:+d} g=h/2^{i} row {row['t']} r={r}: M={M}, M/g^2={float(Fr(M,g*g)):.4f}, exact criterion {real}, index ok {r>=0}")
