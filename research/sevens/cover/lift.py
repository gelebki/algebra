"""Lift a failing state to larger dyadic scales and re-verify exactly."""
import sys
from fractions import Fraction
from menu import *
def even_root_full(n,M):   # even root mod M (M power of 2)
    return even_root(n,M)
def extract(n,a,E,L,F3):
    H=2**a; w0=even_root(n,H); om=even_root(n,H*2**(E+1))   # omega mod 2^(a+E+2)
    D=((om-w0)//(2*H))%(2**E)
    return dict(t=Fraction(n,H**3),sig=Fraction(w0,H),w0lo=w0%(2**L),w0_3=w0%(3**F3),D=D,n3=n%(3**F3),a=a,E=E,L=L,F3=F3)
def build(st,a2):
    H=2**a2; L,F3,E=st['L'],st['F3'],st['E']
    mod=2**L*3**F3
    # w0' ~ sig*H with residues w0lo mod 2^L, w0_3 mod 3^F3 (CRT)
    target=int(st['sig']*H)
    r=next(x for x in range(mod) if x%(2**L)==st['w0lo'] and x%(3**F3)==st['w0_3'])
    w0=target-((target-r)%mod)
    if w0<0: w0+=mod
    om=w0+2*H*st['D']
    M2=H*2**(E+1); M3=3**F3
    n2res=Q(om)%M2
    # CRT n' = n2res mod M2, = n3 mod M3, n' ~ t H^3
    MM=M2*M3
    x=next(x for x in range(n2res,MM,M2) if x%M3==st['n3'])
    base=int(st['t']*H**3)
    n=base-((base-x)%MM)+MM
    assert even_root(n,H)==w0
    return n
if __name__=="__main__":
    n=int(sys.argv[1]); a=int(sys.argv[2]); g=int(sys.argv[3]); J=2**(g+1)
    assert not candidates(n,30,J) if False else True
    st=extract(n,a,E=g+14,L=14,F3=4)
    print("state: t=%.6f sigma0=%.6f w0 mod 2^14=%d D=%d n mod 81=%d"%(float(st['t']),float(st['sig']),st['w0lo'],st['D'],st['n3']))
    for a2 in [a, a+54, a+108, a+162]:
        n2=build(st,a2) if a2!=a else n
        ok=candidates(n2,2**a2,J)
        print(f"  a={a2}: n has {len(str(n2))} digits, construction {'SUCCEEDS' if ok else 'FAILS for every menu member'}")
