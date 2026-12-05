"""Residue-mask leaves (base menu: centres 2^e 3^f H, f<=1; 3-adic modulus 27).

At a node (G, S) with 2-adic data S (Z bits, ell) and NO 3-adic data, a mask leaf asserts:
  for every global (n mod 9, a mod 18):  cs*H  notin  B_0 + B_+ + B_-  (mod 27),
  B_i = { rho in Z/27 : no candidate of root i is certified (window-certain on G and status 'ok') }.
Soundness: the actual residues rho_i = (omega_i mod H) mod 27 satisfy rho_0+rho_++rho_- = cs*H (mod 27)
(from lambda_0+lambda_++lambda_- = cs*H exactly), so at least one rho_i lies outside B_i, i.e. some
candidate of that root is certified for the actual state.
Candidate status is evaluated with tree3.status on a fully specified 3-adic state (validated code)."""
from tree3 import status
MOD=27
def three_adic_state(S,i,rho,nn,aa,cs):
    """S with 3-adic data making root i's residue equal rho (mod 27)."""
    Hm=pow(2,aa,MOD)
    if i==0: r=((rho,3),(0,3))
    elif i==1: r=((0,3),(rho,3))
    else: r=((0,3),((cs*Hm-rho)%MOD,3))     # rho_- = cs*H - rho_0 - rho_+
    return dict(S,rho=r,nn=(nn,2),aa=(aa,2))
def masks(cands,S,g,cs,nn,aa):
    """returns (B_0,B_1,B_2) as sets, and a witness table good[i][rho] = candidate."""
    B=[set(range(MOD)) for _ in range(3)]; W=[{} for _ in range(3)]
    for c in cands:
        i=c[3]
        for rho in list(B[i]):
            st=status(c,three_adic_state(S,i,rho,nn,aa,cs),g,cs)
            if st[0]=='ok': B[i].discard(rho); W[i][rho]=c
    return B,W
def sumset_hits(B,target):
    """triples (b0,b1,b2) in B with b0+b1+b2 = target mod 27 (first one or None)."""
    for b0 in B[0]:
        for b1 in B[1]:
            b2=(target-b0-b1)%MOD
            if b2 in B[2]: return (b0,b1,b2)
    return None
def mask_leaf(cands,S,g,cs):
    """None if every (nn,aa) passes the sumset test; else a failing (nn,aa,triple)."""
    for aa in range(18):
        Hm=pow(2,aa,MOD)
        for nn in range(9):
            B,_=masks(cands,S,g,cs,nn,aa)
            bad=sumset_hits(B,(cs*Hm)%MOD)
            if bad is not None: return (nn,aa,bad,[len(b) for b in B])
    return None
