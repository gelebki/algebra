"""Rows of the template table and their PROVED representation criteria (all via Legendre's three-square theorem
plus elementary changes of variables; see REPORT17 §1).  Q3(M): M is a sum of three squares <=> M != 4^s(8t+7)."""
def v2(x):
    if x==0: return 99
    k=0
    while x%2==0: x//=2; k+=1
    return k
def Q3(M):
    if M<0: return False
    if M==0: return True
    while M%4==0: M//=4
    return M%8!=7
# base forms (coefficients) and criteria
def c111(M): return Q3(M)                       # x^2+y^2+z^2
def c112(M): return Q3(2*M)                     # x^2+y^2+2z^2   <=> 2M = a^2+b^2+c^2
def c122(M): return Q3(M)                       # x^2+2y^2+2z^2  <=> M = a^2+b^2+c^2
def c114(M): return Q3(M) and M%8!=3            # x^2+y^2+4z^2   <=> M = a^2+b^2+c^2 with an even coordinate
def c144(M): return Q3(M) and M%4 in (0,1)      # x^2+4y^2+4z^2  <=> M = a^2+b^2+c^2 with two even coordinates
BASE={(1,1,1):c111,(1,1,2):c112,(1,2,2):c122,(1,1,4):c114,(1,4,4):c144}
# Lean-checked subset (only the 8m+3 three-square theorem is in the repository)
LBASE={(1,1,1):lambda M:M%8==3,(1,2,2):lambda M:M%8==3,(1,1,2):lambda M:M%16==6,(1,4,4):lambda M:M%32==12}
def rows(maxscale=3,lean=False):
    out=[]
    base=LBASE if lean else BASE
    for (a,b,c),crit in base.items():
        for s in range(maxscale+1):
            g=2**s; A=(a*g)**3+(b*g)**3+(c*g)**3; B=(a+b+c)*g; m=min(a,b,c)*g
            def P(M,g=g,crit=crit): return M%g==0 and crit(M//g)
            out.append(dict(t=(a*g,b*g,c*g),A=A,B=B,m=m,P=P))
    return out
def good_classes(P,N):
    """classes c mod 2^N on which P holds for EVERY member: requires v2(c) <= N-3 so that v2(M) and the odd part
    of M mod 8 are constant on the class (P depends only on these, and on M mod 2^s for the scaling)."""
    G=set()
    for c in range(2**N):
        if c==0 or v2(c)>N-3: continue
        if P(c) and P(c+2**N) and P(c+3*2**N): G.add(c)   # extra members only as a sanity check
    return G
