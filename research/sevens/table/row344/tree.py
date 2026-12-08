"""Exact per-class analysis of the union residual (union.py) for k == 1 mod 3.
Within a residual class (k mod 18, R0 == R0c mod 144, r0 == r0c mod 1728) write R0 = R0c + 144 t, t in Z.
* integrality of every g = d 2^(k-i) shot and (M1, M2) mod 9 of (3,4,4) are fixed on the class (144 == 0 mod 9);
* the quotient of an integral shot is M(t) = M(0) + c t with c = 2^i*144/d (exact; N formula of union.py);
  M(t) mod 2^(a+v2(c)) is fixed on t mod 2^a, so its status (criterion pass/fail) is decided on a branch t mod 2^a
  as soon as v2(M) + 3 <= a + v2(c).
* (3,4,4): M1 == 6 (mod 9) on every residual class (definite failure for all t);  M2 == 6 -> fails for all t;
  M2 == 0 (mod 9): M2(t) = M2(0) + 576 t, and the t with M2 = 9^s(9u+6) form a nonempty 3-adic set (s = 1 already:
  t in one class mod 9), disjoint from the 2-adic data; by CRT any 2-adic all-fail branch then gives a reachable hole.
Search: depth-first over t mod 2^a (a <= AMAX) on 2-adic shots only.  A branch is covered if some shot passes on it.
Output per class: 'covered' (every branch covered) or the first definite all-fail branch."""
import pickle, sys
from rows import Q3
exec(open('union.py').read().split("# --- formula check")[0].split('"""',2)[2])
residual=pickle.load(open('residual_union.pkl','rb'))
AMAX=int(sys.argv[1]) if len(sys.argv)>1 else 24
def crit(m,kind):
    if kind=='112': return Q3(2*m)
    if kind=='114': return Q3(m) and m%8!=3
    return Q3(m)
def v2(x): return (x&-x).bit_length()-1
summary={}; holes=[]
for kk,res in residual.items():
    if not res: continue
    k=kk+36; cov=0; und=0
    for (R0c,r0c,m9) in res:
        shots=[]
        for sh in SHOTS:
            d,i,A,B,s,kind=sh; L=3*d*4**i; odd=3*d
            hstar=next(x for x in range(0,2**80*odd,2**80) if (x-pow(2,k,odd))%odd==0)
            N0=Nval(R0c,r0c,hstar,d,i,A,B,s)
            if N0%L: continue
            c=2**i*144//d; shots.append((kind,N0//L,c))
        # DFS over t mod 2^a
        stack=[(0,0)]; status='covered'
        while stack:
            t,a=stack.pop()
            passed=False; allfail=True
            for (kind,M0,c) in shots:
                m=M0+c*t; prec=a+v2(c)
                if m%(2**prec)==0: allfail=False; continue          # undetermined on this branch
                v=v2(m)
                if v+3>prec: allfail=False; continue
                if crit(m%(2**prec),kind): passed=True; break        # class of m mod 2^prec decides
            if passed: continue
            if allfail and shots is not None:
                status=('hole',t,a); break
            if a>=AMAX: status=('undetermined',t,a); break
            stack.append((t,a+1)); stack.append((t+2**a,a+1))
        if status=='covered': cov+=1
        else:
            und+=1
            if len(holes)<6: holes.append((kk,R0c,r0c,m9,status))
    summary[kk]=(cov,und)
    print(f"k == {kk:2d} mod 18: residual classes {len(res)}: fully covered by exact 2-adic analysis {cov}; not covered {und}")
print("first non-covered:",holes[:6])
pickle.dump(holes,open('tree_holes.pkl','wb'))
