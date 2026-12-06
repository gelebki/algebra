"""Mod-4096 certificate generator mirroring MaskCheck4.lean exactly (rCls4/safe4, shK4, rows a^2 mod 1024 over a<4096)."""
import sys, json, collections, numpy as np
from export import WL, WU, S1
from concurrent.futures import ProcessPoolExecutor
def safe4(mu):
    return (mu%2==1 and mu%8!=7) or mu%4==2 or (mu%8==4 and mu%32!=28) or mu%16==8 or (mu%64==16 and mu%128!=112) or mu%64==32 or mu%256==64 or mu%256==128
def cls4(rid,mu):
    if rid==0: return safe4(mu)
    if rid==1: return safe4((5*mu)%256)
    if rid==2: return mu%4 in (0,1) and safe4(mu)
    if rid==3: return mu%4==0 and safe4(mu)
    if rid in (4,5): return mu%8==7
    if rid==6: return mu%4==0 and safe4((5*mu)%256)
    if rid==7: return safe4((2*mu)%256)
    if rid==8: return safe4(mu)
PC=np.array([[[c%(2**dd)==0 and cls4(rid,(c>>dd)%256) for c in range(4096)] for dd in range(5)] for rid in range(9)])
cnt=collections.Counter((a*a)%1024 for a in range(4096)); ROWS=sorted(cnt); MULT=np.array([cnt[r] for r in ROWS])
bv=np.arange(4096)
def shK4(j,dd,rid,r): return (2731*S1[rid]*2**dd+4095*2731*j*(12*r+4095))%4096
def wmask(w):  # (172,4096) bool
    rid,dd,j=w
    return np.stack([PC[rid][dd][(bv+shK4(j,dd,rid,r))%4096] for r in ROWS])
def bw(q0,q1,tau):
    return [(rid,dd,j) for dd in range(5) for rid in range(9) for j in range(64) if WL(q0,tau,j,dd,rid) and WU(q1-1,tau,j,dd,rid)]
def prune(ws):
    if not ws: return [],0
    M={w:wmask(w) for w in ws}
    full=np.zeros((len(ROWS),4096),bool)
    for w in ws: full|=M[w]
    cur=np.zeros_like(full); chosen=[]
    wt=MULT[:,None]
    while (cur!=full).any():
        best=max(ws,key=lambda w:int((wt*(M[w]&~cur)).sum()))
        chosen.append(best); cur|=M[best]
    return chosen,int((wt*cur).sum())
_cache={}
def chunk(q0,q1):
    L=[];C=0
    for tau in range(16):
        key=tuple(bw(q0,q1,tau))
        if key not in _cache: _cache[key]=prune(list(key))
        ws,c=_cache[key]; L.append(ws); C+=c
    return L,C
def lean_chunk(name,q0,q1,L,C):
    body=",\n  ".join("["+", ".join(f"({a},{b},{c})" for a,b,c in ws)+"]" for ws in L)
    return f"""def {name}L : List (List (ℕ × ℕ × ℕ)) :=
 [{body}]

/-- Strips [{q0},{q1}): checked count C = {C} of {16*2**24}. -/
theorem {name} (l : ℕ) (hl : 16 ≤ l) : {(q1-q0)*C} * (2 ^ l) ^ 3 ≤ 2 ^ 24 * cntS l {q0} {q1} :=
  chunk_bound4' l {q0} {q1} {C} {(q1-q0)*C} hl (by norm_num) {name}L (by decide +kernel) (by decide +kernel) (by norm_num)
"""
def fold(items,a_end):
    term=None
    for (q0,q1,X,t) in reversed(items):
        term = f"({t})" if term is None else f"(cntS_acc4 l {q0} {q1} {a_end} {X} _ (by norm_num) (by norm_num) ({t})\n    {term})"
    return term
def nested(xs):
    s=str(xs[-1])
    for x in reversed(xs[:-1]): s=f"({x} + {s})"
    return s
def thm(name,qa,qb,items,doc):
    total=sum(x[2] for x in items)
    return f"""/-- {doc} -/
theorem {name} (l : ℕ) (hl : 16 ≤ l) : {total} * (2 ^ l) ^ 3 ≤ 2 ^ 24 * cntS l {qa} {qb} := by
  have h := {fold(items,qb)}
  have e : ({total} : ℕ) = {nested([x[2] for x in items])} := by norm_num
  rw [e]; exact h
""", total
def f(x): return chunk(*x)
if __name__=='__main__':
    w=int(sys.argv[1]); per_file=int(sys.argv[2]); tag=sys.argv[3]
    q_lo=int(sys.argv[4]) if len(sys.argv)>4 else 0; q_hi=int(sys.argv[5]) if len(sys.argv)>5 else 1400
    qs=[(q,min(q+w,q_hi)) for q in range(q_lo,q_hi,w)]
    with ProcessPoolExecutor(3) as ex: res=list(ex.map(f,qs,chunksize=4))
    out='/home/user/algebra/lean/Proofs/Uniform/Cert/'
    files=[]; fitems=[]; info=[]
    for k in range(0,len(qs),per_file):
        name=f'{tag}_{k//per_file}'
        body='import Proofs.Uniform.MaskCheck4\n\nnamespace Tetrahedral\nopen Simplex\n\n'
        items=[]
        for (q0,q1),(L,C) in zip(qs[k:k+per_file],res[k:k+per_file]):
            body+=lean_chunk(f'{tag}_c{q0}',q0,q1,L,C)+'\n'; items.append((q0,q1,(q1-q0)*C,f'{tag}_c{q0} l hl')); info.append((q0,q1,C))
        qa,qb=items[0][0],items[-1][1]
        t,tot=thm(f'{tag}_f{k//per_file}',qa,qb,items,f'Strips [{qa},{qb}).')
        open(out+name+'.lean','w').write(body+t+'\nend Tetrahedral\n'); files.append(name)
        fitems.append((qa,qb,tot,f'{tag}_f{k//per_file} l hl'))
    grand=sum(x[2] for x in fitems)
    json.dump({'w':w,'chunks':info,'files':files,'total':grand,'fitems':[x[:3] for x in fitems]},open(f'{tag}.json','w'))
    if q_lo==0 and q_hi==1400:
        imp="".join(f"import Proofs.Uniform.Cert.{f}\n" for f in files)
        t,_=thm(f'band_{tag}_cnt',0,1400,fitems,'All strips.')
        open(out+f'../{tag}Band.lean','w').write(imp+f"""
namespace Tetrahedral
open Simplex

{t}
/-- Checked whole-band bound (residues mod 4096): {grand}/{1400*16*2**24} of every band [3200·D³, 25600·D³), D = 2^l, l ≥ 16. -/
theorem band_{tag} (l : ℕ) (hl : 16 ≤ l) :
    {grand} * (2 ^ l) ^ 3 ≤ 2 ^ 24 *
      ((Finset.Ico (3200 * (2 ^ l) ^ 3) (25600 * (2 ^ l) ^ 3)).filter (fun n => SumOfAtMost 3 7 n)).card := by
  rw [← cntS_band]; exact band_{tag}_cnt l hl

end Tetrahedral
""")
    from fractions import Fraction as F
    den=(q_hi-q_lo)*16*2**24
    print('total',grand,'/',den,'=',F(grand,den),grand/den)
    print('weakest', sorted(info,key=lambda x:x[2])[:4])
