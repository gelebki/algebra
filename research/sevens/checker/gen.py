"""Generate MaskCheck chunk certificates: per chunk [q0,q1) and theta-bin tau, the witness list (greedily pruned so the
union of covered (row,b) is unchanged); count mirrors Lean's cellCount (sum over rows of mult * popcount)."""
import sys, numpy as np
from export import WL, WU, covered, rows, rep, W
def bw(q0,q1,tau):
    return [(rid,dd,j) for dd in range(5) for rid in range(9) for j in range(64) if WL(q0,tau,j,dd,rid) and WU(q1-1,tau,j,dd,rid)]
def prune(ws):
    if not ws: return [],0
    M={w:np.concatenate([covered([w],rep[r]) for r in rows]) for w in ws}
    wt=np.concatenate([np.full(1024,W[r]) for r in rows])
    full=np.zeros_like(next(iter(M.values())))
    for w in ws: full|=M[w]
    cur=np.zeros_like(full); chosen=[]
    while (cur!=full).any():
        best=max(ws,key=lambda w:int((wt*(M[w]&~cur)).sum()))
        chosen.append(best); cur|=M[best]
    return chosen,int((wt*cur).sum())
def chunk(q0,q1):
    L=[];C=0
    for tau in range(16):
        ws,c=prune(bw(q0,q1,tau)); L.append(ws); C+=c
    return L,C
def lean_chunk(name,q0,q1,L,C):
    body=",\n  ".join("["+", ".join(f"({a},{b},{c})" for a,b,c in ws)+"]" for ws in L)
    return f"""def {name}L : List (List (ℕ × ℕ × ℕ)) :=
 [{body}]

/-- Strips [{q0},{q1}): checked count C = {C} of {16*2**20}. -/
theorem {name} (l : ℕ) (hl : 14 ≤ l) : {(q1-q0)*C} * (2 ^ l) ^ 3 ≤ 2 ^ 20 * cntS l {q0} {q1} :=
  chunk_bound' l {q0} {q1} {C} {(q1-q0)*C} hl (by norm_num) {name}L (by decide +kernel) (by decide +kernel) (by norm_num)
"""
def lean_assembly(thname,imports,chunks,tag):
    # chunks: list of (q0,q1,C); fold right
    term=None
    for (q0,q1,C) in reversed(chunks):
        t=f"{tag}_c{q0} l hl"
        term = f"({t})" if term is None else f"(cntS_acc l {q0} {q1} 1400 {(q1-q0)*C} _ (by norm_num) (by norm_num) ({t})\n    {term})"
    total=sum((q1-q0)*C for q0,q1,C in chunks)
    nested=""
    xs=[(q1-q0)*C for q0,q1,C in chunks]
    nested=xs[-1]
    nested_s=str(nested)
    for x in reversed(xs[:-1]): nested_s=f"({x} + {nested_s})"
    imp="".join(f"import Proofs.Uniform.Cert.{f}\n" for f in imports)
    return imp+f"""
namespace Tetrahedral
open Simplex

/-- Checked whole-band bound: {total}/{1400*16*2**20} of every band, for g = 2^(l+2) ≥ 2^16. -/
theorem {thname} (l : ℕ) (hl : 14 ≤ l) :
    {total} * (2 ^ l) ^ 3 ≤ 2 ^ 20 *
      ((Finset.Ico (3200 * (2 ^ l) ^ 3) (25600 * (2 ^ l) ^ 3)).filter (fun n => SumOfAtMost 3 7 n)).card := by
  have h := {term}
  rw [← cntS_band]
  have e : ({total} : ℕ) = {nested_s} := by norm_num
  rw [e]; exact h

end Tetrahedral
"""
if __name__=='__main__':
    q0,q1=int(sys.argv[1]),int(sys.argv[2])
    L,C=chunk(q0,q1)
    print(f"-- chunk [{q0},{q1}): C = {C} / {16*2**20} = {C/(16*2**20):.4f}; witnesses {sum(map(len,L))}",file=sys.stderr)
    print(lean_chunk(f"chunk_{q0}_{q1}",q0,q1,L,C))
