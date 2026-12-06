"""Certificates for MaskCheck5.chunk_bound5 (class n = 1 mod 4, base rules mod 4096 + rule 445_five mod 5)."""
import sys, collections, numpy as np
from export import WL, WU
from gen4 import PC, shK4, bw
bv=np.arange(4096)
cnt=collections.Counter((a*a)%1024 for a in range(4096) if a%4==1); ROWS=sorted(cnt)
PO5=np.array([[c%(2**dd)==0 and (c>>dd)%4==1 for c in range(4096)] for dd in range(5)])
def Z5(j,dd,t5,s5,d5): return (3*s5+4*j*(12*t5*t5+12*j*d5*t5+4*j*j*d5*d5+4)+4*253*(2**dd)**3*d5*d5+13*2**dd)%5
def base_mask(ws,r):
    m=np.zeros(4096,bool)
    for rid,dd,j in ws: m|=PC[rid][dd][(bv+shK4(j,dd,rid,r))%4096]
    return m
def o5_mask(w,r):
    j,dd=w; return PO5[dd][(bv+shK4(j,dd,6,r))%4096]
def cell(ws,w5,d5):
    tot=0
    for r in ROWS:
        bm=base_mask(ws,r)
        for t5 in range(5):
            for s5 in range(5):
                u=bm.copy()
                for w in w5:
                    if Z5(w[0],w[1],t5,s5,d5)==0: u|=o5_mask(w,r)
                tot+=cnt[r]*int(u.sum())
    return tot
def prune_base(ws):
    if not ws: return []
    M={w:np.stack([PC[w[0]][w[1]][(bv+shK4(w[2],w[1],w[0],r))%4096] for r in ROWS]) for w in ws}
    full=np.zeros((len(ROWS),4096),bool)
    for w in ws: full|=M[w]
    cur=np.zeros_like(full); ch=[]; wt=np.array([cnt[r] for r in ROWS])[:,None]
    while (cur!=full).any():
        b=max(ws,key=lambda w:int((wt*(M[w]&~cur)).sum())); ch.append(b); cur|=M[b]
    return ch
def chunk(q0,q1):
    L=[];L5=[];Cs=[]
    for tau in range(16):
        ws=bw(q0,q1,tau); L.append(prune_base(ws))
        L5.append([(j,dd) for (rid,dd,j) in ws if rid==6])
        Cs.append(min(cell(L[-1],L5[-1],d5) for d5 in (1,2,3,4)))
    return L,L5,Cs
def lean(name,q0,q1,L,L5,Cs):
    b1=",\n  ".join("["+", ".join(f"({a},{b},{c})" for a,b,c in ws)+"]" for ws in L)
    b2=",\n  ".join("["+", ".join(f"({a},{b})" for a,b in ws)+"]" for ws in L5)
    C=sum(Cs)
    out=f"""def {name}L : List (List (ℕ × ℕ × ℕ)) :=
 [{b1}]

def {name}L5 : List (List (ℕ × ℕ)) :=
 [{b2}]

def {name}Cs : List ℕ := {Cs}

"""
    names=[]
    for t in range(16):
        for i in range(4):
            nm=f"{name}_k{t}_{i}"; names.append(nm)
            out+=f"lemma {nm} : {name}Cs.getD {t} 0 ≤ cellCount5 ({name}L.getD {t} []) ({name}L5.getD {t} []) ({i} + 1) := by\n  decide +kernel\n\n"
    out+=f"""/-- Strip [{q0},{q1}), class n ≡ 1 (mod 4), base rules + 445_five: checked count {C} of {16*1024*25*4096}. -/
theorem {name} (l : ℕ) (hl : 16 ≤ l) :
    (({q1} - {q0}) * 16 * (2 ^ l) ^ 2 / 20480) * ((2 ^ l / 16) / 20480) * {C} ≤
      ((Finset.Ico ((200 + {q0}) * 16 * (2 ^ l) ^ 3) ((200 + {q1}) * 16 * (2 ^ l) ^ 3)).filter
        (fun n => n % 4 = 1 ∧ SumOfAtMost 3 7 n)).card := by
  have e : (∑ τ ∈ Finset.range 16, {name}Cs.getD τ 0) = {C} := by decide +kernel
  have h := chunk_bound5' l {q0} {q1} hl (by norm_num) {name}L {name}L5 {name}Cs (by decide +kernel) (by decide +kernel)
    (by intro τ hτ i hi; interval_cases τ <;> interval_cases i
        exacts [{", ".join(names)}])
  rwa [e] at h
"""
    return out
if __name__=='__main__':
    tot=0
    for q,f in ((310,'IV5a'),(311,'IV5b')):
        L,L5,Cs=chunk(q,q+1); C=sum(Cs)
        print(q,'C',C,'fraction',C/(16*1024*25*4096))
        out='import Proofs.Uniform.MaskCheck5\n\nnamespace Tetrahedral\nopen Simplex\n\n'+lean(f'iv5_c{q}',q,q+1,L,L5,Cs)
        open(f'/home/user/algebra/lean/Proofs/Uniform/Cert/{f}.lean','w').write(out+'\nend Tetrahedral\n\n#print axioms Tetrahedral.iv5_c'+str(q)+'\n'); tot+=C
    print('interval fraction',tot/(2*16*1024*25*4096))
