"""Certificate size statistics over all distinct witness sets x rows:
 leaves10 = number of covered residues b (uniform level 10),
 trie = minimal number of low-bit-trie leaves (maximal full subtrees) covering exactly the covered set."""
import numpy as np
from export import box_witnesses, covered, rows, rep, W
def trie_leaves(cov):
    # cov: bool array over b mod 1024; low-bit-first trie: node (r, k) covers {b : b % 2^k == r}
    def rec(r,k):
        sel=cov[r::2**k] if k<=10 else None
        if sel.all(): return 1
        if not sel.any(): return 0
        return rec(r,k+1)+rec(r+2**k,k+1)
    return rec(0,0)
sets={}
for q in range(1400):
    for tau in range(16):
        w=tuple(box_witnesses(q,tau)); sets[w]=sets.get(w,0)+1
tot10=tottrie=0; n=0
for w in sets:
    for r in rows:
        c=covered(w,rep[r]); tot10+=int(c.sum()); tottrie+=trie_leaves(c); n+=1
print('distinct witness sets',len(sets),' (set,row) pairs',n)
print('total level-10 leaves',tot10,' total trie leaves',tottrie,' avg trie leaves per (set,row)',tottrie/n)
