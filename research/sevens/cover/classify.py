"""Sound residue classifier for Legendre-type criteria.
Class C(r,s) = { m >= 0 : m = r mod 2^s }.  rule 's3': m bad iff m = 4^e(8l+7);  rule 's112': bad iff m = 4^e(16l+14).
Returns 'def' (every member good), 'bad' (every member bad) or 'poss' (undecided at this precision).
Proof sketch (paper): if s>=2 and 4 | r then every member is divisible by 4 and m/4 ranges over C(r/4, s-2)
(including m=0 -> 0), and m is good iff m/4 is good (for m>0; m=0 is good). If 4 ∤ r and s>=2, every member
equals its 4-free part u, so the verdict depends only on u mod 8 (s3) or u mod 16 (s112) when known.
The class r=0 always contains 0 (good) and 4^e*7 (bad) for e large, so it is 'poss'."""
def classify(r,s,rule='s3'):
    r%=2**s
    while s>=2 and r%4==0:
        if r==0: return 'poss'
        r//=4; s-=2
    if s<2: return 'poss'
    if rule=='s3':
        if r%4 in (1,2): return 'def'
        # r%4==3: need mod 8
        if s>=3: return 'bad' if r%8==7 else 'def'
        return 'poss'
    else:  # s112: bad u = 14 mod 16 (u = 2 mod 4)
        if r%4 in (1,3): return 'def'
        if s>=4: return 'bad' if r%16==14 else 'def'
        if s>=3 and r%8==2: return 'def'       # u = 2 mod 8 -> not 14 mod 16
        return 'poss'
def good(m,rule='s3'):
    if m==0: return True
    while m%4==0: m//=4
    return m%8!=7 if rule=='s3' else m%16!=14
if __name__=="__main__":
    assert classify(448%256,8,'s3')!='def' and classify(896%256,8,'s112')!='def'
    assert not good(448,'s3') and not good(896,'s112')
    bad=0
    for rule in ('s3','s112'):
        for s in range(1,13):
            for r in range(2**s):
                v=classify(r,s,rule)
                mem=[good(r+2**s*j,rule) for j in range(0,4096)]
                if v=='def' and not all(mem): bad+=1; print("UNSOUND def",rule,r,s)
                if v=='bad' and any(mem): bad+=1; print("UNSOUND bad",rule,r,s)
    print("exhaustive cross-check s=1..12, 4096 members per class:", "OK" if bad==0 else f"{bad} failures")
    print("regressions: classify(192,8,s3)=",classify(192,8,'s3')," classify(128,8,s112)=",classify(128,8,'s112'))
