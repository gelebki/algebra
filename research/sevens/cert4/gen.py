"""Untrusted certificate generator for four-term coverage of high blocks [L, L+W).
Simulates exactly the Lean functions pairMask / win / liftMask (BlockCert.lean)."""
import sys, json
W = 1 << 16
FULL = (1 << W) - 1
def tv(j): return j*(j-1)*(j-2)//6
TJ = [0] + list(range(3, 2000))          # tv(0)=0 plus genuine tetrahedral indices
def win(M0, M1, d): return ((M0 | (M1 << W)) >> d) & FULL
_s2, _s2pairs = {}, {}
def s2(k):
    if k not in _s2:
        lo, hi = k*W, k*W + W
        ps, m = [], 0
        for x in TJ:
            if tv(x) >= hi: break
            for y in TJ:
                if y < x: continue
                v = tv(x) + tv(y)
                if v >= hi: break
                if v >= lo: ps.append((x, y)); m |= 1 << (v - lo)
        _s2[k], _s2pairs[k] = m, ps
    return _s2[k]
_s3, _s3terms = {}, {}
def s3(k):
    if k not in _s3:
        base, m, ts = k*W, 0, []
        for j in TJ:
            t = tv(j)
            if t > base: break
            k1, d = divmod(base - t, W)
            ts.append((j, k1, d)); m |= win(s2(k1), s2(k1+1), d)
        _s3[k], _s3terms[k] = m, ts
    return _s3[k]
def top_terms(L):
    """Greedy: j from the largest tetrahedral <= L+W-1 downwards until the block is full."""
    a = max(j for j in TJ if tv(j) <= L + W - 1)
    m, ts, j = 0, [], a
    while m != FULL:
        t = tv(j)
        if t <= L:
            k1, d = divmod(L - t, W)
            new = win(s3(k1), s3(k1+1), d)
            if new & ~m: ts.append((j, k1, d)); m |= new
        else:  # shift larger than L: window would start below 0 -- skip (sound, maybe incomplete)
            pass
        j -= 1
        if j < 3: raise SystemExit("cannot cover block at L=%d" % L)
    return ts
if __name__ == "__main__":
    B = 248019763
    L = B - W + 1
    ts = top_terms(L)
    s3keys = sorted({k for (_, k1, _) in ts for k in (k1, k1+1)})
    s2keys = sorted({k for k in s3keys for (_, k1, _) in _s3terms[k] for k in (k1, k1+1)})
    npairs = sum(len(_s2pairs[k]) for k in s2keys)
    nterms3 = sum(len(_s3terms[k]) for k in s3keys)
    print(f"top L={L}: {len(ts)} top terms, j range {ts[-1][0]}..{ts[0][0]}")
    print(f"S3 blocks: {len(s3keys)} (max k {s3keys[-1]}), total S3 terms {nterms3}")
    print(f"S2 blocks: {len(s2keys)} (max k {s2keys[-1]}), total pairs {npairs}")
