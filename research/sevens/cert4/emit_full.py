"""Full four-term certificate for [Lstart, B] (Lstart <= 2000001), chunked. Untrusted; Lean re-checks."""
import sys, os
sys.set_int_max_str_digits(0)
from gen import *
from gen import _s2pairs, _s3terms, _s3, _s2
from emit import pack, lit, tree
OUT = "/home/user/algebra/lean/Proofs/Cert4"
B = 248019763
HDR = "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace Tetrahedral\n\nopen Simplex\n\n"
def main(tag="full", CH2=96, CH3=16, CHT=64, lo=2000001):
    m = (B - lo + 1 + W - 1) // W
    Lstart = B - m * W + 1
    Ls = [Lstart + i * W for i in range(m)]
    tops = [top_terms(L) for L in Ls]
    s3keys = sorted({k for ts in tops for (_, k1, _) in ts for k in (k1, k1 + 1)})
    s2keys = sorted({k for k in s3keys for (_, k1, _) in _s3terms[k] for k in (k1, k1 + 1)})
    print(f"blocks {m}, Lstart {Lstart}, S3 {len(s3keys)}, S2 {len(s2keys)}, pairs {sum(len(_s2pairs[k]) for k in s2keys)}")
    files = []
    # level 2 chunks
    c2 = [s2keys[i:i + CH2] for i in range(0, len(s2keys), CH2)]
    for ci, ck in enumerate(c2):
        o = ["import Proofs.BlockCert\n\n" + HDR]
        for k in ck:
            ps = _s2pairs[k]
            o.append(f"def L2_{tag}_{k} : ℕ := {lit(_s2[k])}\n"
                     f"theorem c2_{tag}_{k} : Cert 2 ({k} * BW) L2_{tag}_{k} := by\n"
                     f"  have h : L2_{tag}_{k} = pairMask ({k} * BW) (unpack {pack(ps)} {len(ps)}) := by decide +kernel\n"
                     f"  rw [h]; exact cert_pairMask _ _\n\n")
        o.append("end Tetrahedral\n")
        name = f"P2_{tag}_c{ci}"; open(f"{OUT}/{name}.lean", "w").write("".join(o)); files.append(name)
    t, pf = tree(s2keys, "L2_" + tag + "_{}", "c2_" + tag + "_{}", 2)
    o = ["".join(f"import Proofs.Cert4.P2_{tag}_c{ci}\n" for ci in range(len(c2))) + "\n" + HDR,
         f"def T2_{tag} : BT := {t}\n\ntheorem T2_{tag}_good : BT.Good 2 T2_{tag} 0 1 := {pf}\n\nend Tetrahedral\n"]
    open(f"{OUT}/P2_{tag}.lean", "w").write("".join(o)); files.append(f"P2_{tag}")
    # level 3 chunks
    c3 = [s3keys[i:i + CH3] for i in range(0, len(s3keys), CH3)]
    for ci, ck in enumerate(c3):
        o = [f"import Proofs.Cert4.P2_{tag}\n\n" + HDR]
        for k in ck:
            o.append(f"def L3_{tag}_{k} : ℕ := {lit(_s3[k])}\n"
                     f"theorem c3_{tag}_{k} : Cert 3 ({k} * BW) L3_{tag}_{k} := by\n"
                     f"  have h : L3_{tag}_{k} = liftMask T2_{tag}.get (autoTerms ({k} * BW) allJ) := by decide +kernel\n"
                     f"  rw [h]; exact cert_lift 2 _ (BT.cert_get T2_{tag}_good) _ _ (liftOK_auto _ _)\n\n")
        o.append("end Tetrahedral\n")
        name = f"P3_{tag}_c{ci}"; open(f"{OUT}/{name}.lean", "w").write("".join(o)); files.append(name)
    t, pf = tree(s3keys, "L3_" + tag + "_{}", "c3_" + tag + "_{}", 3)
    o = ["".join(f"import Proofs.Cert4.P3_{tag}_c{ci}\n" for ci in range(len(c3))) + "\n" + HDR,
         f"def T3_{tag} : BT := {t}\n\ntheorem T3_{tag}_good : BT.Good 3 T3_{tag} 0 1 := {pf}\n\nend Tetrahedral\n"]
    open(f"{OUT}/P3_{tag}.lean", "w").write("".join(o)); files.append(f"P3_{tag}")
    # top chunks with a running cumulative theorem
    ct = [list(range(i, min(i + CHT, m))) for i in range(0, m, CHT)]
    for ci, idx in enumerate(ct):
        prev = f"import Proofs.Cert4.Top_{tag}_c{ci-1}" if ci else f"import Proofs.Cert4.P3_{tag}"
        o = [prev + "\n\n" + HDR]
        for i in idx:
            L = Ls[i]; js = [j for (j, _, _) in tops[i]]
            o.append(f"theorem blk_{tag}_{i} (n : ℕ) (h1 : {L} ≤ n) (h2 : n ≤ {L + W - 1}) : SumOfAtMost 3 4 n := by\n"
                     f"  have hc := cert_lift 3 T3_{tag}.get (BT.cert_get T3_{tag}_good) {L} _ (liftOK_auto {L} {js})\n"
                     f"  have hf : liftMask T3_{tag}.get (autoTerms {L} {js}) &&& (2 ^ BW - 1) = 2 ^ BW - 1 := by decide +kernel\n"
                     f"  exact cover_of_full hc hf n h1 (by have : BW = 65536 := rfl; omega)\n\n")
            if i == 0:
                o.append(f"theorem cum_{tag}_0 (n : ℕ) (h1 : {Lstart} ≤ n) (h2 : n ≤ {L + W - 1}) : SumOfAtMost 3 4 n :=\n  blk_{tag}_0 n h1 h2\n\n")
            else:
                o.append(f"theorem cum_{tag}_{i} (n : ℕ) (h1 : {Lstart} ≤ n) (h2 : n ≤ {L + W - 1}) : SumOfAtMost 3 4 n := by\n"
                         f"  rcases Nat.lt_or_ge n {L} with h | h\n"
                         f"  · exact cum_{tag}_{i-1} n h1 (by omega)\n"
                         f"  · exact blk_{tag}_{i} n h h2\n\n")
        o.append("end Tetrahedral\n")
        name = f"Top_{tag}_c{ci}"; open(f"{OUT}/{name}.lean", "w").write("".join(o)); files.append(name)
    last = len(ct) - 1
    o = [f"import Proofs.Cert4.Top_{tag}_c{last}\n\n" + HDR,
         f"/-- **Kernel-certified:** every `n` in `[{Lstart}, {B}]` is a sum of at most four tetrahedral numbers. -/\n"
         f"theorem four_{tag} (n : ℕ) (h1 : {Lstart} ≤ n) (h2 : n ≤ {B}) : SumOfAtMost 3 4 n :=\n"
         f"  cum_{tag}_{m-1} n h1 h2\n\nend Tetrahedral\n\n#print axioms Tetrahedral.four_{tag}\n"]
    open(f"{OUT}/Four_{tag}.lean", "w").write("".join(o)); files.append(f"Four_{tag}")
    open(f"/home/user/algebra/research/sevens/cert4/order_{tag}.txt", "w").write("\n".join(files) + "\n")
    print("Lstart", Lstart, "files", len(files))
if __name__ == "__main__":
    main()
