"""Brady's Lemma 9 / Lemma 8 at the target scale log m in [67.4026, 74.16]  (r = 83*91*99 = 747747).
Lemma 9 needs (rm)^tau > 8*sqrt(3)/3 and 5^s in [(rm)^(1/2+tau), 5 (rm)^(1/2+tau));
Lemma 8 bounds non-tourist proper quaternions of norm 5^s in standard form by 1625472 * 5^(s - floor(s/11422)),
while there are (6/5) 5^s of them in total."""
import math
r=747747; thr=8*math.sqrt(3)/3
for logm in (67.4026,74.16):
    L=logm+math.log(r)
    print(f"log m = {logm}: log(rm) = {L:.3f}")
    tau=1/26510
    print(f"   tau = 1/26510: (rm)^tau = {math.exp(tau*L):.5f}  vs 8 sqrt3/3 = {thr:.5f}  -> condition {'holds' if math.exp(tau*L)>thr else 'FAILS'}")
    taumin=math.log(thr)/L
    print(f"   smallest admissible tau = log(8 sqrt3/3)/log(rm) = {taumin:.5f} (need also tau < 1/2)")
    for tau in (taumin*1.0001, 0.1, 0.49):
        s=math.ceil((0.5+tau)*L/math.log(5))
        print(f"   tau = {tau:.4f}: s = {s}, floor(s/11422) = {s//11422}; Lemma 8 bound 1625472*5^s vs total (6/5)5^s: ratio {1625472/(6/5):.0f} -> {'vacuous' if s//11422==0 else 'nontrivial'}")
