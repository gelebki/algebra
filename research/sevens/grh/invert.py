"""Least B such that four-term coverage of [343868,B] (+ five-term below 343868) extends, by three
exact interval extensions, to seven-term coverage of every n < Nstar. Exact integer arithmetic."""
from math import comb, isqrt
import sys
def step(L, U):
    W = U + 1 - L
    a = 2
    lo, hi = 2, 2
    while comb(hi, 2) <= W: hi *= 2
    while hi - lo > 1:
        mid = (lo + hi)//2
        if comb(mid, 2) <= W: lo = mid
        else: hi = mid
    return U + comb(lo + 1, 3)          # covers [L, U + C(a+1,3)] with a = lo
def reach(B):
    U1 = step(343868, B); U2 = step(0, U1); U3 = step(0, U2)
    return U1, U2, U3
def least_B(Nstar):
    lo, hi = 343868, 343868
    while reach(hi)[2] < Nstar - 1: hi *= 2
    while hi - lo > 1:
        mid = (lo + hi)//2
        if reach(mid)[2] >= Nstar - 1: hi = mid
        else: lo = mid
    return hi
if __name__ == "__main__":
    for B in (2_000_000, 4*10**10):
        print("B =", B, "-> seven up to", reach(B)[2], f"({reach(B)[2]:.3e})")
    for s in sys.argv[1:]:
        N = int(float(s))
        b = least_B(N)
        print(f"N*={N:.3e}: B_min={b}  reach(B_min)={reach(b)[2]:.4e}  reach(B_min-1)={reach(b-1)[2]:.4e}")
