from threshold import *
E_LEAN=6*10**26; E_C=1141*10**24  # C-verified reach: invert.py value 1.141e27 (rounded down)
def covers_from(Hs,E):
    _,_,merged=N0(Hs)
    # merged block that reaches the tail is the last one; check E in a block that is the last
    last=merged[-1]
    # find block containing E and require no gap from E to tail: block containing E must be the one returned by N0
    n0,_,_=N0(Hs); return n0<=E
def bsearch(f):
    lo,hi=1,10**30
    while hi-lo>max(1,lo//10**4):
        m=(lo+hi)//2
        if f(m): lo=m
        else: hi=m
    return lo
obs={nm:FORMS[nm][2] for nm in names}
for E,lab in ((E_LEAN,'Lean 6e26'),(E_C,'C 1.141e27')):
    u=bsearch(lambda H: covers_from({nm:max(H,obs[nm]) for nm in names},E))
    print(f"{lab}: uniform H_F <= {u:.4e} suffices")
    for nm in names:
        h=bsearch(lambda H: covers_from({**obs, nm:H},E))
        print(f"   {nm:12s} alone (others observed): H_F <= {h:.4e}")
