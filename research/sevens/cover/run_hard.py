from abctest import *
from lift import extract, build
import sys
print("== regressions (all witnesses verified as 7-term sums)")
for n,H in [(37454939628068,4096),(4467923988000890251618462428217,2**30)]:
    print("  ",n,status(n,H,16))
print("== lifted states (even-branch menus of last round; same J)")
for n,a,g in [(17257647709123717059010631216983,30,4),(4467923988000890251618462428217,30,3)]:
    st=extract(n,a,E=g+14,L=14,F3=4)
    for a2 in [30,84,138,192]:
        n2=n if a2==30 else build(st,a2)
        rows=abc(n2,2**a2,2**(g+1))
        nA=sum(r['A'] for r in rows); nB=sum(r['B'] for r in rows); nC=sum(r['C'] for r in rows)
        s=status(n2,2**a2,2**(g+1))
        print(f"   state(g={g}) a={a2}: A={nA} B={nB} C={nC}  -> {s}")
        sys.stdout.flush()
print("== recorded failures for n = 0 mod 4")
for n,a,J in [(12602779248304,12,8),(14781537974572,12,8),(109159342939040,12,16),(36359770763020,12,16),(115598103923168,12,16),
              (37454939628068,12,16),(38684498396672,12,16),(926797299452792,12,32),
              (922867562196567650202341097014386120824,40,16),
              (912371916850809860220240551486362941873924057558327389556707174568649380048,80,16)]:
    rows=abc(n,2**a,J)
    nA=sum(r['A'] for r in rows); nB=sum(r['B'] for r in rows); nC=sum(r['C'] for r in rows)
    print(f"   n={n} a={a} J={J}: A={nA} B={nB} C={nC} -> {status(n,2**a,J)}"); sys.stdout.flush()
