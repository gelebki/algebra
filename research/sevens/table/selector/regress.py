"""Exact regressions for the one-row selector (REPORT25 §2)."""
from selector import *
n60=2069062014389201055262519777682414630002857223679751566
n96=671449733362558150349426849055307859452487331906284381219165655420219724179602410681742
def main():
    # k = 60: REPORT24 target
    k,lv,first=select(n60)
    print(f"k=60 target: k={k}; first passing level a={first[0]}, (i,s,status,r,M)={first[1]}")
    assert first[0]==4 and first[1][0]==7 and first[1][3]==2154810345290319724
    for a in range(first[0]+1):
        print(f"  a={a}: "+"; ".join(f"i={i},s={s}:{'PASS' if st=='pass' else ('no-root' if st.startswith('no') else 'M-forbidden M%8='+str(M%8)+' v2='+str((M&-M).bit_length()-1 if M else 'inf'))}" for (i,s,st,r,M) in lv[a]))
    # k = 96 target
    r0=102274008566967719737155241836
    k,lv,first=select(n96)
    h=1<<k; assert (Q(r0)-n96)%h==0 and r0%2==0 and 0<=r0<2*h
    print(f"\nk=96 target: k={k}, r0 even root ok; first passing level a={first[0]}: {first[1]}")
    assert first[0]==23 and first[1][0]==37 and first[1][3]==141483853963047083248573073260 and first[1][4]==729383203293076820911785629121677258843625908502607312402
    from collections import Counter
    for a in range(first[0]+1):
        c=Counter(st for (_,_,st,_,_) in lv[a])
        print(f"  a={a:2d}: {len(lv[a])} progressions: no-root {c['no root in window']}, M-forbidden {c['root in window, M forbidden']}, pass {c['pass']}"
              + ("   <- " + "; ".join(f"i={i},s={s},M%8={M%8},v2={(M&-M).bit_length()-1}" for (i,s,st,r,M) in lv[a] if st!='no root in window') if c['root in window, M forbidden']+c['pass'] else ""))

if __name__=="__main__": main()
