from abctest import abc, three_sq
from lemmas import L122
H=2**30
for N in [2129636021527285483939965726220,2072472325666714671554449650328]:
    rows=abc(N,H>>3,128)
    print(f"N={N}: depth-3 C-candidates with small ratio (why D fails):")
    for r in sorted(rows,key=lambda r:r['r']):
        if not r['C'] or r['r']>3: continue
        m,h,F=r['m'],r['h'],r['F']; k=m
        while k%4==0 and k>0: k//=4
        why=[]
        if F==(1,1,1):
            if r['r']>1.2: why.append('ratio>6/5')
            elif m%3==1: why.append('m=1 mod 3 (6/5 lemma excluded)' + ('' if r['r']>1 else ' [but ratio<=1: A would apply?]'))
        if F==(1,2,2):
            if m%4 in (0,3): why.append('ratio>3' if r['r']>3 else 'L122 ok?')
            else: why.append('m=1 mod 3' if m%3==1 else ('ratio>3/2' if 2*m>3*h*h else 'ok?'))
        if F==(1,1,2): why.append('only A (ratio<=1) available' if r['r']>1 else 'A ok?')
        print(f"   h/H={h/H:8.4f} F={F} m/h^2={r['r']:.4f} m%3={m%3} m%4={m%4} red.class mod 8={k%8}: {', '.join(why)}")
