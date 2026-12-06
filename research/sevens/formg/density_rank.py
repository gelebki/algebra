"""Stage 4 step 1: the compressed certificate restricted to rules with Lean proofs:
I = (1,1,1) [six_of_divisor], G = (1,1,5) [G_rep + six_of_centres], (1,4,4) classes m = 0,1 mod 4 [rep_144_zero/one;
cap 3H^2 on 0 mod 4 via six_rule_144], (2,2,5) only m = 7 mod 8 [six_rule_225], (2,5,8) only m = 7 mod 8 [v12_form].
Same grid p/4 theta/16, even indices, exact integer popcounts."""
import sys
_X=sys.argv[1] if len(sys.argv)>1 else 'none'
sys.argv=[sys.argv[0],'4','16','EXT144']
src=open('density3.py').read().split('if VER==')[0]
exec(src)
keep=[]
for fi,fr in enumerate(frames):
    c=tuple(sorted(fr['c']))
    if c in ((1,1,1),(1,1,5)) and fr['K']==1: keep.append(fi)
    elif c==(1,4,4): keep.append(fi)
    elif c in ((2,2,5),(2,5,8)): keep.append(fi)
EXTRA=int(_X) if _X!='none' else None
if EXTRA is not None and EXTRA not in keep: keep.append(EXTRA)
print('kept frames:',[frames[fi]['name'] for fi in keep])
# restrict forced classes of (2,2,5),(2,5,8) to m = 7 mod 8
for fi in keep:
    c=tuple(sorted(frames[fi]['c']))
    if c in ((2,2,5),(2,5,8)):
        for d in range(D1,D2+1):
            h=1<<(d-D1); a=np.zeros(MA,bool)
            for m0 in range(64):
                if m0%8==7 and (frames[fi]['lam']*m0)%frames[fi]['K'] in frames[fi]['forced'] and safe_class(frames[fi]['f']*m0,v2(frames[fi]['f']*64)):
                    a[(h*np.arange(m0,MA//h,64))%MA]=True
            ALLOW[(fi,d)]=a
num=0; nb=0; p=F(50); strips=[]
while p<400:
    s_=0; th=F(0)
    while th<1:
        act=tuple(t for t in active(p,p+F(1,4),th,th+F(1,16)) if t[0] in keep)
        c=comp_count(act); s_+=c; num+=c; nb+=1; th+=F(1,16)
    strips.append((float(p),s_/(16*MA*MA))); p+=F(1,4)
den=nb*MA*MA
print(f'RESULT extra={_X} name={frames[EXTRA]["name"] if EXTRA is not None else "-"}: {num}/{den} ~ {num/den:.6f}')
print('weakest strips:',sorted(strips,key=lambda x:x[1])[:4])
