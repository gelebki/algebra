from check3 import check
import check2, random
i=30; D=2**i; B=600034713267865034226469569; rng=random.Random(11)
found=[]
for _ in range(400):
    n=rng.randrange(800*D**3,830*D**3)
    assert n>B
    if check(n,i) is None and check2.check(n,D,A=range(-8,6),J=12)[0] is None:
        found.append(n)
        if len(found)>=3: break
print(len(found), found)
