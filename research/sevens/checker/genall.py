import sys
from gen import chunk, lean_chunk, lean_assembly
from concurrent.futures import ProcessPoolExecutor
w=int(sys.argv[1]); per_file=int(sys.argv[2]); tag=sys.argv[3]
qs=[(q,min(q+w,1400)) for q in range(0,1400,w)]
def f(x): return chunk(*x)
if __name__=='__main__':
    with ProcessPoolExecutor(8) as ex: res=list(ex.map(f,qs))
    out='/home/user/algebra/lean/Proofs/Uniform/Cert/'
    files=[]; total=0; info=[]
    for k in range(0,len(qs),per_file):
        name=f'{tag}_{k//per_file}'
        body='import Proofs.Uniform.MaskCheck\n\nnamespace Tetrahedral\nopen Simplex\n\n'
        for (q0,q1),(L,C) in zip(qs[k:k+per_file],res[k:k+per_file]):
            body+=lean_chunk(f'{tag}_c{q0}',q0,q1,L,C)+'\n'; total+=(q1-q0)*C; info.append((q0,q1,C))
        open(out+name+'.lean','w').write(body+'end Tetrahedral\n'); files.append(name)
    open(out+f'../{tag}Band.lean','w').write(lean_assembly(f'band_{tag}',files,info,tag))
    import json; json.dump({'w':w,'chunks':info,'files':files,'total':total},open(f'{tag}.json','w'))
    print('total',total,'/',1400*16*2**20,'=',total/(1400*16*2**20))
    print('weakest', sorted(info,key=lambda x:x[2])[:3])
