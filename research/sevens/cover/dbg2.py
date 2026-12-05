import sys, time, signal
import tree2, geo2
from geo2 import *
cells=list(roots_cells(Fr(935),Fr(937)))
G=cells[int(sys.argv[1])]
print(G)
def handler(sig,frm):
    print('TIMEOUT',GST,tree2.DST); sys.exit(0)
signal.signal(signal.SIGALRM,handler); signal.alarm(int(sys.argv[2]))
r=gsolve(G)
def count(t):
    if t[0]=='gsplit': return sum(count(x) for x in t[2])
    return 1
print('solved geometry leaves',count(r),GST,tree2.DST)
