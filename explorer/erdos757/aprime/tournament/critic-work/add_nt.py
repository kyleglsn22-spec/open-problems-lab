import gzip, sys, time, collections
from clib import *
from addedges import try_H
NT=(__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../../tight/results/near_tight_classes.log.gz')
lo,hi,part,nparts,J=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
T=float(sys.argv[6])
t0=time.time(); hist=collections.Counter(); i=0; done=0
def report(*a): print(*a,flush=True)
for line in gzip.open(NT,'rt'):
    if not line.startswith('CLASS'): continue
    head,rest=line.split(')',1); cell=tuple(int(x) for x in head.split('(')[1].split(','))
    if not lo<=cell[0]<=hi: continue
    i+=1
    if i%nparts!=part: continue
    E=[tuple(int(x) for x in t.split('.')) for t in rest.split() if '.' in t]
    if has_q8(E) or has_f7(E): continue
    if time.time()-t0>T: hist['timeout-skipped']+=1; continue
    n=cell[0]; s0=3*n+len(E)-9*cell[2]
    b=try_H(n,E,J,report); hist[(cell,s0,b)]+=1; done+=1
print('range',lo,hi,'part',part,'done',done,'time %.0f'%(time.time()-t0))
for k in sorted(hist,key=str): print('  cell,slack,best ext-slack after <=J additions:',k,hist[k])
