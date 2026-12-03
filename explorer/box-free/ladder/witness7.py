import itertools, random, sys
from pysat.solvers import Solver
src=sys.argv[1]; s=''.join(ch for ch in open(src).read() if ch in '01')
C=lambda x,y,z:int(s[(x*16+y)*16+z])
random.seed(1)
for t in range(200):
  L=sorted(random.sample(range(16),7)); m=7; v=lambda x,y,z:(x*17+y)*m+z+1; cl=[]
  for X in itertools.combinations(range(17),2):
    for Y in itertools.combinations(range(17),2):
      for Z in itertools.combinations(range(m),2):
        q=[v(x,y,z) for x in X for y in Y for z in Z]; cl+=[q,[-u for u in q]]
  for x in range(16):
    for y in range(16):
      for i,z in enumerate(L): cl.append([v(x,y,i) if C(x,y,z) else -v(x,y,i)])
  S=Solver(name='cadical195',bootstrap_with=cl)
  if S.solve():
    M=set(l for l in S.get_model() if l>0)
    A=[[[1 if v(x,y,z) in M else 0 for z in range(m)] for y in range(17)] for x in range(17)]
    break
# independent check
bad=0
for X in itertools.combinations(range(17),2):
  for Y in itertools.combinations(range(17),2):
    for Z in itertools.combinations(range(7),2):
      if len({A[x][y][z] for x in X for y in Y for z in Z})==1: bad+=1
print('layers',L,'boxes',bad)
with open('box17x17x7.txt','w') as f:
  f.write('# box-free 17 x 17 x 7 colouring; line x*17+y gives the 7 colours along z. Seed: 16x16 core = layers %s of %s\n'%(L,src.split('/')[-1]))
  for x in range(17):
    for y in range(17): f.write(''.join(map(str,A[x][y]))+'\n')
