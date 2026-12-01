# For cube16.txt: choose d layers (distinct residues), force the corner column (new x, new y) to one colour (both colours tried), test (1,1,0) on 17x17xd.
import sys, itertools, numpy as np, random
from pysat.solvers import Cadical153
s=''.join(ch for ch in open(''+__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','cube16.txt')+'').read() if ch in '01')
c=np.array([int(ch) for ch in s[:4096]]).reshape(16,16,16)
d=int(sys.argv[1]); random.seed(1)
def test(Z,col):
    sub=c[:,:,Z]; vid={}
    def lit(x,y,z):
        if x<16 and y<16: return ('c',int(sub[x,y,z]))
        k=(x,y,z)
        if k not in vid: vid[k]=len(vid)+1
        return ('v',vid[k])
    cls=[]
    for xs in itertools.combinations(range(17),2):
      for ys in itertools.combinations(range(17),2):
        if xs[1]<16 and ys[1]<16: continue
        for zs in itertools.combinations(range(d),2):
          L=[lit(x,y,z) for x in xs for y in ys for z in zs]
          fx=[v for t,v in L if t=='c']; vs=[v for t,v in L if t=='v']
          for g in (0,1):
            if any(f!=g for f in fx): continue
            sg=1 if g else -1; cls.append([-sg*v for v in vs])
    for z in range(d):
        v=lit(16,16,z)[1]; cls.append([v if col else -v])
    return Cadical153(bootstrap_with=cls).solve()
res=[]
for Z in random.sample(list(itertools.combinations(range(8),d)),min(20,len(list(itertools.combinations(range(8),d))))):
    for col in (0,1):
        res.append(test(list(Z),col))
print('d',d,'SAT count',sum(res),'of',len(res))
