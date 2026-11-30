# Greedy: find a small sub-box (rows X, cols Y, layers Z) of the core such that extension by one new x and one new y stays UNSAT.
import sys, itertools, numpy as np, random
from pysat.solvers import Cadical153
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from cube_ext import load
def unsat(c, X, Y, Z):
    # core cells c[X][:,Y][:,:,Z]; new x row 'N', new y col 'N'
    sub=c[np.ix_(X,Y,Z)]; a,b,d=sub.shape
    vid={}
    def lit(x,y,z):
        if x<a and y<b: return ('c',int(sub[x,y,z]))
        k=(x,y,z)
        if k not in vid: vid[k]=len(vid)+1
        return ('v',vid[k])
    cls=[]
    for xs in itertools.combinations(range(a+1),2):
      for ys in itertools.combinations(range(b+1),2):
        if xs[1]<a and ys[1]<b: continue
        for zs in itertools.combinations(range(d),2):
          L=[lit(x,y,z) for x in xs for y in ys for z in zs]
          fx=[v for t,v in L if t=='c']; vs=[v for t,v in L if t=='v']
          for g in (0,1):
            if any(f!=g for f in fx): continue
            s=1 if g else -1; cls.append([-s*v for v in vs])
    S=Cadical153(bootstrap_with=cls); return not S.solve()
c=load(sys.argv[1],16); random.seed(int(sys.argv[2]))
X=list(range(16));Y=list(range(16));Z=list(range(16))
assert unsat(c,X,Y,Z)
for which in random.sample([('X',i) for i in range(16)]+[('Y',i) for i in range(16)]+[('Z',i) for i in range(16)],48):
    D={'X':X,'Y':Y,'Z':Z}; L=D[which[0]]
    if which[1] not in L: continue
    L2=[v for v in L if v!=which[1]]
    args={'X':X,'Y':Y,'Z':Z}; args[which[0]]=L2
    if unsat(c,args['X'],args['Y'],args['Z']): D[which[0]][:]=L2
print('X',X,'Y',Y,'Z',Z)
