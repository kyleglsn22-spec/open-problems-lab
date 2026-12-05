# (G) Claim 4.6 main case (deg r = 3): H' = H3 - r is tight, so H' = iso edges + X9s.
# Rebuild H and check that H is not a counterexample (slack >= 2), or is invalid.
import itertools, sys, collections, subprocess
P=subprocess.Popen(['./hitk'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def hitk(H,k):
    P.stdin.write(f"{len(H)} {k} "+' '.join(f'{a} {b} {c}' for a,b,c in H)+'\n'); P.stdin.flush(); return P.stdout.readline().strip()=='1'
import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')); from hg import tau, f7free, linear, no3reg
X91=[(0,1,2),(1,3,4),(1,5,6),(3,5,2),(4,6,7),(8,0,7),(8,3,6),(8,4,5)]
X92=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,7,8),(3,6,7),(4,5,8)]
ED=[(0,1,2)]
COMPS=[ED,X91,X92]
def has3reg(E):
    core=[tuple(e) for e in no3reg(E)]
    if not core: return False
    for r in range(1,len(core)+1):
        for S in itertools.combinations(core,r):
            d=collections.Counter(v for e in S for v in e)
            if all(x==3 for x in d.values()): return True
    return False
bad=[]; checked=0
for k in map(int,sys.argv[1:]):
  for ms in itertools.combinations_with_replacement(range(3),k):
    Hp=[]; off=0; comp={}
    for ci,c in enumerate(ms):
        for e in COMPS[c]: Hp.append(tuple(sorted(v+off for v in e)))
        for v in set(x for e in COMPS[c] for x in e): comp[v+off]=ci
        off+=9 if c else 3
    Vp=sorted(comp)
    for S0 in Hp:
      for lp in Hp:
        if set(S0)&set(lp): continue
        Tc=[v for v in Vp if v not in S0 and v not in lp]   # off = new isolated point
        for perm in itertools.permutations(lp):
          rl=[(off+1,S0[i],perm[i]) for i in range(3)]   # r = off+1
          for T in Tc:
            S4=list(S0)+[T]
            for a1 in itertools.combinations(S4,2):
              a2=tuple(v for v in S4 if v not in a1)
              if a1>a2: continue
              x,v1,v2=off+2,off+3,off+4
              H=[e for e in Hp if e!=S0]+[(x,v1,v2),tuple(sorted((v1,)+a1)),tuple(sorted((v2,)+a2))]+[tuple(sorted(e)) for e in rl]
              # every component of H' must be touched (H connected)
              touched=set(comp[v] for e in H for v in e if v in comp and any(w>=off for w in e))
              if len(touched)<len(ms): continue
              checked+=1
              tp=sum(4 if c else 1 for c in ms)
              if hitk(H,tp+1): continue
              if not linear(H): continue
              if not f7free(H) or has3reg(H): continue
              V=set(v for e in H for v in e); n=len(V); mm=len(H)
              assert 4*n+3*mm==15*tp+31, (n,mm,tp)
              bad.append((ms,H))
print("checked",checked,"potential counterexamples",len(bad))
for b in bad[:10]: print(b)
