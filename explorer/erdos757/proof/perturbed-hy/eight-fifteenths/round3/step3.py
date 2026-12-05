# (G) claim4_end: delete g in S0 with H3-degree 3. H' = H3 - g tight = iso edges + X9s.
import itertools, sys, collections, subprocess
import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')); from hg import f7free, linear, no3reg
P=subprocess.Popen(['./hitk'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def hitk(H,k):
    P.stdin.write(f"{len(H)} {k} "+' '.join(f'{a} {b} {c}' for a,b,c in H)+'\n'); P.stdin.flush(); return P.stdout.readline().strip()=='1'
X91=[(0,1,2),(1,3,4),(1,5,6),(3,5,2),(4,6,7),(8,0,7),(8,3,6),(8,4,5)]
X92=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,7,8),(3,6,7),(4,5,8)]
ED=[(0,1,2)]; COMPS=[ED,X91,X92]
def has3reg(E):
    core=[tuple(e) for e in no3reg(E)]
    if not core: return False
    for r in range(1,len(core)+1):
        for S in itertools.combinations(core,r):
            d=collections.Counter(v for e in S for v in e)
            if all(x==3 for x in d.values()): return True
    return False
def build(ms):
    Hp=[]; off=0; comp={}
    for ci,c in enumerate(ms):
        for e in COMPS[c]: Hp.append(tuple(sorted(v+off for v in e)))
        for v in set(x for e in COMPS[c] for x in e): comp[v+off]=ci
        off+=9 if c else 3
    return Hp,comp,off
bad=[]; checked=0
K=int(sys.argv[1])
for cR in (1,2):
 for rest in itertools.combinations_with_replacement(range(3),K):
  ms=(cR,)+rest
  Hp,comp,off=build(ms); Vp=sorted(comp)
  CR=[e for e in Hp if comp[e[0]]==0]
  # pattern in C_R: edges A={r,s2,l2}, B={r,s3,l3}, L={l1,l2,l3}
  for A,B in itertools.permutations(CR,2):
    r=set(A)&set(B)
    if len(r)!=1: continue
    r=r.pop()
    for Lp in CR:
      if Lp in (A,B) or r in Lp: continue
      la=set(Lp)&set(A); lb=set(Lp)&set(B)
      if len(la)!=1 or len(lb)!=1: continue
      l2=la.pop(); l3=lb.pop(); l1=(set(Lp)-{l2,l3}).pop()
      s2=(set(A)-{r,l2}).pop(); s3=(set(B)-{r,l3}).pop()
      g,x,v1,v2=off,off+1,off+2,off+3
      others=[v for v in Vp]
      for T in others:
        if T in (g,s2,s3): continue
        for p,q in itertools.combinations(others,2):
          S4=[g,s2,s3,T]
          for a1 in itertools.combinations(S4,2):
            a2=tuple(v for v in S4 if v not in a1)
            if a1>a2: continue
            H=[e for e in Hp]+[(x,v1,v2),tuple(sorted((v1,)+a1)),tuple(sorted((v2,)+a2)),tuple(sorted((r,g,l1))),tuple(sorted((g,p,q)))]
            touched=set(comp[v] for e in H for v in e if v in comp and any(w>=off for w in e))
            if len(touched)<len(ms): continue
            checked+=1
            tp=sum(4 if c else 1 for c in ms)
            if hitk(H,tp+1): continue
            if not linear(H): continue
            if not f7free(H) or has3reg(H): continue
            bad.append((ms,H))
print("K",K,"checked",checked,"potential counterexamples",len(bad))
for b in bad[:10]: print(b)
