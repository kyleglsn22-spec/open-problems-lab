# (L) at Claim 4.3: H2 tight => H2 = {x,s1,s2} + H2' (iso edges, X9s); E = H2' + x,v1,v2,s1,s2 + 4 edges.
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
found=collections.Counter(); checked=0
for k in (1,2,3):
  for ms in itertools.combinations_with_replacement(range(3),k):
    Hp,comp,off=build(ms); Vp=sorted(comp)
    deg=collections.Counter(v for e in Hp for v in e)
    cand=[u for u in Vp if deg[u]<=2]
    tp=sum(4 if c else 1 for c in ms)
    x,v1,v2,s1,s2=range(off,off+5)
    for s3,s4,t in itertools.permutations(cand,3):
        if s3>s4: continue
        if len(set(comp[u] for u in (s3,s4,t)))<k: continue
        H=Hp+[(x,v1,v2),tuple(sorted((v1,s1,s3))),tuple(sorted((v2,s2,s4))),tuple(sorted((s1,s2,t)))]
        checked+=1
        if hitk(H,tp+1): continue
        if not linear(H) or not f7free(H) or has3reg(H): continue
        dd=collections.Counter(u for e in H for u in e)
        found[(ms,tuple(sorted(dd.values())))]+=1
print("checked",checked)
for f,c in sorted(found.items()): print(f,c)
