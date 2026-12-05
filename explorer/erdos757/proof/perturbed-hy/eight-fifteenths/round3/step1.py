# (G) Claim 4.4 H3_K: H3 = H - {v1,v2} + S0 has a 3-regular sub F (containing S0); delete s in S0 (H-degree 3).
# H' = H - {x,v1,v2,s} is tight = iso edges + X9s.  F' = F - {S0,e1,e2} lies in X9 comps of H'.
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
def subs6(X):  # min-degree-2 subsets of X with 6 degree-2 vertices
    out=[]
    for r in range(1,9):
        for S in itertools.combinations(X,r):
            d=collections.Counter(v for e in S for v in e)
            if all(x>=2 for x in d.values()) and sum(1 for x in d.values() if x==2)==6:
                out.append(sorted(v for v in d if d[v]==2))
    return out
configs=[]  # (ms, special6)
for c in (1,2):
    for extra in [()]+[(t,) for t in range(3)]:
        ms=(c,)+extra; Hp,comp,off=build(ms)
        for sp in subs6(COMPS[c]): configs.append((ms,sp))
for c1,c2 in itertools.combinations_with_replacement((1,2),2):
    for extra in [()]+[(t,) for t in range(3)]:
        ms=(c1,c2)+extra
        d2=lambda X:[v for v in range(9) if sum(v in e for e in X)==2]
        sp=d2(COMPS[c1])+[v+9 for v in d2(COMPS[c2])]
        configs.append((ms,sp))
bad=[]; checked=0
for ms,sp in configs:
    Hp,comp,off=build(ms); Vp=sorted(comp)
    s,x,v1,v2=off,off+1,off+2,off+3
    tp=sum(4 if c else 1 for c in ms)
    for s23 in itertools.combinations(sp,2):
        rest=[v for v in sp if v not in s23]
        a=rest[0]
        for b in rest[1:]:
            e1=(a,b); e2=tuple(v for v in rest if v not in e1)
            for T in Vp:
                if T in s23: continue
                S4=[s,s23[0],s23[1],T]
                for a1 in itertools.combinations(S4,2):
                    a2=tuple(v for v in S4 if v not in a1)
                    if a1>a2: continue
                    H=Hp+[(x,v1,v2),tuple(sorted((v1,)+a1)),tuple(sorted((v2,)+a2)),tuple(sorted((s,)+e1)),tuple(sorted((s,)+e2))]
                    touched=set(comp[v] for e in H for v in e if v in comp and any(w>=off for w in e))
                    if len(touched)<len(ms): continue
                    checked+=1
                    if hitk(H,tp+1): continue
                    if not linear(H) or not f7free(H) or has3reg(H): continue
                    H3=[e for e in H if v1 not in e and v2 not in e]+[tuple(sorted((s,)+s23))]
                    if not has3reg(H3): continue
                    bad.append((ms,H))
print("configs",len(configs),"checked",checked,"potential counterexamples",len(bad))
for b in bad[:10]: print(b)
