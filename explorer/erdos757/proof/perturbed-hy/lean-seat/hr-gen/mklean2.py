import json,sys
from itertools import combinations
W=json.load(open('W.json'))
F7L=[{0,1,2},{0,3,4},{0,5,6},{1,3,5},{2,4,6}]
def fs(t): return "{" + ", ".join(str(i) for i in t) + "}" if t else "∅"
hdr=open('HrTable.lean').read().split("\nlemma hr_check_")[0]
out=[hdr]
names=[]
for key,ws in W.items():
    k,l,n=eval(key)
    emb = "emb7" if n==10 else "emb11"
    T = f"Fin {n}"
    poolset = sorted(F7L[l]) + ([10] if n==11 else [])
    outset = f"(Mp {k}).image {emb}" if n==10 else f"insert 10 ((Mp {k}).image {emb})"
    wl = "[" + ", ".join(f"(({fs(Q)} : Finset ({T})), ({fs(X)} : Finset ({T})))" for Q,X in ws) + "]"
    for A1 in combinations(poolset,2):
        nm=f"hr_check_{k}_{l}_{n}_{A1[0]}_{A1[1]}"
        names.append((k,l,n,A1,nm))
        pool = f"(F7L {l}).image {emb}" if n==10 else f"insert 10 ((F7L {l}).image {emb})"
        out.append(f"""
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma {nm} : ∀ A₂ ∈ ({pool}).powersetCard 2,
    ∀ pos ∈ ({outset}).powerset, HrValid{n} {k} {l} ({fs(A1)} : Finset ({T})) A₂ pos →
      ∃ w ∈ ({wl} : List (Finset ({T}) × Finset ({T}))),
        LocalCheck (hrL {emb} 7 8 9 {l} ({fs(A1)} : Finset ({T})) A₂) pos pos w.1 w.2 := by
  decide +kernel
""")
out.append("\nend OpenProblemsLab.HYd\n")
open('HrTable2.lean','w').write("".join(out))
json.dump(names,open('names.json','w'))
print(len(names))
