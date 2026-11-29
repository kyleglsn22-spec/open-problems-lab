import itertools, json
from chk3 import gadget
F7L=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(2,4,6)]
pairs=[]
for l in range(5):
  for a in F7L[l]:
    for b in F7L[l]:
      if a==b: continue
      G=gadget(l,a,b)
      for f in G:
        if 7 in f: continue
        pairs.append((l,a,b,tuple(sorted(f))))
def find(src,dst):
  G1=set(gadget(*src[:3])); f1=frozenset(src[3])
  G2=set(gadget(*dst[:3])); f2=frozenset(dst[3])
  rest=[0,1,2,3,4,5,6]
  for p89 in [(8,9),(9,8)]:
    for perm in itertools.permutations(rest):
      s={7:7,8:p89[0],9:p89[1]}
      for i,v in enumerate(rest): s[v]=perm[i]
      if frozenset(s[v] for v in f1)!=f2: continue
      if {frozenset(s[v] for v in e) for e in G1}==G2: return s
  return None
reps=[]; assign={}
for p in pairs:
  for r in reps:
    s=find(p,r)
    if s: assign[p]=(r,s); break
  else:
    reps.append(p); assign[p]=(p,{i:i for i in range(10)})
print(len(reps),reps)
json.dump({'reps':reps,'assign':[[list(p[:3])+[list(p[3])],list(r[:3])+[list(r[3])],[s[i] for i in range(10)]] for p,(r,s) in assign.items()]},open('iso2.json','w'))
