import itertools
import p2_cert as c
F7L=c.F7L
pairs=[]
for l in range(5):
  for a in F7L[l]:
    for b in F7L[l]:
      if a==b: continue
      G=c.gadget(l,a,b)
      for f in G:
        if not f&{7,8,9}: pairs.append(((l,a,b),frozenset(G),f))
def relabel(G,f,s):
    return (frozenset(frozenset(s[v] for v in e) for e in G), frozenset(s[v] for v in f))
perms=[]
for p in itertools.permutations(range(7)):
    for q in ((8,9),(9,8)):
        s=dict(zip(range(7),p)); s[7]=7; s[8],s[9]=q; perms.append(s)
classes={}
for key,G,f in pairs:
    found=None
    for rep,(G0,f0) in classes.items():
        for s in perms:
            if relabel(G,f,s)==(G0,f0): found=rep; break
        if found: break
    if not found: classes[key+(tuple(sorted(f)),)]=(G,f)
print(len(pairs),'pairs ->',len(classes),'classes')
for rep,(G,f) in classes.items():
    aut=[s for s in perms if relabel(G,f,s)==(G,f)]
    print(rep,'|Aut|',len(aut))
