# orbits of 5x7 8-rectangle layers under row perms x col perms x complement
import itertools
L=set()
for line in open('L8.txt'):
    R=tuple(map(int,line.split())); L.add(R); L.add(tuple(127^r for r in R))
def colperm(R,p): return tuple(sum(((r>>i)&1)<<p[i] for i in range(7)) for r in R)
gens=[lambda R:(R[1],R[0])+R[2:], lambda R:R[1:]+R[:1],
      lambda R:colperm(R,[1,0,2,3,4,5,6]), lambda R:colperm(R,[1,2,3,4,5,6,0]),
      lambda R:tuple(127^r for r in R)]
seen=set();reps=[]
for R in L:
    if R in seen: continue
    orb={R};st=[R]
    while st:
        x=st.pop()
        for g in gens:
            y=g(x)
            if y not in orb: orb.add(y);st.append(y)
    seen|=orb;reps.append((len(orb),R))
reps.sort(reverse=True)
print(len(L),len(reps));[print(n,R) for n,R in reps]
import json;json.dump([R for n,R in reps],open('reps.json','w'))
