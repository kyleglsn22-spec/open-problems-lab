import random, collections, sys, itertools
from clib import *
from conf_census import rand_cubic, connected, inv
from addedges import all_min_transversals
rng=random.Random(7)
ext={}  # extremal cubic classes
for v,need,N in ((11,5,6000),(13,6,60000)):
    seen=set()
    for it in range(N):
        E=rand_cubic(v,rng)
        if not connected(v,E): continue
        k=inv(v,E)
        if k in seen: continue
        seen.add(k)
        if has_f7(E) or has_q8(E): continue
        if tau(E)==need: ext.setdefault(v,[]).append(sorted(E))
    print(v,'classes seen',len(seen),'extremal',len(ext.get(v,[])))
good={}
for v in ext:
    for ci,E in enumerate(ext[v]):
        t=tau(E); r=rank(E)
        MT=all_min_transversals(v,E,t)
        # edge criticality & sub-hypergraph check of A'_ext
        crit=[tau(E[:i]+E[i+1:]) for i in range(len(E))]
        subg=[9*tau(E[:i]+E[i+1:])-3*v-2*(len(E)-1)+rank(E[:i]+E[i+1:]) for i in range(len(E))]
        ports=[]
        for e in E:
            for c in e:
                others=[a for a in e if a!=c]
                if not any((T>>c&1) and any(T>>a&1 for a in others) for T in MT): ports.append((e,c))
        print('v',v,'class',ci,'tau',t,'rank',r,'g',9*t-5*v+r,'#minT',len(MT),'edge-del taus',sorted(collections.Counter(crit).items()),'max g of H-e',max(subg),'ports(e,c):',len(ports))
        good[(v,ci)]=ports
# try gluing by switch
for (k1,p1),(k2,p2) in itertools.combinations_with_replacement(sorted(good.items()),2):
    if not p1 or not p2: continue
    v1,c1=k1; v2,c2=k2; E1=ext[v1][c1]; E2=ext[v2][c2]
    for (e,c) in p1[:3]:
        for (f,z) in p2[:3]:
            a,b=[u for u in e if u!=c]; x,y=[u+v1 for u in f if u!=z]
            F=[g for g in E1 if g!=e]+[tuple(u+v1 for u in g) for g in E2 if g!=f]+[tuple(sorted((a,b,z+v1))),tuple(sorted((x,y,c)))]
            n=v1+v2; t=tau(F); r=rank(F); gg=9*t-3*n-2*len(F)+r
            print('glue',k1,k2,'n',n,'m',len(F),'tau',t,'rank',r,'A_ext g',gg,'CONF excess 9tau-4v',9*t-4*n,'lin',linear(F),'f7',has_f7(F),'q8',has_q8(F))
            if gg>0 and linear(F) and not has_f7(F) and not has_q8(F): print('*** A_ext VIOLATION',F)
