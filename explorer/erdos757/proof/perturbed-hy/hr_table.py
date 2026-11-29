"""Claim 4.6 Hr cases (c),(d),(e): every local configuration and a deletion set X with its conservative drop
(drop - 17000|X|, need >= S = 1021). Names: F7 copy g0..g6 = 0..6, centre r = 0, centre lines 012, 034, 056,
non-centre lines 135, 246. x = 10, v1 = 11, v2 = 12, z = 13 (the fourth vertex of S when |S| = 4).
outdeg = number of edges outside the listed ones at a boundary vertex (only M' = 246 and z can have them)."""
import itertools
import p2_cert as c
c.DIV=2
x,v1,v2,z=10,11,12,13
def run(name,base,S0,closed_ok):
    cfgs=[]
    for a,b in itertools.permutations(S0,2):
        cc=[v for v in S0 if v not in (a,b)][0]
        for zz in [z]+[v for v in range(7) if v not in S0]:
            cfgs.append([frozenset({v1,a,b}),frozenset({v2,cc,zz})])
            cfgs.append([frozenset({v1,a,zz}),frozenset({v2,b,cc})])
    seen=set()
    for ee in cfgs:
        E=base+[frozenset({x,v1,v2})]+ee
        key=frozenset(E)
        if key in seen: continue
        seen.add(key)
        if any(len(p&q)>1 for p,q in itertools.combinations(E,2)): continue
        D={}
        for e in E:
            for v in e: D[v]=D.get(v,0)+1
        if max(D.values())>3: continue
        M=[1,3,5]
        # r and M's vertices have degree 2 in H3 (r: 3); H3 = H - {v1,v2} + S0
        def d3(v): return D[v]-sum(v in e for e in ee)+(1 if v in S0 else 0)
        if d3(0)!=3 or any(d3(v)!=2 for v in M): continue
        bvs=[v for v in sorted(D) if v in (2,4,6,z) and D[v]<3]   # r and the vertices of M (=1,3,5) have degree 2 in H3: no outside edges
        for od in itertools.product(*[[0,1] if D[v]==2 else [1,2] for v in bvs]):
            outdeg={v:k for v,k in zip(bvs,od) if k}
            if any(D[v]+outdeg.get(v,0)<2 for v in D if v not in (x,)): continue
            if not outdeg:
                V=set().union(*E); t=next(k for k in range(11) if any(all(set(T)&e for e in E) for T in itertools.combinations(V,k)))
                print(name,'e1,e2 =',[sorted(e) for e in ee],'CLOSED n,m,tau =',len(V),len(E),t,'slack',4009*len(V)+3990*len(E)-17000*t); continue
            bv=c.best(E,outdeg,kmax=6)
            print(name,'e1,e2 =',[sorted(e) for e in ee],'outdeg',outdeg,'X =',bv[1],'drop',bv[0])
run('(c) S0=M=135, M\'=246 real:',[frozenset(s) for s in [(0,1,2),(0,3,4),(0,5,6),(2,4,6)]],[1,3,5],False)
run('(d) S0=M\'=246, M=135 real:',[frozenset(s) for s in [(0,1,2),(0,3,4),(0,5,6),(1,3,5)]],[2,4,6],True)
run('(e) S0=012 centre, 135 and 246 real:',[frozenset(s) for s in [(0,3,4),(0,5,6),(1,3,5),(2,4,6)]],[0,1,2],True)
