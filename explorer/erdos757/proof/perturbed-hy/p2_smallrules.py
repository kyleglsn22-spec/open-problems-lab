"""Gadget-only rules for P2: picture = gadget G (class rep) with the leaf 7 pos; x and its edges are outside.
Rule (X, J): for every set P with 7 in P and P ⊆ {7} ∪ J (P = vertices with an outside edge; each has room),
deleting X has conservative drop >= 0. Vertices of the attaching line with room are 'may' (worst case handled).
Inner vertices outside J have no outside edge. Then for each placement in p2_table, check some rule's J contains
all inner vertices hit by x's edges."""
import itertools, re, ast
from collections import defaultdict
import p2_cert as c
c.DIV=3
reps=[(0,0,1,(0,3,4)),(0,0,1,(1,3,5)),(0,0,1,(2,4,6)),(3,1,3,(0,1,2)),(3,1,3,(0,5,6)),(3,1,3,(2,4,6))]
need=defaultdict(set)
for line in open('p2_table.txt'):
    m=re.match(r"class=(\d),(\d),(\d),(\(.*?\)) xedges=(\[.*?\]\])",line)
    cls=(int(m[1]),int(m[2]),int(m[3]),ast.literal_eval(m[4]))
    xe=ast.literal_eval(m[5])
    need[cls].add(frozenset(v for e in xe for v in e if v<10 and v!=7 and v not in cls[3]))
for cls in reps:
    l,a,b,ft=cls; G=c.gadget(l,a,b); f=set(ft)
    dg={v:sum(v in e for e in G) for v in range(10)}
    inner_room=[v for v in range(10) if v not in f and dg[v]<3 and v!=7]
    froom=[v for v in f if dg[v]<3]
    def valid(X,J):
        for k in range(len(J)+1):
            for P in itertools.combinations(J,k):
                c.MAY=set(froom)
                if c.drop_lb(G,{v:1 for v in (7,)+P},X)<0: return False
        return True
    cands=[X for k in range(1,5) for X in itertools.combinations(range(10),k)]
    Js=[J for k in range(len(inner_room)+1) for J in itertools.combinations(inner_room,k)]
    maxJ={}
    for X in cands:
        good=[J for J in Js if valid(X,J)]
        # keep maximal
        mx=[J for J in good if not any(set(J)<set(K) for K in good)]
        if mx: maxJ[X]=mx
    hits=need[cls]
    unc=[h for h in hits if not any(h<=set(J) for mx in maxJ.values() for J in mx)]
    # greedy small rule list
    rules=[]; rem=set(hits)-set(unc)
    while rem:
        X,J=max(((X,J) for X,mx in maxJ.items() for J in mx), key=lambda t: sum(1 for h in rem if h<=set(t[1])))
        cov={h for h in rem if h<=set(J)}
        rules.append((X,J,len(cov))); rem-=cov
    print(cls,'hit patterns',len(hits),'rules',len(rules),'uncovered patterns',len(unc),flush=True)
    for r in rules: print('   delete',r[0],'if x-edges hit inner vertices only in',r[1],'(',r[2],'patterns)')
    for u in sorted(unc,key=len)[:8]: print('   UNCOVERED hit set',sorted(u))
