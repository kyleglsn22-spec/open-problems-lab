"""P2 table for Lean: one line per local picture (class rep (l,a,b,f), x's edges, pos set, may set) with a deletion X
and its conservative drop (need >= 0). Model: new vertices of x's edges have >= 1 outside edge (pos); attaching-line
vertices with room 'may' have outside edges (worst case none, never counted as dying). If the may-model gives no
X with |X| <= 6, the picture is split over the exact pos subsets of the attaching-line vertices."""
import itertools
import p2_cert as c
c.DIV=3
reps=[(0,0,1,(0,3,4)),(0,0,1,(1,3,5)),(0,0,1,(2,4,6)),(3,1,3,(0,1,2)),(3,1,3,(0,5,6)),(3,1,3,(2,4,6))]
out=open('p2_table.txt','w'); n=0; worst=None; split=0
for (l,a,b,ft) in reps:
    G=c.gadget(l,a,b); f=frozenset(ft)
    dg={v:sum(v in e for e in G) for v in range(10)}
    x=50
    in2=[v for v in range(10) if v not in f and dg[v]==2 and v!=7]
    fb=[v for v in f if dg[v]<3]; slots=in2+fb
    seen=set()
    for w,p,s,q,t in itertools.product([11]+slots,[12]+slots,[14]+slots,[13]+slots,[15]+slots):
        e2=frozenset({x,p,q}); e3=frozenset({x,s,t})
        if (q!=13 and (p==12 or p>q)) or (t!=15 and (s==14 or s>t)): continue
        E=list(G)+[frozenset({7,x,w}),e2,e3]
        if any(len(e&g)>1 for e,g in itertools.combinations(E,2)): continue
        D={}
        for e in E:
            for v in e: D[v]=D.get(v,0)+1
        if max(D.values())>3: continue
        key=(w,frozenset([e2,e3]))
        if key in seen: continue
        seen.add(key)
        news=[v for v in (11,12,13,14,15) if v in D]
        roomf=[v for v in f if D[v]<3]
        xe=sorted(sorted(e) for e in E[7:])
        c.MAY=set(roomf); bv=c.best(E,{v:1 for v in news})
        if bv[0]>=0:
            out.write(f"class={l},{a},{b},{ft} xedges={xe} pos={news} may={roomf} X={bv[1]} drop={bv[0]}\n"); n+=1
            worst=bv[0] if worst is None else min(worst,bv[0])
        else:
            c.MAY=set()
            for k in range(len(roomf)+1):
                for P in itertools.combinations(roomf,k):
                    od={v:1 for v in news+list(P)}
                    bv=c.best(E,od)
                    assert bv[0]>=0
                    out.write(f"class={l},{a},{b},{ft} xedges={xe} pos={sorted(od)} may=[] X={bv[1]} drop={bv[0]}\n"); n+=1; split+=1
                    worst=min(worst,bv[0])
print('lines',n,'split lines',split,'worst',worst)
