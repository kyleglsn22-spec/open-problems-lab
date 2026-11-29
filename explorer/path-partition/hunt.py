#!/usr/bin/env python3
"""Helper searches for the path-partition problem (QUEUE.md tasks). Version 1.

Every mode writes one JSON line per unit (a seed or a base) to the log given by --log, and skips units already
in that log, so an interrupted chunk is resumed by running the same command again.

  python3 hunt.py selftest
  python3 hunt.py kn-split  --extra E --seeds A-B --iters N --log logs/kn-split-E-A-B.jsonl
  python3 hunt.py bip-below --m M     --seeds A-B --iters N --log logs/bip-below-M-A-B.jsonl
  python3 hunt.py k8        --shard I/N --tl 20             --log logs/k8-I-of-N.jsonl

kn-split : K_n. Start from PP-1 (64 vertices) and split E random classes into two (a new class that copies the
           old one), then a reduction local search over sizes, base edge colours and inside colours, keeping a
           certificate that 4 paths do not suffice (knrelax.py, valid for every base colouring). HIT = below 64.
bip-below: K_{n,n}. Start from PP-2 (n = 48) with M left classes (M = 4: the PP-2 classes; M = 5: plus one empty
           class), right types arbitrary colour vectors; reduction local search keeping a certificate that 7 paths
           do not suffice (bipartite/bprelax.py). HIT = below 48.
k8       : K_n, every 4-colouring of K_8 whose colour classes are disjoint cliques (enumcl.py), random blow-up
           search with gen.py's method (wall-clock limit per base). HIT = any 5-path blow-up below 64.
Needs: python3 >= 3.10, numpy, scipy >= 1.9.
"""
import sys, os, json, time, random, itertools, argparse
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE); sys.path.insert(0,os.path.join(HERE,'bipartite'))
VERSION='hunt.py v1'
import knrelax, bprelax, fam

def done_units(log):
    out=set()
    if os.path.exists(log):
        for line in open(log):
            line=line.strip()
            if line:
                try: out.add(json.loads(line)['unit'])
                except Exception: pass
    return out
def emit(log,rec):
    rec['version']=VERSION
    with open(log,'a') as f: f.write(json.dumps(rec)+'\n')
    print(json.dumps(rec),flush=True)
def seedrange(s):
    a,b=s.split('-'); return range(int(a),int(b)+1)

PP1_SIZES=[4,17,4,1,1,4,1,22,10]; PP1_IC=[0,0,1,2,3,1,1,2,3]

def kn_split(extra,seed,iters):
    rng=random.Random(1000*extra+seed); m=9+extra
    sizes=list(PP1_SIZES); ic=list(PP1_IC); col=dict(knrelax.AG); parent=list(range(9))
    for e in range(extra):
        P=rng.choice([X for X in range(9) if sizes[X]>1]); new=9+e; parent.append(P)
        for Y in range(new):
            c=ic[P] if parent[Y]==P else col[(min(P,parent[Y]),max(P,parent[Y]))]
            col[(Y,new)]=c
        ic.append(ic[P]); sizes.append(0)
    pairs=list(itertools.combinations(range(m),2))
    bad=lambda c,i,s: not knrelax.minpaths(m,c,i,s,cap=4)
    best=sum(sizes); bestcfg=None
    for it in range(iters):
        order=[X for X in range(m) if sizes[X]>0]; rng.shuffle(order); moved=False
        for X in order:
            s2=list(sizes); s2[X]-=1
            if bad(col,ic,s2): sizes=s2; moved=True; break
        if moved:
            if sum(sizes)<best:
                best=sum(sizes); bestcfg={'sizes':sizes,'ic':ic,'col':[[p[0],p[1],c] for p,c in col.items()]}
            continue
        for _ in range(40):
            c2=dict(col); i2=list(ic); s2=list(sizes); r=rng.random()
            if r<0.4: p=rng.choice([p for p in pairs if p[1]>=9]); c2[p]=rng.randrange(4)
            elif r<0.5: p=rng.choice(pairs); c2[p]=rng.randrange(4)
            elif r<0.6: i2[rng.randrange(m)]=rng.randrange(4)
            else:
                a=rng.choice([X for X in range(m) if s2[X]>0]); b=rng.randrange(m); s2[a]-=1; s2[b]+=1
            if bad(c2,i2,s2): col,ic,sizes=c2,i2,s2; break
    return best,bestcfg

def bip_below(M,seed,iters):
    rng=random.Random(7919*M+seed)
    s,t=fam.fam(0,0); s=list(s)+[0]*(M-4)
    t={tuple(list(f)+[rng.randrange(4) for _ in range(M-4)]):v for f,v in t.items()}
    alltypes=list(itertools.product(range(4),repeat=M))
    bad=lambda s,t: not bprelax.partitionable(s,t,7)
    best=sum(s); bestcfg=None
    for it in range(iters):
        cand=[(i,f) for i in range(M) if s[i]>0 for f in t if t[f]>0]; rng.shuffle(cand); moved=False
        for i,f in cand[:60]:
            s2=list(s); s2[i]-=1; t2=dict(t); t2[f]-=1
            if bad(s2,t2): s,t=s2,{g:v for g,v in t2.items() if v>0}; moved=True; break
        if moved:
            if sum(s)<best: best=sum(s); bestcfg={'left':s,'right':[[list(f),v] for f,v in t.items()]}
            continue
        for _ in range(30):
            s2=list(s); t2=dict(t); r=rng.random()
            if r<0.4:
                a,b=rng.sample(range(M),2)
                if s2[a]==0: continue
                s2[a]-=1; s2[b]+=1
            else:
                f=rng.choice(list(t2)); g=rng.choice(alltypes) if r<0.8 else tuple(rng.randrange(4) if rng.random()<0.3 else x for x in f)
                t2[f]-=1; t2[g]=t2.get(g,0)+1
                if t2[f]==0: del t2[f]
            if bad(s2,t2): s,t=s2,t2; break
    return best,bestcfg

def selftest():
    ok=True
    # K_n relaxation: PP-1 needs 5, and dropping any vertex gives 4; Liu-Wu 118 needs 5
    if knrelax.minpaths(9,knrelax.AG,PP1_IC,PP1_SIZES)!=5: ok=False
    for X in range(9):
        s=list(PP1_SIZES); s[X]-=1
        if knrelax.minpaths(9,knrelax.AG,PP1_IC,s)!=4: ok=False
    if knrelax.minpaths(9,knrelax.AG,[2,1,0,2,2,2,2,2,3],[4,32,17,1,1,4,1,35,23])!=5: ok=False
    # bipartite: Liu-Wu n=60 and PP-2 n=48 need 8; PP-2 minus any left+right pair needs 7
    s,t=fam.liuwu(60)
    if bprelax.minpaths(s,t)!=8: ok=False
    s,t=fam.fam(0,0)
    if bprelax.minpaths(s,t)!=8: ok=False
    for i in range(4):
        for f in t:
            s2=list(s); s2[i]-=1; t2=dict(t); t2[f]-=1
            if bprelax.minpaths(s2,t2)!=7: ok=False
    print(('SELFTEST PASS ' if ok else 'SELFTEST FAIL ')+VERSION,flush=True)
    return ok

if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('mode')
    ap.add_argument('--extra',type=int); ap.add_argument('--m',type=int,default=4)
    ap.add_argument('--seeds'); ap.add_argument('--iters',type=int,default=400)
    ap.add_argument('--shard'); ap.add_argument('--tl',type=float,default=20); ap.add_argument('--log')
    a=ap.parse_args()
    if a.mode=='selftest': sys.exit(0 if selftest() else 1)
    if not selftest(): sys.exit(1)
    done=done_units(a.log)
    if a.mode=='kn-split':
        for sd in seedrange(a.seeds):
            u=f'kn-split/{a.extra}/{sd}/{a.iters}'
            if u in done: continue
            t0=time.time(); best,cfg=kn_split(a.extra,sd,a.iters)
            emit(a.log,{'unit':u,'best':best,'hit':best<64,'config':cfg if best<64 else None,'secs':round(time.time()-t0)})
    elif a.mode=='bip-below':
        for sd in seedrange(a.seeds):
            u=f'bip-below/{a.m}/{sd}/{a.iters}'
            if u in done: continue
            t0=time.time(); best,cfg=bip_below(a.m,sd,a.iters)
            emit(a.log,{'unit':u,'best':best,'hit':best<48,'config':cfg if best<48 else None,'secs':round(time.time()-t0)})
    elif a.mode=='k8':
        argv=sys.argv; sys.argv=[argv[0]]; import gen; sys.argv=argv
        from enumcl import enum
        gen.TL=a.tl
        i,N=map(int,a.shard.split('/'))
        cols=[c for c in enum(8) if len(set(c.values()))==4]
        for idx,c in enumerate(cols):
            if idx%N!=i: continue
            u=f'k8/{idx}/{a.tl}'
            if u in done: continue
            t0=time.time(); _,_,best=gen.work((8,idx,c))
            n=sum(best[0]) if best else None
            emit(a.log,{'unit':u,'nbases':len(cols),'best':n,'hit':n is not None and n<64,'config':best,'secs':round(time.time()-t0)})
    else: sys.exit('unknown mode')
