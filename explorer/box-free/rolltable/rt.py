"""Rolling-table split (helper chunks): c(x,y,z) = M[(x-z) % n][(y-z) % n], n prime. Version 1.
Symmetry: translating x (or y) shifts the rows (columns) of M; multiplying all coordinates by a unit u maps
M[a][b] -> M[ua][ub]; swapping colours complements M. Row 0 of M can be any row (x-translation), and the maps
b -> u*b + s (y-translation composed with a unit multiplication, which fixes a = 0) together with complement act on
row 0. So WLOG row 0 is the lexicographically smallest string in its orbit under AGL(1,n) x complement.
Pieces = those orbit representatives (261 for n = 17); each piece fixes row 0 and solves the rest with CaDiCaL.
A SAT piece is re-checked box by box on the full n-cube. A piece that hits the cap is TIMEOUT (report it).

  python3 rt.py selftest                         # n = 11: pieces 5 and 9 give box-free 11-cubes
  python3 rt.py chunk --id J --log logs/rt17-J.jsonl [--cap 3600]   # J = 0..65: pieces 4J..4J+3, 4 at once
  python3 rt.py piece 17 I                       # one piece
"""
import sys, itertools, time, json
from pysat.solvers import Cadical153
def reps(n):
  seen=set(); out=[]
  maps=[(u,s) for u in range(1,n) for s in range(n)]
  for m in range(2**n):
    if m in seen: continue
    bits=[(m>>i)&1 for i in range(n)]
    orb=set()
    for u,s in maps:
      for f in (0,1):
        nb=[bits[(u*b+s)%n]^f for b in range(n)]
        orb.add(sum(x<<i for i,x in enumerate(nb)))
    seen|=orb; out.append(min(orb))
  return sorted(set(out))
def clauses(n):
  v=lambda a,b: a*n+b+1
  CL=set()
  P=list(itertools.combinations(range(n),2))
  for (x1,x2) in P:
    for (y1,y2) in P:
      for (z1,z2) in P:
        L=frozenset(v((x-z)%n,(y-z)%n) for x in (x1,x2) for y in (y1,y2) for z in (z1,z2))
        CL.add(L)
  out=[]
  for L in CL:
    out.append(sorted(L)); out.append([-l for l in sorted(L)])
  return out,v
def check_cube(M, n):
  c=lambda x,y,z: M[(x-z)%n][(y-z)%n]
  P=list(itertools.combinations(range(n),2))
  for (x1,x2) in P:
    for (y1,y2) in P:
      for (z1,z2) in P:
        s=sum(c(x,y,z) for x in (x1,x2) for y in (y1,y2) for z in (z1,z2))
        if s in (0,8): return False
  return True

VERSION='box-free/rolltable/rt.py v1'

def solve_piece(n, i):
  R=reps(n); m=R[i]
  CL,v=clauses(n)
  ass=[v(0,b) if (m>>b)&1 else -v(0,b) for b in range(n)]
  t=time.time(); s=Cadical153(bootstrap_with=CL); r=s.solve(assumptions=ass)
  rec={'version':VERSION,'n':n,'piece':i,'row0':m,'result':'SAT' if r else 'UNSAT','secs':round(time.time()-t,1)}
  if r:
    mod=set(l for l in s.get_model() if l>0); M=[[1 if v(a,b) in mod else 0 for b in range(n)] for a in range(n)]
    rec['M']=M; rec['verified']=check_cube(M,n)
  return rec

def _worker(args, q):
  q.put(solve_piece(*args))

def run_capped(n, i, cap):
  import multiprocessing as mp
  q=mp.Queue(); p=mp.Process(target=_worker, args=((n,i),q)); p.start(); p.join(cap)
  if p.is_alive():
    p.terminate(); p.join()
    return {'version':VERSION,'n':n,'piece':i,'result':'TIMEOUT','secs':cap}
  return q.get()

if __name__=='__main__':
  import argparse, os
  from concurrent.futures import ThreadPoolExecutor
  cmd=sys.argv[1]
  if cmd=='count': print(len(reps(int(sys.argv[2]))))
  elif cmd=='piece': print(json.dumps(run_capped(int(sys.argv[2]), int(sys.argv[3]), 10**9)))
  elif cmd=='selftest':
    for i in (5,9):
      r=run_capped(11,i,600); print(i, r['result'], r.get('verified'), r['secs'])
      assert r['result']=='SAT' and r['verified']
    assert len(reps(17))==261; print('selftest OK')
  elif cmd=='chunk':
    ap=argparse.ArgumentParser(); ap.add_argument('cmd'); ap.add_argument('--id',type=int,required=True)
    ap.add_argument('--log',required=True); ap.add_argument('--cap',type=int,default=3600); ap.add_argument('--n',type=int,default=17)
    a=ap.parse_args(); n=a.n; npieces=len(reps(n))
    done=set()
    if os.path.exists(a.log):
      for l in open(a.log): done.add(json.loads(l)['piece'])
    todo=[i for i in range(4*a.id, min(4*a.id+4, npieces)) if i not in done]
    with ThreadPoolExecutor(4) as ex:
      for r in ex.map(lambda i: run_capped(n,i,a.cap), todo):
        r['chunk']=a.id
        with open(a.log,'a') as f: f.write(json.dumps(r)+'\n')
        print(r['piece'], r['result'], r['secs'], flush=True)
        if r['result']=='SAT': print('HIT: piece', r['piece'], 'verified', r.get('verified'), flush=True)
