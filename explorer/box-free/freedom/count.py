import sys, itertools, time, math, pyapproxmc
n=int(sys.argv[1]); eps=float(sys.argv[2]) if len(sys.argv)>2 else 0.8
v=lambda x,y,z: (x*n+y)*n+z+1
c=pyapproxmc.Counter(seed=1, epsilon=eps, delta=0.2)
P=list(itertools.combinations(range(n),2))
for (x1,x2) in P:
  for (y1,y2) in P:
    for (z1,z2) in P:
      L=[v(x,y,z) for x in (x1,x2) for y in (y1,y2) for z in (z1,z2)]
      c.add_clause(L); c.add_clause([-l for l in L])
t=time.time(); cells,hashes=c.count()
cnt=cells*2**hashes
print(n, 'count ~', cells, '* 2^', hashes, ' log2 =', round(math.log2(cnt),2), ' of', n**3, 'cells  frac', round(math.log2(cnt)/n**3,4), round(time.time()-t,1),'s', flush=True)
