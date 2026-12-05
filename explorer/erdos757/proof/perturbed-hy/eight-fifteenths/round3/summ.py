import sys,ast,collections
import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')); from hg import tau
for line in open(sys.argv[1]):
    if not line.startswith('KTIGHT'): continue
    E=ast.literal_eval(line[7:]); V=set(v for e in E for v in e); n=len(V); m=len(E)
    t=tau(E,max(V)+1); d=collections.Counter(v for e in E for v in e)
    sl=4*n+3*m-15*t; ds=sorted(d.values())
    print(n,m,t,"slack",sl,"leaves",ds.count(1),"degs",''.join(map(str,ds)),E)
