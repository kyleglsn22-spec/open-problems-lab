import sys,ast
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from hg import tau
from sp import maxdef
from fractions import Fraction as Fr
best={}
cnt=0
for l in open(sys.argv[1]):
    n,m,_,rest=l.split(' ',3); n=int(n); m=int(m); E=ast.literal_eval(rest)
    d=n-m-2
    if d<=0: continue
    t=tau(E,n); s=3*n+2*m-11*t
    r=Fr(s,d)
    if r< Fr(1,1):   # interesting
        if maxdef(E,n)<=-2:
            cnt+=1
            key=(n,m,t,s)
            best.setdefault(r,[]).append((key,E))
for r in sorted(best)[:6]:
    print(r,len(best[r]),best[r][0])
print('sparse with ratio<1:',cnt)
