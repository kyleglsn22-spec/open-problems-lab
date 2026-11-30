# f depends only on the AGL(1,q)-orbit of (x,y,z) (diagonal action x -> a x + b over F_q), optional subgroup of multipliers
import sys
from grpsym import run, diag
q=int(sys.argv[1]); mode=sys.argv[2] if len(sys.argv)>2 else 'full'
# build field F_q for q prime or q in {4,8,9}
if q in (2,3,5,7,11,13):
    add=lambda u,v:(u+v)%q; mul=lambda u,v:(u*v)%q
    elems=list(range(q))
else:
    p={4:2,8:2,9:3}[q]; m={4:2,8:3,9:2}[q]
    poly={4:[1,1,1],8:[1,1,0,1],9:[2,2,1]}[q]  # low->high coeffs: x^2+x+1 ; x^3+x+1 ; x^2-x-1=x^2+2x+2
    def tovec(u): return [(u//p**i)%p for i in range(m)]
    def tonum(v): return sum(c*p**i for i,c in enumerate(v))
    add=lambda u,v: tonum([(a+b)%p for a,b in zip(tovec(u),tovec(v))])
    def mul(u,v):
        a,b=tovec(u),tovec(v); r=[0]*(2*m-1)
        for i in range(m):
            for j in range(m): r[i+j]=(r[i+j]+a[i]*b[j])%p
        for d in range(2*m-2,m-1,-1):
            c=r[d]
            if c:
                for i in range(m+1): r[d-m+i]=(r[d-m+i]-c*poly[i])%p
        return tonum(r[:m])
# find primitive element
for g in range(2,q) if q>2 else [1]:
    seen=set(); x=1
    for _ in range(q-1): seen.add(x); x=mul(x,g)
    if len(seen)==q-1: break
T=[add(i,1) for i in range(q)]
order=q-1
if mode=='full': h=g
elif mode=='transl': h=1
else:
    d=int(mode); assert order%d==0; h=1
    for _ in range(order//d): h=mul(h,g)   # element of order d
M=[mul(i,h) for i in range(q)]
gens=[(diag(T),0),(diag(M),0)] if mode!='transl' else [(diag(T),0)]
if q==9 or q==8 or q==4: gens += [(diag([add(i,t) for i in range(q)]),0) for t in range(1,q)]
run('AGL(1,%d) mode=%s'%(q,mode),q,gens)
