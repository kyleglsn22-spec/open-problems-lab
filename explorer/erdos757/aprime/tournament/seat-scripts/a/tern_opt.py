from tk import *
import collections, itertools, sys
def kernel3(n,E):
    # right kernel basis of incidence matrix over F3
    rows=[[1 if v in e else 0 for v in range(n)] for e in E]
    piv=[]; rk=0
    for c in range(n):
        p=None
        for i in range(rk,len(rows)):
            if rows[i][c]%3: p=i;break
        if p is None: continue
        rows[rk],rows[p]=rows[p],rows[rk]
        inv=rows[rk][c]  # 1 or 2, self-inverse
        rows[rk]=[x*inv%3 for x in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]%3:
                f=rows[i][c]; rows[i]=[(x-f*y)%3 for x,y in zip(rows[i],rows[rk])]
        piv.append(c); rk+=1
    free=[c for c in range(n) if c not in piv]
    basis=[]
    for f in free:
        x=[0]*n; x[f]=1
        for r,c in enumerate(piv): x[c]=(-rows[r][f])%3
        basis.append(x)
    return basis
def colourings(n,E):
    B=kernel3(n,E); k=len(B); seen=set()
    for co in itertools.product(range(3),repeat=k):
        x=tuple(sum(c*b[v] for c,b in zip(co,B))%3 for v in range(n))
        if len(set(x))==1: continue
        yield x
def tau_small(E):
    if not E: return 0
    pts=sorted({v for e in E for v in e})
    return tau([bits(e) for e in E],pts)
def tau3(n,E,cache={}):
    best=None; arg=None
    for x in colourings(n,E):
        mono=[[],[],[]]
        for e in E:
            cs={x[v] for v in e}
            if len(cs)==1: mono[cs.pop()].append(e)
        n0=x.count(0)
        if best is not None and n0>=best: continue
        val=n0+tau_small(mono[1])+tau_small(mono[2])
        if best is None or val<best: best=val; arg=(x,len(mono[0]),len(mono[1]),len(mono[2]))
    return best,arg
if __name__=='__main__':
    c=collections.Counter()
    lim=int(sys.argv[1]) if len(sys.argv)>1 else 99
    for n,m,t,real,q8,E in load():
        if n>lim: continue
        b,arg=tau3(n,E)
        key=(n,m,t,3*n+m-9*t,'Q8free' if q8=='-' else 'Q8')
        c[key+('gap',b-t)]+=1
        if n==14 and q8=='-': print(key,'tau3',b,arg)
    for k in sorted(c): print(k,c[k])
