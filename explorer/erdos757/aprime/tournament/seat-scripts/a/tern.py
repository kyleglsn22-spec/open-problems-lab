from lib import *
import itertools
def left_kernel3(n,E):
    m=len(E); out=[]
    for c in itertools.product((0,1,2),repeat=m):
        if not any(c): continue
        first=next(x for x in c if x)
        if first!=1: continue
        if all(sum(c[i] for i,e in enumerate(E) if v in e)%3==0 for v in range(n)): out.append(c)
    return out
if __name__=='__main__':
    B=block_edges()
    for name,E in B.items():
        K=left_kernel3(14,E)
        for c in K:
            sub=[(E[i],'+' if c[i]==1 else '-') for i in range(len(E)) if c[i]]
            pts=sorted({v for e,_ in sub for v in e})
            deg={v:sum(v in e for e,_ in sub) for v in pts}
            print(name,'circuit edges',len(sub),'points',len(pts),'degs',sorted(deg.values()))
            print('    ',sub)
