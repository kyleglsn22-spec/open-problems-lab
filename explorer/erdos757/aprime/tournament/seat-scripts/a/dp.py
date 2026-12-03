from lib import *
from tern import left_kernel3
from tk import bits, pc, min_trans, comb
B=block_edges()
for name,E in B.items():
    K=left_kernel3(14,E)
    if not K: print(name,'no ternary circuit'); continue
    c=K[0]
    D=[E[i] for i in range(12) if c[i]]; plus=[E[i] for i in range(12) if c[i]==1]; minus=[E[i] for i in range(12) if c[i]==2]
    rest=[E[i] for i in range(12) if not c[i]]
    deg={v:sum(v in e for e in D) for v in range(14)}
    hubs=[v for v in range(14) if deg[v]==3]
    sg={h:('+' if all(h in e for e in plus if h in e) and any(h in e for e in plus) and not any(h in e for e in minus) else '-') for h in hubs}
    coed=any(set(hubs)<=set(e) for e in E) if len(hubs)==2 else None
    t,T=min_trans([bits(e) for e in D],list(range(14)))
    used=0
    for S in T: used|=S
    forced=[v for v in range(14) if not used>>v&1]
    print(name,'|D|',len(D),'+',len(plus),'-',len(minus),'hubs',hubs,sg,'hubs coedged in block',coed,'tau(D)',t,'slack(D)',42+len(D)-9*t,'#minT',len(T),'forced in D',forced,'extra edges',rest)
