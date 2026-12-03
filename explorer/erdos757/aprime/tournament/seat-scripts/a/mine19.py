from tk import *
import pickle, collections
res=pickle.load(open('ht5_configs.pkl','rb')); stat=collections.Counter(); ncfg=0
for n,m,t,E,cf in res:
    if n!=19: continue
    Es=[set(e) for e in E]
    for xs,(p0,q0) in cf:
        ncfg+=1
        # roles
        deg={x:sum(x in e for e in Es) for x in xs}
        x2=[x for x in xs if deg[x]==1][0]
        e12=[e for e in Es if x2 in e][0]; x1=[x for x in xs if x in e12 and x!=x2][0]; p=(e12-{x1,x2}).pop()
        assert p in (p0,q0); q=q0 if p==p0 else p0
        x3=[x for x in xs if x not in (x1,x2)][0]
        e13=[e for e in Es if x1 in e and x3 in e][0]; b=(e13-{x1,x3}).pop()
        e3=[e for e in Es if x3 in e and x1 not in e][0]; assert q in e3; v=(e3-{x3,q}).pop()
        names={x1:'x1',x2:'x2',x3:'x3',p:'p',q:'q',v:'v',b:'b'}
        for delname,D in [('M',()),('M-x2',(x2,)),('M-x1x2',(x1,x2)),('M-x3',(x3,)),('M-x2x3',(x2,x3)),("M'",(x1,x2,x3)),('M-b',(b,)),('M-x2-b',(x2,b)),('M-q',(q,)),('M-v',(v,)),('M-p',(p,)),('M-x2-q',(x2,q)),('M-x2-v',(x2,v))]:
            pts=[u for u in range(n) if u not in D]; EN=[e for e in Es if not e&set(D)]
            masks=[bits(e) for e in EN]; tN,TN=min_trans(masks,pts)
            sN=3*len(pts)+len(EN)-9*tN
            if sN>2: continue
            nb={u:set().union(*[e for e in EN if u in e])-{u} if any(u in e for e in EN) else set() for u in pts}
            for u in (x1,x2,b):
                if u in D: continue
                for w in (p,q,v,x3):
                    if w in D or u==w: continue
                    if any(S>>u&1 and S>>w&1 for S in TN): continue
                    kind='coedged' if w in nb[u] else ('common nbr' if nb[u]&nb[w] else 'CLEAN (merge blocked by sparsity/F7/Q8)')
                    stat[(delname,'slack',sN,names[u],names[w],kind)]+=1
print('configs',ncfg)
for k in sorted(stat,key=str): print(k,stat[k])
