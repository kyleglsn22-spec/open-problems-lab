from tk import *
import pickle, collections
res=pickle.load(open('ht5_configs.pkl','rb')); stat=collections.Counter(); ex=None
for n,m,t,E,cf in res:
    if n not in (12,19): continue
    Es=[set(e) for e in E]
    coed=lambda a,b: any(a in e and b in e for e in Es)
    for xs,(p,q) in cf:
        E2=[e for e in E if not set(e)&set(xs)]; pts=[u for u in range(n) if u not in xs]
        m2=[bits(e) for e in E2]; k,T0=min_trans(m2,pts)
        used=0
        for S in T0: used|=S
        F0=[u for u in pts if not used>>u&1]
        Ex=len(E)-len(E2)
        for f in comb(F0,3):
            if any(coed(a,b) for a,b in comb(f,2)): continue
            EE=E2+[f]
            # M'+f : tau = k+1 ; slack
            s=3*len(pts)+len(EE)-9*(k+1)
            # count-level: max over S of e[S]-(|S|-2)
            exc=0
            mm=[bits(e) for e in EE]
            f7=has_f7(EE); q8=has_q8(EE)
            stat[(n,'slack',s,'F7',f7,'Q8',q8)]+=1
            if not f7 and not q8 and s<0 and ex is None: ex=(n,EE,f,s)
for k in sorted(stat,key=str): print(k,stat[k])
print(ex)
