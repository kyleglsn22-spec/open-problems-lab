"""For every HT5 configuration (M slack-1 near-tight class, x1,x2,x3,p,q) build H = M + y + k1..3 with edges ypq, k_i y x_i, k1k2k3
and test WA'(H). (H has slack 0; it is sparse only for the 10-point block remnants.)"""
import itertools, collections, sys, time
from lib import near_tight, has_q8, tau
from wa import wa_test
st=collections.Counter(); t0=time.time(); shown=0
for cell,flag,E in near_tight():
    n,m,t=cell
    if 3*n+m-9*t!=1 or n>int(sys.argv[1]) or n<int(sys.argv[2]): continue
    if has_q8(n,E): continue
    masks=[sum(1<<u for u in e) for e in E]
    T=[b for c in itertools.combinations(range(n),t) for b in [sum(1<<u for u in c)] if all(b&mm for mm in masks)]
    Es=[set(e) for e in E]
    coed=lambda a,b: any(a in e and b in e for e in Es)
    for p,q in itertools.combinations(range(n),2):
        if coed(p,q): continue
        good=[S for S in T if S>>p&1 or S>>q&1]
        cand=[u for u in range(n) if u not in (p,q) and any(S>>u&1 for S in good)]
        for xs in itertools.combinations(cand,3):
            if set(xs) in Es: continue
            xm=sum(1<<u for u in xs)
            if any(bin(S&xm).count('1')>=2 for S in good): continue
            y=n; k=[n+1,n+2,n+3]
            EH=list(E)+[(p,q,y)]+[(xs[i],y,k[i]) for i in range(3)]+[tuple(k)]
            ok,nt,cert=wa_test(n+4,EH)
            st[(n,ok)]+=1
            if ok is not True and shown<3:
                shown+=1; w=cert[0]; mx=max(w)
                print('WA FAIL on H',n,E,xs,(p,q),'weights/min',[round(x/min(z for z in w if z>1e-9),2) for x in w],cert[1:],flush=True)
for k,v in sorted(st.items(),key=str): print(k,v)
print('time',time.time()-t0)
