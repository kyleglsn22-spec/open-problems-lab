import pickle, sys, collections, time
from lib import has_q8, tau
from wa import wa_test
cl=pickle.load(open(sys.argv[1],'rb')); st=collections.Counter(); t0=time.time(); nf=0
for n,E in cl:
    q8=has_q8(n,E)
    ok,k,cert=wa_test(n,E)
    st[(n,'Q8' if q8 else 'free',ok)]+=1
    if ok is not True:
        nf+=1
        if nf<=8:
            t=tau(n,E); print('FAIL',n,len(E),'tau',t,'slack',3*n+len(E)-9*t,'q8',q8,E,cert,flush=True)
for k,v in sorted(st.items(),key=str): print(k,v)
print('time',time.time()-t0)
