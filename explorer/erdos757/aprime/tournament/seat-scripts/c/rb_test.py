import sys, collections, time
from lib import *
st=collections.Counter(); t0=time.time(); bad=0
for cell,flag,E in near_tight():
    n,m,t=cell
    if n>int(sys.argv[1]): continue
    q8=has_q8(n,E)
    cap=m//3
    d=min_defect(n,E,cap+3)
    st[(cell,q8,d, d is not None and d<=cap)]+=1
    if not q8 and (d is None or d>cap):
        bad+=1
        if bad<10: print('RB FAIL',cell,flag,E,d,flush=True)
for k,v in sorted(st.items(),key=str): print(k,v)
print('bad',bad,'time',time.time()-t0)
