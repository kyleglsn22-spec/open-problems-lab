import sys, ast, time, collections
from lib import tau
from wa import wa_test
R=(__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../../../aprime/results/casea/')
f=sys.argv[1]; lim=int(sys.argv[2]); st=collections.Counter(); t0=time.time()
for i,line in enumerate(open(R+f)):
    if i>=lim: break
    line=line.strip()
    if not line or line[0] not in '([': continue
    E=[tuple(e) for e in ast.literal_eval(line)]
    n=max(v for e in E for v in e)+1
    ok,k,cert=wa_test(n,E,maxit=2000)
    st[(n,len(E),ok)]+=1
    if ok is not True: print('FAIL',E,cert,flush=True)
print(f,dict(st),'time',round(time.time()-t0,1))
