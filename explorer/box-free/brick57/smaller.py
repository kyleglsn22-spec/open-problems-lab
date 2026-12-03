# Usage: python3 smaller.py A B BASE_LAYERS RHO SECS  (e.g. 3 8 42 2 900). Writes stack_AxBx(2*BASE).json
import sys,json
from brick import solve,verify
a,b,L,rho,secs=map(int,sys.argv[1:6])
st,dt,full=solve(a,b,L,rho,None,secs)
r={'a':a,'b':b,'base':L,'height':2*L,'status':st,'secs':dt}
if full: r['mono_boxes']=verify(full,a,b); json.dump(full,open(f'stack_{a}x{b}x{2*L}.json','w'))
print(json.dumps(r),flush=True)
