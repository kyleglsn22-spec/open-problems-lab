import subprocess
from mix import *
n,I,F,dH=pair(H77,H77,1)
inp=f"{n} {dH-1} 0\n"+"\n".join(f"{a} {b}" for a,b in I)+"\n"+"\n".join(f"{a} {b}" for a,b in F)+"\n"
print(sorted(I)); print(sorted(F))
r=subprocess.run(['./flip'],input=inp,capture_output=True,text=True); print(r.stdout[-3000:])
