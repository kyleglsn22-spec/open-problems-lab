import sys, os
sys.argv=[sys.argv[0]]
os.environ.setdefault("CELLS",os.path.join(os.path.dirname(os.path.abspath(__file__)),"out","cells"))
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","..","cell25"))
import engine
NMAX=int(os.environ.get("NMAX","18")); SMAX=int(os.environ.get("SMAX","1"))
for n in range(3,NMAX+1):
    for m in range(1,n-1):
        for t in range(1,m+1):
            s=engine.slack(n,m,t)
            if 0<=s<=SMAX and not engine.guard_empty(n,m,t,3):
                r=engine.cell(n,m,t,3)
                print("CELL",n,m,t,"slack",s,"count",len(r),flush=True)
