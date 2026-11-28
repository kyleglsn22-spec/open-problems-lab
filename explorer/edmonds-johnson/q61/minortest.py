import pickle, sys, random, time
from gsearch import zsearch
which=sys.argv[1]; part=int(sys.argv[2]); nparts=int(sys.argv[3])
seen=pickle.load(open(f'../minors_{which}.pkl','rb'))
items=sorted(seen.items(),key=lambda kv:(-kv[0][0]*kv[0][1]))
rng=random.Random(part); t0=time.time(); n=0
for idx,(k,X) in enumerate(items):
    if idx%nparts!=part or not X or len(X[0])==0: continue
    X=[list(r) for r in X]
    if len(X)+len(X[0])>=(11 if which=="A6p" else 12 if which=="A7" else 11): continue
    full=(len(X),len(X[0]))
    n+=1
    for t in (3,2):
        r=zsearch(X,t,maxz=2000,rng=rng)
        if r and r[0]!='emptyPI':
            print('FAIL',which,full,t,X,r,flush=True); break
print('done',which,part,n,round(time.time()-t0),flush=True)
