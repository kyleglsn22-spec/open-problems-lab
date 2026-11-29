import itertools, subprocess, sys, functools
def crosses(a,b,c,d):
    if len({a,b,c,d})<4: return False
    a,b=min(a,b),max(a,b)
    return (a<c<b)!=(a<d<b)
def nc_trees(k):
    E=[(i,j) for i in range(k) for j in range(i+1,k)]
    out=[]
    for S in itertools.combinations(E,k-1):
        if any(crosses(*e,*f) for e,f in itertools.combinations(S,2)): continue
        p=list(range(k))
        def find(x):
            while p[x]!=x: x=p[x]
            return x
        ok=True
        for a,b in S:
            ra,rb=find(a),find(b)
            if ra==rb: ok=False;break
            p[ra]=rb
        if ok: out.append(S)
    return out
def run(n,L,mode,TI,TF):
    inp=f"{n} {L} {mode}\n"+"\n".join(f"{a} {b}" for a,b in TI)+"\n"+"\n".join(f"{a} {b}" for a,b in TF)+"\n"
    r=subprocess.run(['./flip'],input=inp,capture_output=True,text=True,timeout=3600)
    lines=[l for l in r.stdout.split('\n') if l.startswith('budget')]
    for l in lines:
        if 'FOUND' in l: return int(l.split()[1].rstrip(':'))
    return None
