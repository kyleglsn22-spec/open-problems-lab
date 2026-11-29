import sys, itertools
def enum(m):
    pairs=[(a,b) for b in range(m) for a in range(b)]
    col={}
    out=[]
    def ok(a,b,k):
        for c in range(m):
            if c in (a,b): continue
            ka=col.get((min(a,c),max(a,c))); kb=col.get((min(b,c),max(b,c)))
            if ka==k and kb is not None and kb!=k: return False
            if kb==k and ka is not None and ka!=k: return False
            if ka is not None and ka==kb and ka!=k: return False
        return True
    def rec(i,maxc):
        if i==len(pairs): out.append(dict(col)); return
        a,b=pairs[i]
        for k in range(min(maxc+1,3)+1):   # colour symmetry: new colours in order
            if ok(a,b,k):
                col[(a,b)]=k; rec(i+1,max(maxc,k)); del col[(a,b)]
    rec(0,-1); return out
if __name__=='__main__':
    for m in range(3,int(sys.argv[1])+1): print(m,len(enum(m)),flush=True)
