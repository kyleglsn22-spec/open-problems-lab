import itertools
from pp import TRIS
# AG(2,3): A..I = (x,y) grid? derive automorphisms by brute force over 9! too big; build from lines
lines={c:[frozenset(t) for cc,t in TRIS if cc==c] for c in (1,2,3,4)}
pts=range(9)
def autos():
    res=[]
    # an automorphism is determined by images of 3 non-collinear points; brute force over images of 0,1,3 (A,B,D)
    for a,b,d in itertools.permutations(range(9),3):
        perm=build(a,b,d)
        if perm: res.append(perm)
    return res
def line_through(p,q):
    for c in lines:
        for L in lines[c]:
            if p in L and q in L: return c,L
def third(p,q): c,L=line_through(p,q); return next(iter(L-{p,q}))
def build(a,b,d):
    # A=0,B=1,C=2 line; D=3; generate all points as thirds
    img={0:a,1:b,3:d}
    if line_through(a,b)==line_through(a,d): return None
    changed=True
    while changed:
        changed=False
        for p,q in itertools.combinations(list(img),2):
            r=third(p,q)
            if r not in img: img[r]=third(img[p],img[q]); changed=True
    if len(img)<9 or len(set(img.values()))<9: return None
    perm=[img[i] for i in range(9)]
    # check colour classes map to classes
    cmap={}
    for c in lines:
        for L in lines[c]:
            c2,L2=line_through(perm[min(L)],perm[max(L)])
            if frozenset(perm[x] for x in L)!=L2: return None
            if cmap.setdefault(c,c2)!=c2: return None
    return perm,cmap
A=autos()
if __name__=='__main__':
    print(len(A))
    reps=set()
    for ic in itertools.product((1,2,3,4),repeat=9):
        best=min(tuple(cm[ic[perm.index(i)]] for i in range(9)) for perm,cm in A)
        reps.add(best)
    print(len(reps))
    import pickle; pickle.dump(sorted(reps),open('icreps.pkl','wb'))
