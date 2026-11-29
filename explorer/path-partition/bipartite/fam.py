"""The PP-2 family: 4-colourings of K_{n,n}, n = 48 + 4u + r (r < 4), needing 8 monochromatic paths.

Left classes V0..V3 of sizes 2u+29, 2u+17+r, 1, 1. A right vertex of type (a, b, lo, hi) or (a, b, hi, lo)
sees V0 in colour a, V1 in colour b, V2 and V3 in the two other colours (lo < hi). For each ordered pair
a != b: 1 vertex of type (a,b,hi,lo); 3 vertices of type (a,b,lo,hi), plus u (+1 if a < r) when b = a+1 mod 4.
Run: python3 fam.py  -> prints n and the exact minimum number of paths for n = 48..71.
"""
import bprelax
def lohi(a,b):
    o=[c for c in range(4) if c not in (a,b)]; return o[0],o[1]
def fam(u,r):
    sL=[2*u+29,2*u+17+r,1,1]; t={}
    for a in range(4):
        for b in range(4):
            if a==b: continue
            lo,hi=lohi(a,b)
            ext=(u+(1 if a<r else 0)) if b==(a+1)%4 else 0
            t[(a,b,lo,hi)]=3+ext; t[(a,b,hi,lo)]=1
    return sL,t
def liuwu(n):
    """Liu-Wu Theorem 1.2 construction (n >= 60), in the same encoding."""
    q=-(-n//4); s=[2*q+3,n-2*q-5,1,1]; t={}
    for a in range(4):
        for b in range(4):
            if a==b: continue
            rest=[c for c in range(4) if c not in (a,b)]
            if a>b: rest=rest[::-1]
            t[(a,b,rest[0],rest[1])]=5
    order=[(0,1),(1,2),(2,3),(3,0)]
    for j in range(n-60):
        a,b=order[j%4]; rest=[c for c in range(4) if c not in (a,b)]
        if a>b: rest=rest[::-1]
        t[(a,b,rest[0],rest[1])]+=1
    return s,t
if __name__=='__main__':
    for u in range(6):
        for r in range(4):
            s,t=fam(u,r); n=sum(s); assert n==sum(t.values())==48+4*u+r
            comps,bic=bprelax.components(4,t); assert bic
            print(n, bprelax.minpaths(s,t), flush=True)
