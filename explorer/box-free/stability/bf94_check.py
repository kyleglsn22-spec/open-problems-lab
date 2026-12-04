# BF-11 checks (write-up version). Run: python3 bf94_check.py   (needs python-sat; about 6 minutes)
# Part 1: degree bound and a = 14 profiles.  Part 2: SAT for cases (i), (ii).  Part 3: disjoint-line sets in AG(2,4) minus 2 points.
# Independent re-check of Y5 (BF-9 at 94 ones). SAT (CaDiCaL via PySAT) instead of exact cover.
import itertools, sys
from math import comb
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# --- degree bound at 94 (Lemma 2 analogue) ---
def minC(total,rows):
    q,r=divmod(total,rows); return r*comb(q+1,2)+(rows-r)*comb(q,2)
for d in range(6,21):
    need=94-(d+19); cols=20-d
    ok = minC(max(need,0),19) > comb(cols,2) if cols>=2 else need>19
    print("deg",d,"need",need,"in 19x",cols,"minSum",minC(max(need,0),19),"cap",comb(cols,2),"IMPOSSIBLE" if ok else "POSSIBLE")
# --- profiles at a=14 ---
profs=[]
def rec(i,rem,cur,maxv):
    if len(cur)==20:
        if rem==0 and sum(comb(k,2) for k in cur)<=91: profs.append(tuple(cur))
        return
    for k in range(min(maxv,rem),-1,-1): rec(i+1,rem-k,cur+[k],k)
rec(0,70,[],14)
from collections import Counter
print("a=14 row profiles:",[sorted(Counter(p).items(),reverse=True) for p in profs])

def space_solver(sizes, npts=14, fixed=(), forbid_extra_through0=True, exact_pairs=False):
    pool=IDPool(); X=lambda l,p: pool.id(('x',l,p))
    L=len(sizes); cl=[]
    for l,s in enumerate(sizes):
        cl+=CardEnc.equals([X(l,p) for p in range(npts)],bound=s,vpool=pool,encoding=EncType.seqcounter).clauses
    for p in range(npts):
        cl+=CardEnc.equals([X(l,p) for l in range(L)],bound=5,vpool=pool,encoding=EncType.seqcounter).clauses
    for p,q in itertools.combinations(range(npts),2):
        ys=[]
        for l in range(L):
            y=pool.id(('y',l,p,q)); ys.append(y)
            cl+=[[-y,X(l,p)],[-y,X(l,q)],[y,-X(l,p),-X(l,q)]]
        if exact_pairs: cl+=CardEnc.equals(ys,bound=1,vpool=pool,encoding=EncType.seqcounter).clauses
        else: cl+=CardEnc.atmost(ys,bound=1,vpool=pool,encoding=EncType.seqcounter).clauses
    for l,pts in fixed:
        for p in range(npts): cl.append([X(l,p)] if p in pts else [-X(l,p)])
    fixedlines={l for l,_ in fixed}
    for l in range(L):
        if l not in fixedlines: cl.append([-X(l,0)])
    # symmetry breaking: unfixed lines of equal size sorted by smallest point (any solution can be so sorted)
    free=[l for l in range(L) if l not in fixedlines]
    for a,b in zip(free,free[1:]):
        if sizes[a]!=sizes[b]: continue
        for p in range(npts):
            cl.append([-X(b,p)]+[X(a,q) for q in range(p+1)])
    s=Cadical195(bootstrap_with=cl); return s,X

# Case (i): 4^10 3^10, point 0 chosen off the uncovered pair (12 of 14 points are): 3 four-lines + 2 three-lines through it.
sizes=[4]*10+[3]*10
fixed=[(0,{0,1,2,3}),(1,{0,4,5,6}),(2,{0,7,8,9}),(10,{0,10,11}),(11,{0,12,13})]
s,X=space_solver(sizes,fixed=fixed)
print("case (i) 4^10 3^10 one uncovered pair: SAT?",s.solve())

# Case (ii): 4^11 3^8 2^1, linear space. Point 0 on the 2-line: 2-line + four 4-lines through it.
sizes=[4]*11+[3]*8+[2]
fixed=[(19,{0,1}),(0,{0,2,3,4}),(1,{0,5,6,7}),(2,{0,8,9,10}),(3,{0,11,12,13})]
s,X=space_solver(sizes,fixed=fixed,exact_pairs=True)
def completes(lines):
    three=[set(l) for l in lines if len(l)==3]; two=[set(l) for l in lines if len(l)==2][0]
    # 2-colour the meeting graph of the 3-lines
    col={0:0}; st=[0]
    while st:
        i=st.pop()
        for j in range(8):
            if j!=i and three[i]&three[j]:
                if j in col:
                    if col[j]==col[i]: return False
                else: col[j]=1-col[i]; st.append(j)
    if len(col)<8: return None
    A=[set(l) for l in lines if len(l)==4]+[t|{14+col[i]} for i,t in enumerate(three)]+[two|{14,15}]
    for p,q in itertools.combinations(range(16),2):
        if sum(1 for B in A if p in B and q in B)!=1: return False
    return True
cnt=0; bad=0
while s.solve():
    m=set(v for v in s.get_model() if v>0)
    lines=[tuple(p for p in range(14) if X(l,p) in m) for l in range(20)]
    cnt+=1
    if completes(lines) is not True: bad+=1
    s.add_clause([-X(l,p) for l in range(20) for p in range(14) if X(l,p) in m])
print("case (ii) solutions:",cnt,"not completing to AG(2,4):",bad)

# ---------------- Part 3 ----------------

# GF(4) = {0,1,w,w^2} as 0..3 with xor addition, mult table
M=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
pts=[(x,y) for x in range(4) for y in range(4)]
lines=set()
for p in pts:
    for d in [(0,1),(1,0),(1,1),(1,2),(1,3)]:
        lines.add(frozenset((p[0]^M[t][d[0]], p[1]^M[t][d[1]]) for t in range(4)))
lines=list(lines); assert len(lines)==20
def cls(l):  # parallel class id
    return min(frozenset(l2) for l2 in lines if not (l2&l) or l2==l) if False else None
par={}
for l in lines:
    par[l]=frozenset(m for m in lines if m==l or not (m&l))
a,b=(0,0),(0,1)
rest=set(pts)-{a,b}
res={}
for S in itertools.combinations(lines,4):
    if all(not ((x&y)&rest) for x,y in itertools.combinations(S,2)):
        if all(par[S[0]]==par[x] for x in S): k='parallel class'
        elif all(a in x for x in S): k='4 lines through a'
        elif all(b in x for x in S): k='4 lines through b'
        else: k='MIXED'
        res[k]=res.get(k,0)+1
print(res)
# six such 4-sets pairwise sharing <=1 line: which collections exist?
fam=[S for S in itertools.combinations(lines,4) if all(not ((x&y)&rest) for x,y in itertools.combinations(S,2))]
fam=[frozenset(S) for S in fam]
def kind(S):
    S=list(S)
    if all(par[S[0]]==par[x] for x in S): return ('class',par[S[0]])
    if all(a in x for x in S): return ('a',)
    return ('b',)
cnt=0; kinds=set()
for C in itertools.combinations(range(len(fam)),6):
    if all(len(fam[i]&fam[j])<=1 for i,j in itertools.combinations(C,2)):
        cnt+=1
        ks=[kind(fam[i]) for i in C]; assert len(set(ks))==6
        miss = 'a' if ('a',) not in ks else 'b' if ('b',) not in ks else 'ideal'
        kinds.add(miss)
print("six-column families:",cnt,"missing object kinds:",kinds)
