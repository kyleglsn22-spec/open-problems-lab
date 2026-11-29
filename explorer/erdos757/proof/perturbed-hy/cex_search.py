import itertools, random
from pysat.formula import CNF
from pysat.card import CardEnc
from pysat.solvers import Minisat22
F7L=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(2,4,6)]
A,B,C,S=4009,3990,983,1021
def gadget(l,a,b):
    E=[frozenset(F7L[i]) for i in range(5) if i!=l]; L=F7L[l]
    E+=[frozenset({7,8,9}),frozenset({8}|(set(L)-{b})),frozenset({9}|(set(L)-{a}))]; return E
def tau(E):
    V=sorted(set().union(*E)); idx={v:i+1 for i,v in enumerate(V)}
    for t in range(len(V)+1):
        cnf=CNF(); [cnf.append([idx[v] for v in e]) for e in E]
        if t<len(V):
            cnf.extend(CardEnc.atmost([idx[v] for v in V],bound=t,top_id=len(V)).clauses)
        with Minisat22(bootstrap_with=cnf.clauses) as s:
            if s.solve(): return t
def ok(E):
    if any(len(e&g)>1 for e,g in itertools.combinations(E,2)): return False
    # hereditary sparsity on components: check m<=n-2 per connected sub-collection is costly; check whole + each comp
    return True
def slack(E):
    V=set().union(*E); deg={v:sum(v in e for e in E) for v in V}
    h=sum(1 for e in E if all(deg[v]==1 for v in e))
    leaf=any(deg[v]==1 for v in V)
    return A*len(V)+B*len(E)+C*h-17000*tau(E)-(S if leaf else 0)
random.seed(1)
G=gadget(4,4,6)  # f=(0,1,2) centre line
base=G+[frozenset({7,10,11}),frozenset({10,12,13}),frozenset({10,14,15})]
outs=[0,1,2,11,12,13,14,15]
best=10**9
for it in range(3000):
    E=list(base); nxt=16
    for k in range(random.randint(2,7)):
        pool=outs+list(range(16,nxt+1))
        e=frozenset(random.sample(pool,3)); nxt=max(nxt,max(e)+1)
        if ok(E+[e]): E.append(e)
    V=set().union(*E)
    if len(E)>len(V)-2: continue
    s=slack(E)
    if s<best: best=s; print(s,len(V),len(E),sorted(tuple(sorted(e)) for e in E[10:]),flush=True)
print('best',best)
