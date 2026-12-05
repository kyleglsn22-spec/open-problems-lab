import sys,ast,itertools
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from hg import tau,f7free
from sp import maxdef
def alltau(E,n,t):
    V=sorted(set(x for e in E for x in e)); res=[]
    for T in itertools.combinations(V,t):
        s=set(T)
        if all(s & set(e) for e in E): res.append(frozenset(T))
    return res
