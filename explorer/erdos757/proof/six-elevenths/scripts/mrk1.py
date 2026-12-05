import sys,itertools
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from hg import tau
src=open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'mr.py')).read(); exec(src[src.index('def build'):src.index('def sparse')])
from whylib import maxdef_forced, alltau
import networkx as nx
for R in (1,2):
    E,n=build(R); t=tau(E,n)
    deg={}
    for e in E:
        for v in e: deg[v]=deg.get(v,0)+1
    for u in [v for v in deg if deg[v]==3]:
        K=[e for e in E if u not in e]; Eu=[e for e in E if u in e]
        G=nx.Graph(); [G.add_edge(e[0],e[1]) or G.add_edge(e[1],e[2]) for e in K]
        Vk=set(x for e in K for x in e)
        if any(len(set(e)-{u}-Vk)>0 for e in Eu): continue
        if not nx.is_connected(G): continue
        tk=tau(K,n); 
        if tk!=t-1: print('u',u,'tau(K)',tk); continue
        P=[set(e)-{u} for e in Eu]; TS=alltau(K,n,tk)
        hit=lambda I: any(all(T&P[i] for i in I) for T in TS)
        nk=len(Vk); phiK=3*nk+2*len(K)-11*tk
        print(R,'u',u,'phiK',phiK,'blocked',not hit((0,1,2)),'pairwise',hit((0,1)),hit((0,2)),hit((1,2)),
              'hull2',[maxdef_forced(K,P[i]|P[j]) for i,j in ((0,1),(0,2),(1,2))],'hull3',maxdef_forced(K,P[0]|P[1]|P[2]))
