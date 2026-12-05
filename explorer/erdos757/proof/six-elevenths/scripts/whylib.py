import sys,ast,itertools
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from hg import tau,f7free
from sp import maxdef
import networkx as nx
from pairslib import alltau
def maxdef_forced(E,force):
    # max e(S)-|S| over S containing all vertices in force
    G=nx.DiGraph()
    for i,e in enumerate(E):
        G.add_edge('s',('e',i),capacity=1)
        for v in e: G.add_edge(('e',i),('v',v),capacity=10**9)
    for v in set(x for e in E for x in e):
        G.add_edge(('v',v),'t',capacity=1)
        if v in force: G.add_edge('s',('v',v),capacity=10**9)
    cut,(S,T)=nx.minimum_cut(G,'s','t')
    F=[i for i in range(len(E)) if ('e',i) in S]; V={v for v in set(x for e in E for x in e) if ('v',v) in S}
    return len(F)-len(V)
