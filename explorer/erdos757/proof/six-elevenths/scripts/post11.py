import sys, networkx as nx
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from hg import f7free
for line in sys.stdin:
    G=nx.from_graph6_bytes(line.strip().encode())
    n1=int(sys.argv[1])
    E=[tuple(sorted(u for u in G[j])) for j in range(n1,G.number_of_nodes())]
    if f7free(E): print("T11",E)
