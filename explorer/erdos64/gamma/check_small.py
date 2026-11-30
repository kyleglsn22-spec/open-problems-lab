"""Independent brute force for gamma_density.c (shares no code with it).

For h vertices, checks every graph with exactly e edges: is any of them 2-degenerate (every subgraph has a
vertex of degree <= 2) with no cycle whose length is a power of 2 (4, 8, 16, ...)? Prints the largest e that
occurs. Feasible for h <= 7.
Usage: python3 check_small.py 7
"""
import itertools, sys

def two_degenerate(h, edges):
    adj = {v: set() for v in range(h)}
    for a, b in edges:
        adj[a].add(b); adj[b].add(a)
    alive = set(range(h))
    while alive:
        v = next((u for u in alive if len(adj[u] & alive) <= 2), None)
        if v is None:
            return False
        alive.remove(v)
    return True

def has_pow2_cycle(h, edges):
    adj = {v: [] for v in range(h)}
    for a, b in edges:
        adj[a].append(b); adj[b].append(a)
    # cycles through their smallest vertex s
    for s in range(h):
        stack = [(s, [s])]
        while stack:
            u, path = stack.pop()
            for w in adj[u]:
                if w == s and len(path) >= 3:
                    L = len(path)
                    if L & (L - 1) == 0:
                        return True
                elif w > s and w not in path:
                    stack.append((w, path + [w]))
    return False

def max_edges(h):
    pairs = list(itertools.combinations(range(h), 2))
    best = 0
    for e in range(1, 2 * h - 2):
        if any(two_degenerate(h, E) and not has_pow2_cycle(h, E) for E in itertools.combinations(pairs, e)):
            best = e
        else:
            break  # monotone: deleting an edge keeps both properties
    return best

if __name__ == "__main__":
    for h in range(3, int(sys.argv[1]) + 1):
        m = max_edges(h)
        print(f"h={h} max_edges={m} deficiency={2*h-m}", flush=True)
