#!/usr/bin/env python3
"""Independent cycle-length checker for graph6 files (Erdos #64 cross-check).

Written separately from cubgen.c on purpose (different language, different
algorithm: depth-first search with a distance bound) so the two can check
each other.

usage: check_cycles.py FILE [--lengths 4,8,16,32] [--report-free]
For each graph, prints which of the given lengths occur as cycle lengths.
Summary line: how many graphs avoid each length and how many avoid all.
"""
import sys
from collections import deque


def parse_g6(line):
    line = line.strip()
    if line.startswith(">>graph6<<"):
        line = line[10:]
    data = [ord(c) - 63 for c in line]
    if data[0] == 63:  # graph6 long header (n >= 63): '~' then 3 bytes of 6 bits
        n = (data[1] << 12) | (data[2] << 6) | data[3]
        body = data[4:]
    else:
        n = data[0]
        body = data[1:]
    bits = []
    for d in body:
        for k in range(5, -1, -1):
            bits.append((d >> k) & 1)
    adj = [set() for _ in range(n)]
    p = 0
    for j in range(1, n):
        for i in range(j):
            if bits[p]:
                adj[i].add(j)
                adj[j].add(i)
            p += 1
    return n, adj


def dists_from(b, adj, banned_edge):
    n = len(adj)
    d = [n + 1] * n
    d[b] = 0
    q = deque([b])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if {x, y} == banned_edge:
                continue
            if d[y] > d[x] + 1:
                d[y] = d[x] + 1
                q.append(y)
    return d


def has_cycle(adj, L):
    """Is there a cycle of exactly L edges?  Every such cycle uses some edge
    (a, b) with a < b as its 'first' edge; look for a simple a..b path of
    L - 1 edges that avoids that edge, pruned by distance to b."""
    n = len(adj)
    for a in range(n):
        for b in adj[a]:
            if b < a:
                continue
            ban = {a, b}
            d = dists_from(b, adj, ban)
            if d[a] > L - 1:
                continue
            used = [False] * n
            used[a] = True

            def dfs(x, rem):
                if rem == 0:
                    return x == b
                for y in adj[x]:
                    if {x, y} == ban or used[y]:
                        continue
                    if y == b:
                        if rem == 1:
                            return True
                        continue
                    if d[y] > rem - 1:
                        continue
                    used[y] = True
                    if dfs(y, rem - 1):
                        return True
                    used[y] = False
                return False

            if dfs(a, L - 1):
                return True
    return False


def main():
    args = sys.argv[1:]
    lengths = [4, 8, 16, 32]
    report = False
    path = None
    i = 0
    while i < len(args):
        if args[i] == "--lengths":
            lengths = [int(t) for t in args[i + 1].split(",")]
            i += 2
        elif args[i] == "--report-free":
            report = True
            i += 1
        else:
            path = args[i]
            i += 1
    sys.setrecursionlimit(10000)
    total = 0
    free = {L: 0 for L in lengths}
    allfree = 0
    with open(path) as f:
        for line in f:
            if not line.strip():
                continue
            n, adj = parse_g6(line)
            total += 1
            present = [L for L in lengths if L <= n and has_cycle(adj, L)]
            for L in lengths:
                if L not in present:
                    free[L] += 1
            if not present:
                allfree += 1
                if report:
                    print("AVOIDS-ALL", line.strip())
    print("graphs=%d" % total, " ".join("no_C%d=%d" % (L, free[L]) for L in lengths),
          "avoid_all=%d" % allfree)


if __name__ == "__main__":
    main()
