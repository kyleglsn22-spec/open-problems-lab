"""Validate the block abstraction on Noel's gap-1 counterexample (Delta = 3, lists of size 4)."""
import itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from blocks import block_states, cross_ok

# K_{2,3}: privates a,b ; terminals v0,v1,v2
V = ['a', 'b', 0, 1, 2]
E = [(p, t, 0) for p in 'ab' for t in range(3)]
res = {}
for i in range(1, 5):
    Li = set(range(1, 6)) - {i}
    L = {('v', v): Li for v in V}
    L.update({('e', k): Li for k in range(len(E))})
    res[i] = block_states(V, E, L, [0, 1, 2])
    print('block', i, 'states', len(res[i]))
# terminal of block i towards block j: index among sorted others
def tidx(i, j):
    return sorted(set(range(1, 5)) - {i}).index(j)
def crosslist(i, j):
    if {i, j} in ({1, 3}, {2, 4}):
        return set(range(1, 6)) - {5}
    a = i if (i % 4) + 1 == j else j  # edge from a to a+1
    return set(range(1, 6)) - {((a + 1) % 4) + 1}
sat = 0
for combo in itertools.product(*[sorted(res[i]) for i in range(1, 5)]):
    ok = all(cross_ok(combo[i-1][tidx(i, j)], combo[j-1][tidx(j, i)], crosslist(i, j))
             for i, j in itertools.combinations(range(1, 5), 2))
    sat += ok
print('satisfying state combinations:', sat)
