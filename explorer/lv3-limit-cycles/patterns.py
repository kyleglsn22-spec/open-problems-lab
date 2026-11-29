"""Ecological sign patterns for 3-species Lotka-Volterra communities.

x_i' = -x_i * sum_j A[i][j] (x_j - 1)   (coexistence equilibrium at (1,1,1)).
A[i][j] = +1: species j lowers the per-capita growth of species i;
A[i][j] = -1: species j raises it;  0: no effect.  Growth rates are row sums.

Each pair of species is linked by one of four interaction types:
  C  competition       A_ij = +, A_ji = +
  M  mutualism         A_ij = -, A_ji = -
  P  predation (i eats j): A_ij = -, A_ji = +
Food chains (no loop in the interaction graph, predation only) are excluded:
Volterra's Lyapunov function makes them globally stable, so they have no cycles.
"""
import itertools

EDGES = [(0, 1), (0, 2), (1, 2)]
TYPES = {'C': (1, 1), 'M': (-1, -1), 'P>': (-1, 1), 'P<': (1, -1)}   # (A_ij, A_ji) for edge (i,j)

def matrix(edge_types, diag=(1, 1, 1)):
    A = [[0]*3 for _ in range(3)]
    for k in range(3):
        A[k][k] = diag[k]
    for (i, j), t in zip(EDGES, edge_types):
        A[i][j], A[j][i] = TYPES[t]
    return A

def canon(A):
    best = None
    for p in itertools.permutations(range(3)):
        B = tuple(tuple(A[p[i]][p[j]] for j in range(3)) for i in range(3))
        if best is None or B < best:
            best = B
    return best

def describe(A):
    names = []
    for i, j in EDGES:
        a, b = A[i][j], A[j][i]
        if (a, b) == (1, 1): names.append(f'{i+1},{j+1} compete')
        elif (a, b) == (-1, -1): names.append(f'{i+1},{j+1} mutualists')
        elif (a, b) == (-1, 1): names.append(f'{i+1} eats {j+1}')
        elif (a, b) == (1, -1): names.append(f'{j+1} eats {i+1}')
    return '; '.join(names)

def all_triangles():
    seen = {}
    for ts in itertools.product(TYPES, repeat=3):
        A = matrix(ts)
        c = canon(A)
        if c not in seen:
            seen[c] = [list(r) for r in c]
    return list(seen.values())

PATTERNS = {
    'competition': {'A': [[1, 1, 1], [1, 1, 1], [1, 1, 1]], 'eco': 'three competitors'},
    'omnivory': {'A': [[1, 1, 1], [-1, 1, 1], [-1, -1, 1]],
                 'eco': 'resource 1; consumer 2 eats 1; omnivore 3 eats 1 and 2 (intraguild predation)'},
    'omnivory-noself23': {'A': [[1, 1, 1], [-1, 0, 1], [-1, -1, 0]],
                          'eco': 'omnivory, consumers 2 and 3 without self-limitation'},
    'omnivory-noself3': {'A': [[1, 1, 1], [-1, 1, 1], [-1, -1, 0]],
                         'eco': 'omnivory, top omnivore without self-limitation'},
    'omnivory-noself2': {'A': [[1, 1, 1], [-1, 0, 1], [-1, -1, 1]],
                         'eco': 'omnivory, intermediate consumer without self-limitation'},
    'cyclic-predation': {'A': [[1, 1, -1], [-1, 1, 1], [1, -1, 1]],
                         'eco': '2 eats 1, 3 eats 2, 1 eats 3 (intransitive loop)'},
}
# Two-link webs (species 1 and 3 do not interact) that mix predation with competition or mutualism.
# These are the simplest webs that can cycle (ledger/lv3-which-webs-cycle.md); long-shot ceiling target.
PATTERNS.update({
    'path_C_eats': {'A': [[1, 1, 0], [1, 1, -1], [0, 1, 1]], 'eco': '1,2 compete; 2 eats 3'},
    'path_C_eaten': {'A': [[1, 1, 0], [1, 1, 1], [0, -1, 1]], 'eco': '1,2 compete; 3 eats 2'},
    'path_M_eats': {'A': [[1, -1, 0], [-1, 1, -1], [0, 1, 1]], 'eco': '1,2 mutualists; 2 eats 3'},
    'path_M_eaten': {'A': [[1, -1, 0], [-1, 1, 1], [0, -1, 1]], 'eco': '1,2 mutualists; 3 eats 2'},
})
for n, A in enumerate(all_triangles()):
    PATTERNS[f'tri{n:02d}'] = {'A': A, 'eco': describe(A)}

if __name__ == '__main__':
    for k, v in PATTERNS.items():
        print(k, v['A'], '|', v['eco'])
