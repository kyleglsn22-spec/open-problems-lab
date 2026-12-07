import sys
from pysat.formula import CNF
from pysat.solvers import Glucose4, Minisat22
for f in sys.argv[1:]:
    c = CNF(from_file=f)
    r = []
    for S in (Glucose4, Minisat22):
        with S(bootstrap_with=c.clauses) as s: r.append(s.solve())
    print(f, len(c.clauses), "glucose:", "SAT" if r[0] else "UNSAT", "minisat:", "SAT" if r[1] else "UNSAT")
