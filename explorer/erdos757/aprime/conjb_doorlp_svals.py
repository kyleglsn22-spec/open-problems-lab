"""Feasible piece slacks for the cases that survive conjb_doorlp.py (with and without the tripod constraint, LG,
and the mixed case of on-call 43).
usage: python3 conjb_doorlp_svals.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import conjb_doorlp as M
CASES = [("F7", (1, 2, 3, 4), [[1, 2, 3, 4]]), ("F7", (1, 2, 3, 4, 5), [[1, 2, 3, 4, 5]]),
         ("F7", (1, 3, 4, 5, 6), [[1, 3, 4, 5, 6]]), ("F7", (1, 2, 3, 4, 5, 6), [[1, 2, 3, 4, 5, 6]]),
         ("F7", (1, 2, 3, 4, 5, 6), [[1, 2], [3, 4, 5, 6]]), ("Q8", (0, 1, 2, 3, 4, 7), [[0, 1, 2, 3, 4, 7]])]
for tri, lg, mx in ((False, False, False), (True, False, False), (True, True, False), (True, False, True), (True, True, True)):
    print("tripod constraint:", tri, "| LG:", lg, "| mixed case:", mx)
    for name, used, parts in CASES:
        E, n, W = (M.F7, 7, 26) if name == "F7" else (M.Q8, 8, 30)
        a = {D: W - 9 * M.tau_with(n, E, D) for D in M.subsets(used)}
        if len(parts) == 1:
            ok = [s for s in range(0, 40) if M.feasible(used, parts, a, {0: s}, tripod=tri, lg=lg, mixed=mx) is not None]
        else:
            ok = [(x, y) for x in range(0, 25) for y in range(0, 25)
                  if M.feasible(used, parts, a, {0: x, 1: y}, tripod=tri, lg=lg, mixed=mx) is not None]
        print(f"  {name} doors {used} pieces {parts}: feasible piece slacks {ok}")
