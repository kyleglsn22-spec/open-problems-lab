"""Turn a search4.py log record into a cert4.py candidate (decimal-string matrix)."""
import sys, json
import mpmath
mpmath.mp.dps = 90
if __name__ == '__main__':
    log, out = sys.argv[1], sys.argv[2]
    sel = sys.argv[3] if len(sys.argv) > 3 else None     # "seed:start:order"
    recs = [json.loads(l) for l in open(log) if l.strip()]
    recs = [r for r in recs if r.get('theta')]
    if sel:
        sd, st, od = map(int, sel.split(':'))
        recs = [r for r in recs if r['seed'] == sd and r['start'] == st and r['order'] == od]
    r = max(recs, key=lambda r: r['order'])
    s = r['pattern']
    fe = [(i, j) for i in range(4) for j in range(4) if s[i][j] != 0 and (i, j) != (0, 0)]
    A = [[mpmath.mpf(s[i][j]) for j in range(4)] for i in range(4)]
    for t, (i, j) in enumerate(fe):
        A[i][j] = s[i][j] * mpmath.exp(mpmath.mpf(r['theta'][t]))
    json.dump({'pattern': s, 'A': [[mpmath.nstr(x, 80) for x in row] for row in A], 'order': r['order'],
               'source': {k: r[k] for k in ('base', 'row', 'col', 'seed', 'start', 'tag') if k in r}},
              open(out, 'w'), indent=1)
    print('order', r['order'], 'written', out)
