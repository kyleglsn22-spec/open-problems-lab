#!/usr/bin/env python3
"""Gap-2 hunt for list total colouring (helper chunks). Version 1.

Question (Noel, arXiv 2609.38417): is chi''_l(G) <= chi''(G) + 1 for every graph?  A counterexample needs a
class-2 graph with chi'' = Delta + 1 and lists of size Delta + 2 admitting no total colouring.

Candidate: the LTC-2 graph for Delta = 4 (5 copies of K_{3,4}, one cross edge between every two copies). It is
4-regular on 35 vertices (odd), so class 2, and chi'' = 5 (Lean, Lab/ListTotal/General.lean).  Our Lean-checked
bad lists have size 5.  This script grows them one colour at a time toward size 6, keeping them bad.  Cross-edge
lists are re-solved exactly at every step (assembly2.py, CEGAR); block lists only grow, so every accepted state
is a genuine bad list assignment with the logged lists.  The score is the deficit: the number of missing list
slots, summed over all 105 elements.  Deficit 0 = HIT (a counterexample to Noel's question).

  python3 hunt.py selftest
  python3 hunt.py grow --P 7 --seed S --minutes 70 --log logs/grow-P7-sS.jsonl

The log gets one JSON line per accepted move (the full state), and a final line {"unit": "final", ...} when a
full pass over all elements finds no move.  Re-running the same command resumes from the last state.
Needs python3 >= 3.10 and python-sat (pip install python-sat).
"""
import sys, os, json, time, random, argparse, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from assembly2 import assemble_full
from blocks import colourable, total_conflicts
VERSION = 'gap2/hunt.py v1'


def kpattern(D):
    V = [('p', a) for a in range(D - 1)] + list(range(D))
    E = [(('p', a), t, 0) for a in range(D - 1) for t in range(D)]
    m = D + 1
    tid = lambda i, j: sorted(set(range(m)) - {i}).index(j)
    cross = [((i, tid(i, j)), (j, tid(j, i))) for i, j in itertools.combinations(range(m), 2)]
    return V, E, list(range(D)), m, cross


def ekey(x):
    return json.dumps(x)


def full_graph(D, lists, cross_lists):
    V, E, terms, m, cross = kpattern(D)
    GV, GE, GL = [], [], {}
    for b in range(m):
        for v in V:
            GV.append((b, v)); GL[('v', (b, v))] = set(lists[b][('v', v)])
        for i, (u, w, t) in enumerate(E):
            GL[('e', len(GE))] = set(lists[b][('e', i)]); GE.append(((b, u), (b, w), t))
    for e, ((b, ti), (b2, tj)) in enumerate(cross):
        GL[('e', len(GE))] = set(cross_lists[e]); GE.append(((b, terms[ti]), (b2, terms[tj]), 'x'))
    return GV, GE, GL


class State:
    def __init__(self, D, P):
        self.D, self.P = D, P
        V, E, self.terms, self.m, self.cross = kpattern(D)
        self.V, self.E = V, E
        self.elems = [('v', v) for v in V] + [('e', k) for k in range(len(E))]
        self.lists = [{x: set(range(D + 2)) - {i} for x in self.elems} for i in range(self.m)]
        self.csize = [D + 1] * len(self.cross)
        self.cross_lists = None
        self.cpool = []

    def check(self, tl):
        blocks = [(self.V, self.E, self.lists[b], self.terms) for b in range(self.m)]
        hint = self.cross_lists if self.cross_lists and all(len(self.cross_lists[e]) == self.csize[e] for e in range(len(self.cross))) else None
        new = []
        r = assemble_full(blocks, self.cross, list(range(self.P)), self.csize, time_limit=tl, hint=hint,
                          pool_in=self.cpool, pool_out=new)
        self.cpool.extend(new)
        if len(self.cpool) > 20000: self.cpool = self.cpool[-20000:]
        if r[0] == 'bad': self.cross_lists = {e: sorted(r[1][e]) for e in r[1]}
        return r[0]

    def deficit(self):
        t = self.D + 2
        return sum(t - len(l[x]) for l in self.lists for x in self.elems) + sum(t - s for s in self.csize)

    def dump(self):
        return {'lists': [{ekey(x): sorted(l[x]) for x in self.elems} for l in self.lists],
                'csize': self.csize, 'cross_lists': [self.cross_lists[e] for e in range(len(self.cross))]}

    def load(self, d):
        self.lists = [{x: set(l[ekey(x)]) for x in self.elems} for l in d['lists']]
        self.csize = list(d['csize']); self.cross_lists = {e: list(c) for e, c in enumerate(d['cross_lists'])}


def emit(log, rec):
    rec['version'] = VERSION
    with open(log, 'a') as f: f.write(json.dumps(rec) + '\n')


def grow(P, seed, minutes, log, tl=20.0, D=4):
    st = State(D, P)
    last = None
    if os.path.exists(log):
        for line in open(log):
            line = line.strip()
            if line:
                rec = json.loads(line)
                if rec.get('unit') == 'final':
                    print('FINAL already in log:', json.dumps({k: rec[k] for k in ('deficit', 'P', 'seed')})); return
                if rec.get('unit') == 'step': last = rec
    if last:
        st.load(last['state']); steps = last['step']; print(f'resumed at step {steps}, deficit {st.deficit()}')
    else:
        assert st.check(tl) == 'bad', 'start state must be bad'
        steps = 0
        emit(log, {'unit': 'step', 'step': 0, 'P': P, 'seed': seed, 'deficit': st.deficit(), 'move': None, 'state': st.dump()})
    rng = random.Random(seed * 1000003 + steps)
    t0 = time.time(); checks = 0
    while True:
        moves = [('b', b, x, z) for b in range(st.m) for x in st.elems if len(st.lists[b][x]) < D + 2
                 for z in range(P) if z not in st.lists[b][x]]
        moves += [('c', e) for e in range(len(st.cross)) if st.csize[e] < D + 2]
        rng.shuffle(moves)
        found = False
        for mv in moves:
            if time.time() - t0 > minutes * 60:
                print(f'time budget reached: deficit {st.deficit()}, {checks} checks; re-run to resume'); return
            if mv[0] == 'b':
                _, b, x, z = mv; st.lists[b][x].add(z)
            else:
                st.csize[mv[1]] += 1
            checks += 1
            if st.check(tl) == 'bad':
                steps += 1; found = True
                emit(log, {'unit': 'step', 'step': steps, 'P': P, 'seed': seed, 'deficit': st.deficit(),
                           'move': [str(t) for t in mv], 'state': st.dump()})
                print(f'step {steps}: deficit {st.deficit()} ({time.time()-t0:.0f}s, {checks} checks)', flush=True)
                if st.deficit() == 0:
                    verify_hit(st); return
                break
            if mv[0] == 'b': st.lists[mv[1]][mv[2]].discard(mv[3])
            else: st.csize[mv[1]] -= 1
        if not found:
            emit(log, {'unit': 'final', 'P': P, 'seed': seed, 'deficit': st.deficit(), 'steps': steps})
            print(f'FINAL: no move improves; deficit {st.deficit()}'); return


def verify_hit(st):
    GV, GE, GL = full_graph(st.D, st.lists, st.cross_lists)
    ok, _ = colourable(GV, GE, GL)
    sizes = set(len(l) for l in GL.values())
    print('HIT CANDIDATE: list sizes', sizes, 'colourable from lists:', ok, '(a hit needs False and sizes {6})')


def selftest():
    # 1. Noel's graph (D = 3): bad cross lists exist for uniform block lists [5] - {i}; full check agrees.
    st = State(3, 5)
    assert st.check(30) == 'bad'
    GV, GE, GL = full_graph(3, st.lists, st.cross_lists)
    assert len(GV) == 20 and len(GE) == 30
    assert colourable(GV, GE, GL)[0] is False
    GL2 = dict(GL)
    for k in range(len(GE) - 6, len(GE)): GL2[('e', k)] = set(range(5))
    assert colourable(GV, GE, GL2)[0] is True
    # 2. D = 4 start state is bad (LTC-2 lists of size 5), and uniform size-6 block lists admit no bad cross lists.
    st4 = State(4, 7)
    assert st4.check(60) == 'bad'
    GV, GE, GL = full_graph(4, st4.lists, st4.cross_lists)
    assert len(GV) == 35 and len(GE) == 70 and colourable(GV, GE, GL)[0] is False
    st5 = State(4, 7)
    st5.lists = [{x: set(range(7)) - {i} for x in st5.elems} for i in range(5)]
    st5.csize = [6] * 10
    assert st5.check(120) == 'none'
    print('SELFTEST PASS', VERSION)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['selftest', 'grow'])
    ap.add_argument('--P', type=int, default=7); ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--minutes', type=float, default=70); ap.add_argument('--log')
    ap.add_argument('--tl', type=float, default=20.0)
    a = ap.parse_args()
    if a.mode == 'selftest': selftest()
    else: grow(a.P, a.seed, a.minutes, a.log, a.tl)
