#!/usr/bin/env python3
"""Helper runner for the Erdős #64 gadget search (near-miss record f(4): a cubic graph with no 4-, 8- or 16-cycle
on at most 76 vertices would beat the record of 78).

  python3 explorer/erdos64/gadgets/gadhunt.py selftest
  python3 explorer/erdos64/gadgets/gadhunt.py run --base 16 --range 0:250 --log explorer/erdos64/logs/gadgets/b16-c00.json

`run` generates all connected cubic base graphs on --base vertices with ../cubgen.c, takes lines FIRST..LAST-1 of
that list, and runs gsearch.c on them in blocks of 10 (lib4816.txt, forbidden 4,8,16, at most 76 vertices).
It is resumable: finished blocks are stored in the log and skipped on a rerun. Any SOL line is a hit: post it.
Needs Python 3 and a C compiler.
"""
import argparse, json, os, subprocess, sys, time, platform
HERE = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(HERE)
BUILD = os.path.join(HERE, 'build')
VERSION = 'gadhunt 1.0'

def cc(src, out):
    os.makedirs(BUILD, exist_ok=True)
    exe = os.path.join(BUILD, out)
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        for c in ('cc', 'gcc', 'clang'):
            try:
                subprocess.run([c, '-O2', '-o', exe, src], check=True); return exe
            except (FileNotFoundError, subprocess.CalledProcessError):
                continue
        sys.exit('no C compiler found')
    return exe

def bases(n):
    path = os.path.join(BUILD, f'c{n}.g6')
    if not os.path.exists(path):
        cub = cc(os.path.join(TOP, 'cubgen.c'), 'cubgen')
        tmp = f'{path}.{os.getpid()}.tmp'
        with open(tmp, 'w') as f:
            subprocess.run([cub, str(n), '-f', 'none', '-o', '-q'], stdout=f, stderr=subprocess.DEVNULL, check=True)
        os.replace(tmp, path)
    return open(path).read().split()

def gsearch(lines, nmax, allsol=False):
    exe = cc(os.path.join(HERE, 'gsearch.c'), 'gsearch')
    args = [exe, os.path.join(HERE, 'lib4816.txt'), '4,8,16', str(nmax)] + (['-a'] if allsol else [])
    r = subprocess.run(args, input='\n'.join(lines) + '\n', capture_output=True, text=True, check=True)
    return [l for l in r.stdout.splitlines() if l.startswith('SOL')], sum(int(l.split()[-1]) for l in r.stdout.splitlines() if l.startswith('DONE'))

def selftest():
    t = time.time()
    known = {4: 1, 6: 2, 8: 5, 10: 19, 12: 85, 14: 509}  # OEIS A002851
    for n, k in known.items():
        assert len(bases(n)) == k, f'base count {n}'
    sols, _ = gsearch(bases(10), 78)
    assert any(s.startswith('SOL 78 ') for s in sols), 'did not re-find a 78-vertex graph on 10-vertex bases'
    sols76, _ = gsearch(bases(10), 76)
    assert not sols76, 'unexpected <=76 solution on 10-vertex bases'
    # independent check of the 78-vertex graph with check_cycles.py
    g6 = subprocess.run([sys.executable, os.path.join(HERE, 'expand.py'), os.path.join(HERE, 'lib4816.txt'), sols[0]],
                        capture_output=True, text=True, check=True).stdout.strip()
    tmp = os.path.join(BUILD, 'g78.g6'); open(tmp, 'w').write(g6 + '\n')
    out = subprocess.run([sys.executable, os.path.join(TOP, 'check_cycles.py'), tmp, '--lengths', '4,8,16'],
                         capture_output=True, text=True, check=True).stdout
    assert 'avoid_all=1' in out, out
    print(f'SELFTEST PASS {VERSION} in {time.time() - t:.0f} s')

def run(a):
    first, last = map(int, a.range.split(':'))
    allb = bases(a.base); last = min(last, len(allb))
    log = {'version': VERSION, 'base': a.base, 'range': [first, last], 'nmax': 76, 'forbidden': [4, 8, 16],
           'done': [], 'hits': [], 'nodes': 0, 'cpu_s': 0, 'machine': platform.machine()}
    if os.path.exists(a.log):
        old = json.load(open(a.log))
        if old.get('base') == a.base and old.get('range') == [first, last]: log = old
    os.makedirs(os.path.dirname(os.path.abspath(a.log)), exist_ok=True)
    for s in range(first, last, 10):
        e = min(s + 10, last)
        if [s, e] in log['done']: continue
        t = time.time(); sols, nodes = gsearch(allb[s:e], 76)
        for x in sols: print('HIT', x, flush=True)
        log['hits'] += sols; log['nodes'] += nodes; log['cpu_s'] = round(log['cpu_s'] + time.time() - t, 1)
        log['done'].append([s, e]); json.dump(log, open(a.log, 'w'), indent=1)
        print(f'bases {s}-{e - 1} done ({time.time() - t:.0f} s), hits so far {len(log["hits"])}', flush=True)
    complete = sum(e - s for s, e in log['done']) == last - first
    print(('COMPLETE' if complete else 'INCOMPLETE'), f'base={a.base} range={first}:{last} hits={len(log["hits"])} cpu_s={log["cpu_s"]}')

if __name__ == '__main__':
    p = argparse.ArgumentParser(); sp = p.add_subparsers(dest='cmd', required=True)
    sp.add_parser('selftest')
    r = sp.add_parser('run'); r.add_argument('--base', type=int, required=True); r.add_argument('--range', required=True); r.add_argument('--log', required=True)
    a = p.parse_args()
    selftest() if a.cmd == 'selftest' else run(a)
