#!/usr/bin/env python3
"""Re-run the reweighted Henning-Yeo proof (Lab/HenningYeoK, weights 17000/4009/3990/983/1021) at other weights.

usage (from anywhere in the repository):
    reweight.py P A B DIR NS [FINAL]
e.g.
    reweight.py 32 8 7 HenningYeoW HYW LowerBoundW

Target statement: P tau <= A n + B m + C h on class K, with C = P - 3A - B (an isolated edge is tight) and strict
slack S = P - A - 3B (Claim 6 deletes a vertex of degree 3).  The script
  1. copies Lab/HenningYeoK to Lab/DIR (namespace OpenProblemsLab.NS) and replaces the weight constants and the
     few derived constants that occur in statements (2P, 3P, 2A, 2B, 2(B-C), 2S, 3A, 3B, 3B-2C, 2P+S-4A-2B);
  2. regenerates the witness tables HrB3/HrB4 (Claim 4.6 `Hr`) and P2D0..P2D11 (pendant lemma P2) with the
     generators of ../lean-seat/, patched to the new constants (a witness is searched afresh for every
     configuration; the script stops if one has none);
  3. if FINAL is given, writes Lab/Erdos757/FINAL.lean from LowerBoundK.lean (bound 1 - (A+B)/P).
Nothing is built here: run `lake build Lab.DIR.Theorem6` (and `Lab.Erdos757.FINAL`) afterwards.  Every other step
of the proof is an `omega` call on the new constants, so Lean decides whether the weights work.
"""
import glob, json, os, re, shutil, subprocess, sys, tempfile
from fractions import Fraction

P, A, B = map(int, sys.argv[1:4]); DIR, NS = sys.argv[4:6]; FINAL = sys.argv[6] if len(sys.argv) > 6 else None
C, S = P - 3 * A - B, P - A - 3 * B
assert C >= 0 and S >= 0, (C, S)
ROOT = subprocess.check_output(['git', 'rev-parse', '--show-toplevel'], text=True,
                               cwd=os.path.dirname(os.path.abspath(__file__))).strip()
SEAT = os.path.join(ROOT, 'explorer/erdos757/proof/perturbed-hy/lean-seat')
OLD = dict(P=17000, A=4009, B=3990, C=983, S=1021)
def derived(P, A, B, C, S):
    return [P, A, B, C, S, 2 * P, 3 * P, 2 * A, 2 * B, 2 * (B - C), 2 * S, 3 * A, 3 * B, 3 * B - 2 * C,
            2 * P + S - 4 * A - 2 * B]
old, new = derived(**OLD), derived(P, A, B, C, S)
assert len(set(old)) == len(old)
MAP = dict(zip(old, new))
NUM = re.compile(r'(?<![\w.])(\d+)(?![\w.])')
def subst(s): return NUM.sub(lambda m: str(MAP.get(int(m.group(1)), m.group(1))), s)
def rename(s): return s.replace('Lab.HenningYeoK', 'Lab.' + DIR).replace('OpenProblemsLab.HYK', 'OpenProblemsLab.' + NS) \
                       .replace('Lab/HenningYeoK', 'Lab/' + DIR)

# 1. copy and substitute.  Table and bitmask-bridge files hold no weights (their numbers are bitmasks).
dst = os.path.join(ROOT, 'Lab', DIR)
shutil.rmtree(dst, ignore_errors=True); shutil.copytree(os.path.join(ROOT, 'Lab/HenningYeoK'), dst)
TABLE = re.compile(r'^(P2D\d+|HrB[34]|PendT\d|P2Iso\w+|P2Rep\w|P2Tab|P2Bridge|HrDisp|P2Disp|P2Fin)\.lean$')
for f in sorted(glob.glob(os.path.join(dst, '*.lean'))):
    s = rename(open(f).read())
    if not TABLE.match(os.path.basename(f)): s = subst(s)
    # three comments that quote numbers computed from the old weights
    s = s.replace(' (all scaled by `1000`)', '').replace('≥ 35986 ≥', f'≥ {4*A+5*B} ≥')
    s = s.replace(f'28063 + 23940 − {C} = 51020', f'{7*A} + {6*B} − {C} = {7*A+6*B-C}')
    open(f, 'w').write(s)

# 2. tables
def patched(path, pairs):
    s = open(path).read()
    for a, b in pairs:
        assert a in s, (path, a); s = s.replace(a, b)
    return rename(s)
tmp = tempfile.mkdtemp()
hr = patched(os.path.join(SEAT, 'hr-bit/mkhrbit.py'), [
    ('34000*pc(X,n)+983*pc(risk,n)+2042 <= 8018*(pc(X,n)+pc(gone,n))+7980*len(hit)+6014*pc(Q,n)',
     f'{2*P}*pc(X,n)+{C}*pc(risk,n)+{2*S} <= {2*A}*(pc(X,n)+pc(gone,n))+{2*B}*len(hit)+{2*(B-C)}*pc(Q,n)')])
open(os.path.join(tmp, 'mkhrbit.py'), 'w').write(hr)
r = subprocess.run([sys.executable, os.path.join(tmp, 'mkhrbit.py')], cwd=ROOT, capture_output=True, text=True, check=True)
assert r.stderr.strip().endswith('fails 0'), ('Hr: configurations without a witness', r.stdout[-2000:], r.stderr)
shutil.copy(os.path.join(SEAT, 'p2-gen/chk2.py'), tmp)
reps = []
for g in ('gen.py', 'gen_extra.py'):
    src = patched(os.path.join(SEAT, 'p2-gen', g), [
        ('51000*pc(n,X)+983*(pc(n,risk|nb)+u) <= 12027*(pc(n,X)+pc(n,gone))+11970*(len(hitL)+len(hitS))+10004*pc(n,Q))',
         f'{3*P}*pc(n,X)+{C}*(pc(n,risk|nb)+u) <= {3*A}*(pc(n,X)+pc(n,gone))+{3*B}*(len(hitL)+len(hitS))+{3*B-2*C}*pc(n,Q))')])
    open(os.path.join(tmp, g), 'w').write(src)
    subprocess.check_call([sys.executable, g], cwd=tmp, stdout=subprocess.DEVNULL)   # asserts a witness everywhere
    reps += json.load(open(os.path.join(tmp, 'tab.json' if g == 'gen.py' else 'tab_extra.json')))['reps']
json.dump({'reps': reps}, open(os.path.join(tmp, 'tab12.json'), 'w'))
mk = patched(os.path.join(SEAT, 'p2-gen/mklean.py'), []).replace("'Lab/" + DIR, "'" + dst)
open(os.path.join(tmp, 'mklean.py'), 'w').write(mk)
subprocess.check_call([sys.executable, 'mklean.py'], cwd=tmp, stdout=subprocess.DEVNULL)

# 3. final theorem
if FINAL:
    c = 1 - Fraction(A + B, P)
    s = open(os.path.join(ROOT, 'Lab/Erdos757/LowerBoundK.lean')).read()
    s = rename(s).replace('HYK.', NS + '.').replace('LowerBoundK', FINAL)
    fm = {17000: P, 4009: A, 3990: B, 983: C, 7999: A + B}
    s = s.replace('9001 / 17000', f'{c.numerator} / {c.denominator}').replace('9001/17000', f'{c.numerator}/{c.denominator}')
    s = s.replace('9001|A|/17000', f'{c.numerator}|A|/{c.denominator}').replace('9001 n / 17000', f'{c.numerator} n / {c.denominator}')
    s = NUM.sub(lambda m: str(fm.get(int(m.group(1)), m.group(1))), s)
    s = s.replace('isAdmissible_9001', 'isAdmissible_lb').replace('nine001_le_sSup', 'lb_le_sSup')
    open(os.path.join(ROOT, 'Lab/Erdos757', FINAL + '.lean'), 'w').write(s)
print(f'wrote Lab/{DIR} with (P, A, B, C, S) = ({P}, {A}, {B}, {C}, {S})')
