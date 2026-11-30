"""Cross-check this engine against the published cell lists of hturcotte1/Erdos-757 (MIT; data files only, none of their code
is run). Usage: python3 crosscheck.py OUTSIDE_CELL_DIR [max_classes]
For every outside file cell_n_m_t_DX.txt with at most max_classes FOUND lines: canonicalise their representatives with our
`ext canon`, compute our cell(n, m, t, X), and compare the two sets of canonical forms. Prints one line per cell."""
import sys, os, re, subprocess, time
import engine

def outside(fn):
    reps = []
    for l in open(fn):
        if l.startswith("FOUND:"):
            reps.append([tuple(map(int, t.split(","))) for t in re.findall(r"\((\d+,\d+,\d+)\)", l)])
    return reps

def canon(reps, nv):
    if not reps: return set()
    inp = "\n".join("%d " % len(es) + " ".join("%d %d %d" % e for e in es) for es in reps) + "\n"
    out = subprocess.run([engine.EXT, "canon", str(nv)], input=inp, capture_output=True, text=True, check=True).stdout
    return set(out.splitlines())

d = sys.argv[1]; lim = int(sys.argv[2]) if len(sys.argv) > 2 else 10**9
files = []
for f in os.listdir(d):
    mm = re.match(r"cell_(\d+)_(\d+)_(\d+)_D(\d+)\.txt$", f)
    if mm:
        k = tuple(map(int, mm.groups())); nl = sum(1 for l in open(os.path.join(d, f)) if l.startswith("FOUND"))
        if nl <= lim: files.append((nl, k, f))
files.sort()
ok = bad = 0
for nl, k, f in files:
    t0 = time.time()
    theirs = canon(outside(os.path.join(d, f)), k[0])
    mine = set(" ".join(map(str, [k[0], k[1]])) + "".join(" %02d.%02d.%02d" % e for e in es) for es in engine.cell(*k))
    same = theirs == mine; ok += same; bad += not same
    print("CMP", k, "outside", len(theirs), "ours", len(mine), "EQUAL" if same else "DIFFERENT", "%.1fs" % (time.time() - t0), flush=True)
print("SUMMARY equal=%d different=%d" % (ok, bad))
