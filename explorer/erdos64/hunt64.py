#!/usr/bin/env python3
"""Erdos #64 helper: search for a cubic graph with no cycle of length 4, 8, 16, 32, ...

Wraps the C generator cubgen.c (in this folder).  Commands:

  python3 hunt64.py selftest
      Compiles cubgen.c and checks it against known counts.  Prints SELFTEST PASS.

  python3 hunt64.py run --n 52 --res 0:12 --log logs/n52-c00.json
      Runs shards (residues) 0..11 of the 256 top-level shards for 52 vertices.
      Resumable: rerun the same command after a restart and finished shards are skipped.

  python3 hunt64.py run --n 56 --res 37 --sub 22:16:0:8 --log logs/n56-r037-s0.json
      Runs top shard 37 only, cut further at vertex 22 into 16 pieces, pieces 0..7.

  python3 hunt64.py run --n 58 --res 226 --sub 22:256:0:1 --sub2 30:32:0:4 --log logs/n58-c24-s00.json
      For a piece that is still too heavy: cut it again at a deeper vertex (here 30) into 32 pieces, pieces 0..3.

  Add --ckpt LEVEL:MOD to any run to checkpoint INSIDE each unit (for long units that a restart
  would otherwise lose).  Each unit is then run as MOD slices at a vertex LEVEL deeper than any
  --sub/--sub2 level, and every finished slice is saved in the log under "partial".  Rerunning the
  same command (same --ckpt) resumes at the next unfinished slice.  When all MOD slices are done
  they are merged into one normal "done" entry, marked "ckpt": "LEVEL:MOD".  "accepted" and "hits"
  are exactly what an unsplit run gives; "nodes" is a bit higher, because the part of the tree
  above LEVEL is walked once per slice.  Example: --ckpt 34:16 for a unit split with --sub2 at 30.

Exit code 2 and a line starting with "HIT" means a counterexample candidate was found:
stop and post the graph6 string in the issue.
"""
import argparse
import json
import os
import shutil
import subprocess
import sys
import time

VERSION = "erdos64-hunt 1.0"
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "cubgen.c")
SPLIT_LEVEL = 14   # top split level; 256 shards cover it one split node each
SPLIT_MOD = 256


def binary_path():
    return os.path.join(HERE, "cubgen")


def build():
    out = binary_path()
    if os.path.exists(out) and os.path.getmtime(out) >= os.path.getmtime(SRC):
        return out
    cc = shutil.which("gcc") or shutil.which("cc") or shutil.which("clang")
    if not cc:
        sys.exit("tool_problem: no C compiler (gcc/cc/clang) found")
    subprocess.check_call([cc, "-O3", "-o", out, SRC])
    return out


def run_cubgen(args):
    """Run cubgen and return (accepted, hits list, nodes, secs, DONE lines)."""
    p = subprocess.run([binary_path()] + [str(a) for a in args] + ["-q"],
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if p.returncode != 0:
        raise RuntimeError("cubgen failed: " + p.stderr)
    hits = [l.split()[1] for l in p.stderr.splitlines() if l.startswith("HIT")]
    tot = [l for l in p.stderr.splitlines() if l.startswith("TOTAL")][-1]
    f = dict(kv.split("=") for kv in tot.split()[1:])
    return int(f["accepted"]), hits, int(f["nodes"]), p.stderr


def count(n, forb):
    acc, hits, _, _ = run_cubgen([n, "-f", forb])
    return acc


# (n, forbidden lengths, expected number of connected cubic graphs)
KNOWN = [
    # all connected cubic graphs (OEIS A002851)
    *[(n, "none", c) for n, c in [(4, 1), (6, 2), (8, 5), (10, 19), (12, 85), (14, 509), (16, 4060), (18, 41301)]],
    # girth >= 4 (A014371)
    *[(n, "3", c) for n, c in [(6, 1), (8, 2), (10, 6), (12, 22), (14, 110), (16, 792), (18, 7805)]],
    # girth >= 5 (A014372)
    *[(n, "3,4", c) for n, c in [(10, 1), (12, 2), (14, 9), (16, 49), (18, 455), (20, 5783)]],
    # no 4-cycles, triangles allowed (checked against nauty geng -c -d3 -D3 -f)
    *[(n, "4", c) for n, c in [(16, 269), (18, 2761)]],
    # no 4- and no 8-cycles (regression values of this program; n = 22 and 24 cross-checked
    # with the independent check_cycles.py, see README)
    *[(n, "4,8", c) for n, c in [(22, 0), (24, 4), (26, 23), (28, 251)]],
    # the real target: no 4-, 8-, 16-cycles
    *[(n, "4,8,16", c) for n, c in [(24, 0), (28, 0), (30, 0)]],
]


def selftest():
    build()
    t0 = time.time()
    for n, forb, want in KNOWN:
        got = count(n, forb)
        if got != want:
            print("SELFTEST FAIL n=%d forbidden=%s expected %d got %d" % (n, forb, want, got))
            sys.exit(1)
    # sharding check: the 256 top shards (and a sub-split) must partition the search
    total = 0
    for r in range(0, 256):
        acc, _, _, _ = run_cubgen([26, "-f", "4,8", "-s", SPLIT_LEVEL, "-m", SPLIT_MOD, "-r", r])
        total += acc
    if total != 23:
        print("SELFTEST FAIL shards at n=26 sum to %d, expected 23" % total)
        sys.exit(1)
    sub = sum(run_cubgen([28, "-f", "4,8", "-s", 8, "-m", 3, "-r", 2, "-S", "14:5:%d" % k])[0] for k in range(5))
    whole = run_cubgen([28, "-f", "4,8", "-s", 8, "-m", 3, "-r", 2])[0]
    if sub != whole:
        print("SELFTEST FAIL sub-split sums to %d, expected %d" % (sub, whole))
        sys.exit(1)
    # nested split: a second, deeper split of one sub piece must partition that piece
    piece = run_cubgen([30, "-f", "4,8", "-s", 8, "-m", 3, "-r", 2, "-S", "14:5:1"])[0]
    nested = sum(run_cubgen([30, "-f", "4,8", "-s", 8, "-m", 3, "-r", 2, "-S", "14:5:1", "-S", "20:7:%d" % k])[0]
                 for k in range(7))
    if nested != piece:
        print("SELFTEST FAIL nested split sums to %d, expected %d" % (nested, piece))
        sys.exit(1)
    print("SELFTEST PASS %s (%d known counts, shard checks) in %.0f s" % (VERSION, len(KNOWN), time.time() - t0))


def parse_res(s):
    """'A:B' (B excluded), 'A', or a comma-separated list of those -> sorted list of shards"""
    out = []
    for part in s.split(","):
        if ":" in part:
            a, b = part.split(":")
            out.extend(range(int(a), int(b)))
        else:
            out.append(int(part))
    return sorted(set(out))


def load_log(path):
    if path and os.path.exists(path):
        with open(path) as f:
            return json.load(f)
    return None


def save_log(path, log):
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(log, f, indent=1)
    os.replace(tmp, path)


def run(a):
    build()
    shards = parse_res(a.res)
    units = []
    sub = None
    if a.sub:
        lvl, mod, s0, s1 = [int(x) for x in a.sub.split(":")]
        sub = {"level": lvl, "mod": mod, "res": [s0, s1]}
        units = [(r, k) for r in shards for k in range(s0, s1)]
    else:
        units = [(r, None) for r in shards]
    sub2 = None
    if a.sub2:
        if not sub:
            sys.exit("--sub2 needs --sub")
        lvl2, mod2, t0_, t1_ = [int(x) for x in a.sub2.split(":")]
        if lvl2 <= sub["level"]:
            sys.exit("--sub2 level must be deeper than the --sub level")
        sub2 = {"level": lvl2, "mod": mod2, "res": [t0_, t1_]}
    units = [(r, k, None) for r, k in units] if sub2 is None else [(r, k, j) for r, k in units for j in range(t0_, t1_)]
    params = {"n": a.n, "forbidden": "4,8,16 during generation; every power of 2 up to n checked at the end",
              "split_level": SPLIT_LEVEL, "split_mod": SPLIT_MOD, "res": a.res, "sub": sub}
    if sub2:
        params["sub2"] = sub2
    log = load_log(a.log)
    if log is None:
        log = {"script": "hunt64.py", "version": VERSION, "params": params, "done": [], "hits": [],
               "complete": False, "started_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    elif log["params"] != params:
        sys.exit("log file %s was made with different parameters; use a new --log name" % a.log)
    done = {(d["res"], d.get("sub"), d.get("sub2")) for d in log["done"]}
    ck = None
    if a.ckpt:
        cl, cm = [int(x) for x in a.ckpt.split(":")]
        deepest = max([SPLIT_LEVEL] + ([sub["level"]] if sub else []) + ([sub2["level"]] if sub2 else []))
        if cl <= deepest:
            sys.exit("--ckpt level must be deeper than every split level (deepest is %d)" % deepest)
        ck = (cl, cm)
    for r, k, j in units:
        if (r, k, j) in done:
            continue
        args = [a.n, "-f", "4,8,16", "-s", SPLIT_LEVEL, "-m", SPLIT_MOD, "-r", r]
        if k is not None:
            args += ["-S", "%d:%d:%d" % (sub["level"], sub["mod"], k)]
        if j is not None:
            args += ["-S", "%d:%d:%d" % (sub2["level"], sub2["mod"], j)]
        if ck is None:
            t0 = time.time()
            acc, hits, nodes, _ = run_cubgen(args)
            secs = round(time.time() - t0, 1)
        else:
            key = "%d/%s/%s|%d:%d" % (r, k, j, ck[0], ck[1])
            part = log.setdefault("partial", {}).setdefault(key, [])
            have = {e["slice"] for e in part}
            for t in range(ck[1]):
                if t in have:
                    continue
                t0 = time.time()
                acc_t, hits_t, nodes_t, _ = run_cubgen(args + ["-S", "%d:%d:%d" % (ck[0], ck[1], t)])
                part.append({"slice": t, "accepted": acc_t, "hits": hits_t, "nodes": nodes_t,
                             "secs": round(time.time() - t0, 1)})
                save_log(a.log, log)
                print("  checkpoint %s slice %d/%d: %d nodes, hits %d" % (key, t + 1, ck[1], nodes_t, len(hits_t)),
                      flush=True)
                if hits_t:
                    break
            acc = sum(e["accepted"] for e in part)
            hits = [h for e in part for h in e["hits"]]
            nodes = sum(e["nodes"] for e in part)
            secs = round(sum(e["secs"] for e in part), 1)
            if not hits:
                del log["partial"][key]
                if not log["partial"]:
                    del log["partial"]
        entry = {"res": r, "sub": k, "accepted": acc, "hits": len(hits), "nodes": nodes, "secs": secs}
        if ck is not None:
            entry["ckpt"] = "%d:%d" % ck
        if j is not None:
            entry["sub2"] = j
        log["done"].append(entry)
        log["hits"].extend(hits)
        save_log(a.log, log)
        print("shard %d%s%s: %d nodes, %.1f s, hits %d" % (r, "" if k is None else "/%d" % k, "" if j is None else "/%d" % j,
                                                       nodes, secs, len(hits)),
              flush=True)
        for h in hits:
            print("HIT", h, flush=True)
        if hits:
            print("STOP: post the HIT line above in the issue right away.")
            sys.exit(2)
    log["complete"] = True
    log["finished_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    log["total_nodes"] = sum(d["nodes"] for d in log["done"])
    save_log(a.log, log)
    print("CHUNK COMPLETE n=%d res=%s%s%s, %d units, no hits" % (a.n, a.res, "" if not sub else " sub=" + a.sub,
                                                               "" if not sub2 else " sub2=" + a.sub2,
                                                             len(log["done"])))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sp = ap.add_subparsers(dest="cmd", required=True)
    sp.add_parser("selftest")
    r = sp.add_parser("run")
    r.add_argument("--n", type=int, required=True)
    r.add_argument("--res", required=True, help="top shards: A:B (B excluded), A, or a comma list of those")
    r.add_argument("--sub", help="LEVEL:MOD:A:B extra split of each top shard")
    r.add_argument("--sub2", help="LEVEL:MOD:A:B second, deeper split inside each --sub piece")
    r.add_argument("--ckpt", help="LEVEL:MOD checkpoint inside each unit (see top of file)")
    r.add_argument("--log", required=True)
    a = ap.parse_args()
    if a.cmd == "selftest":
        selftest()
    else:
        run(a)


if __name__ == "__main__":
    main()
