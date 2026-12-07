import sys, subprocess, json, os
n_list = [13, 14]
specs = []
for n in n_list:
    for a in range(1, n+1):
        for b in range(a, n+1):
            for c in range(b, n+1):
                if b >= 2 and a+b+c-1 == n: specs.append(f"theta:{a},{b},{c}")
    for p in range(3, n+2):
        for q in range(p, n+2):
            for s in range(0, n):
                if p+q+s-1 == n: specs.append(f"db:{p},{q},{s}")
wid, nw = int(sys.argv[1]), int(sys.argv[2])
done = set()
res = "/mnt/project-files/thrackle-audit/census_results.jsonl"
os.makedirs(os.path.dirname(res), exist_ok=True)
for i, s in enumerate(specs):
    if i % nw != wid: continue
    if os.path.exists(res) and any(json.loads(l)["spec"] == s for l in open(res) if l.strip()): continue
    out = subprocess.run(["timeout", "7000", "python3", "isolve.py", s, "4", "6900", "-1", "T"], capture_output=True, text=True, env=dict(os.environ, CUTLIM="400")).stdout.strip().splitlines()
    line = out[-1] if out else json.dumps({"spec": s, "result": "CRASH"})
    with open(res, "a") as fh: fh.write(line + "\n")
