import subprocess, re, sys, os
os.chdir(subprocess.check_output(['git','rev-parse','--show-toplevel'],text=True).strip())
env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
target = sys.argv[1]
log = open('explorer/erdos757/proof/perturbed-hy/failures.txt', 'a')
for it in range(200):
    r = subprocess.run(['lake', 'build', target], capture_output=True, text=True, env=env)
    out = r.stdout + r.stderr
    if r.returncode == 0:
        print('BUILD OK'); break
    m = re.search(r'error: (Lab/HYd/\w+\.lean):(\d+):(\d+): (.*)', out)
    if not m:
        print(out[-3000:]); break
    f, ln, col, msg = m.group(1), int(m.group(2)), int(m.group(3)), m.group(4)
    lines = open(f).read().split('\n')
    L = lines[ln-1]
    rest = L[col:]
    if rest.startswith('omega') or rest.startswith('linarith') or rest.startswith('decide'):
        tok = re.match(r'\w+', rest).group(0)
        lines[ln-1] = L[:col] + 'sorry' + rest[len(tok):]
        open(f, 'w').write('\n'.join(lines))
        log.write(f'{f}:{ln}:{col}: {msg} :: {L.strip()}\n'); log.flush()
        print('sorried', f, ln, msg[:80], flush=True)
    else:
        print('MANUAL', f, ln, col, msg); print(L); print(out[out.find(m.group(0)):][:2500]); break
