import subprocess, os, sys, time, resource
from concurrent.futures import ThreadPoolExecutor
ROOT='/home/user/zh/supp/lean'; OUT='/home/user/zh/replay'
mods=sorted(p[:-5].replace('/','.') for p in subprocess.check_output(['find','EHP','-name','*.lean'],cwd=ROOT,text=True).split())
mods.append('EHP')
done=set()
if os.path.exists(f'{OUT}/done.txt'):
    done={l.split()[0] for l in open(f'{OUT}/done.txt') if l.strip()}
heavy=set()
import glob
for fn in glob.glob(f'{OUT}/failed_round*.txt'):
    heavy|={l.split()[0] for l in open(fn) if l.strip()}
todo=[m for m in mods if m not in done]
light=[m for m in todo if m not in heavy]; hv=[m for m in todo if m in heavy]
print(len(mods),'modules,',len(todo),'to do',flush=True)
env=dict(os.environ); env['PATH']=os.path.expanduser('~/.elan/bin')+':'+env['PATH']
def run(m):
    t=time.time()
    r=subprocess.run(['lake','env','leanchecker',m],cwd=ROOT,env=env,capture_output=True,text=True)
    line=f'{m} rc={r.returncode} secs={time.time()-t:.1f}'
    with open(f'{OUT}/done.txt' if r.returncode==0 else f'{OUT}/failed.txt','a') as f: f.write(line+'\n')
    if r.returncode!=0:
        with open(f'{OUT}/failed_detail.txt','a') as f: f.write(line+'\n'+r.stdout[-2000:]+r.stderr[-2000:]+'\n')
with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv)>1 else 3) as ex: list(ex.map(run,light))
print('light done; heavy',len(hv),flush=True)
for m in hv: run(m)
print('finished',flush=True)
