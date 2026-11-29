import subprocess, sys, pickle
from multiprocessing import Pool
from gad import nc_trees
from compat import single, pair, G7
def enc(n,L,mode,I,F,free=None):
    s=f"{n} {L} {mode}\n"+"\n".join(f"{a} {b}" for a,b in I)+"\n"+"\n".join(f"{a} {b}" for a,b in F)+"\n"
    if free: s+=f"{free[0]} {free[1]}\n"
    return s
def batch(insts):
    out=subprocess.run(['./flipb'],input=''.join(insts),capture_output=True,text=True).stdout.split()
    return [int(x) for x in out]
m=int(sys.argv[1])
TIs=nc_trees(m+1); TFs=[tuple((a+1,b+1) for a,b in t) for t in nc_trees(m+1)]
def gchunk(SI):
    jobs=[];ins=[]
    for SF in TFs:
        TI=list(SI)+[(0,m+1)]; TF=list(SF)+[(0,m+1)]
        miss=len(set(TF)-set(TI))
        if miss==0: continue
        jobs.append(((m,SI,SF),miss)); ins.append(enc(m+2,miss+3,1,TI,TF))
    res=batch(ins)
    return [g for (g,miss),r in zip(jobs,res) if r>miss]
def cinst(g1,g2,var):
    h1=single(g1); h2=single(g2); P=pair(h1,h2,var)
    if P is None: return None
    n,I,F,_=P; v=h1[0]-1; miss=len(set(F)-set(I))
    return enc(n,miss+2,3,I,F,(0,v)), miss+2
def cchunk(gs):
    ins=[];meta=[]
    for g in gs:
        for tag,(a,b) in (('gG',(g,G7)),('Gg',(G7,g)),('gg',(g,g))):
            for var in (1,3):
                c=cinst(a,b,var)
                if c: ins.append(c[0]); meta.append((g,tag,var,c[1]))
    res=batch(ins)
    return [(g,tag,var) for (g,tag,var,L),r in zip(meta,res) if 0<=r<=L]
if __name__=='__main__':
    with Pool(4) as p:
        G=[g for part in p.imap_unordered(gchunk,TIs,chunksize=4) for g in part]
    print('gadgets',m,len(G),flush=True); pickle.dump(G,open(f'G{m}.pkl','wb'))
    chunks=[G[i:i+50] for i in range(0,len(G),50)]
    with Pool(4) as p:
        C=[x for part in p.imap_unordered(cchunk,chunks) for x in part]
    print('compatible',len(C),flush=True); pickle.dump(C,open(f'C{m}.pkl','wb'))
    from collections import Counter; print(Counter((t,v) for g,t,v in C))
