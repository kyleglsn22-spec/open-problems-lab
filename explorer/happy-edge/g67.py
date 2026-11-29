import sys, pickle
from multiprocessing import Pool
sys.argv=['x','6']
exec(open('g6.py').read().split("if __name__")[0])
G6=pickle.load(open('G6.pkl','rb')); C7=pickle.load(open('C7.pkl','rb'))
S7=list({g for g,t,v in C7})
def ch(gs):
    ins=[];meta=[]
    for g in gs:
        for h in S7:
            for a,b in ((g,h),(h,g)):
                for var in (1,3):
                    c=cinst(a,b,var)
                    if c: ins.append(c[0]); meta.append((a,b,var,c[1]))
    res=batch(ins)
    return [(a,b,var) for (a,b,var,L),r in zip(meta,res) if 0<=r<=L]
def pt(gs):
    ins=[]
    for g in gs:
        mm,SI,SF=g; R=mm+1; W=mm+2; n=mm+3
        TI=list(SI)+[(0,R),(0,W)]; TF=list(SF)+[(0,R),(R,W)]
        miss=len(set(TF)-set(TI)); ins.append(enc(n,miss+2,2,TI,TF,(0,R)))
    res=batch(ins); return [g for g,r in zip(gs,res) if r>=0]
if __name__=='__main__':
    print('S7',len(S7),flush=True)
    chunks=[G6[i:i+100] for i in range(0,len(G6),100)]
    with Pool(4) as p:
        C=[x for part in p.imap_unordered(ch,chunks) for x in part]
        print('g6-S7 compatible',len(C),flush=True)
        P=[x for part in p.imap_unordered(pt,chunks) for x in part]
    print('g6 outward-parkable',len(P),flush=True)
    pickle.dump((C,P),open('g67.pkl','wb'))
