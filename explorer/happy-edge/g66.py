import sys, pickle, random
from multiprocessing import Pool
sys.argv=['x','6']
exec(open('g6.py').read().split("if __name__")[0])
C,P=pickle.load(open('g67.pkl','rb'))
frac=float(sys.argv[1]) if len(sys.argv)>1 else 1
def ch(i):
    random.seed(i); ins=[];meta=[]
    a=P[i]
    for b in P:
        if random.random()>FR: continue
        for var in (1,3):
            c=cinst(a,b,var)
            if c: ins.append(c[0]); meta.append((a,b,var,c[1]))
    res=batch(ins)
    return [(a,b,var) for (a,b,var,L),r in zip(meta,res) if 0<=r<=L]
