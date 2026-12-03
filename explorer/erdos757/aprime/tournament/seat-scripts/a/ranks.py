from lib import *
from tk import has_f7,has_q8,comb,bits
def rank_mod(rows,p):
    rows=[r[:] for r in rows]; rk=0; ncol=len(rows[0])
    for c in range(ncol):
        piv=None
        for i in range(rk,len(rows)):
            if rows[i][c]%p: piv=i;break
        if piv is None: continue
        rows[rk],rows[piv]=rows[piv],rows[rk]
        inv=pow(rows[rk][c],-1,p); rows[rk]=[x*inv%p for x in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]%p:
                f=rows[i][c]; rows[i]=[(x-f*y)%p for x,y in zip(rows[i],rows[rk])]
        rk+=1
    return rk
def inc(n,E): return [[1 if v in e else 0 for v in range(n)] for e in E]
if __name__=='__main__':
    B=block_edges()
    for name,E in B.items():
        M=inc(14,E)
        print(name,'rank2',rank_mod(M,2),'rank3',rank_mod(M,3),'rank5',rank_mod(M,5))
        # F3 colourings: solutions x with x_a+x_b+x_c=0
        sols=[]
        for x in itertools.product(range(3),repeat=14):
            if x[0]!=0: break
            if all((x[a]+x[b]+x[c])%3==0 for a,b,c in E): sols.append(x)
        for x in sols:
            if len(set(x))>1:
                mono=sum(1 for e in E if len({x[v] for v in e})==1)
                print('   col sizes',sorted(x.count(i) for i in range(3)),'mono',mono)
