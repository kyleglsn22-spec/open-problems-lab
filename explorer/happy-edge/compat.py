import subprocess
from mix import half as _h, pair, G7, place
def single(g):
    m=g[0]; R=m+1; I,F=place(g,0,list(range(1,m+1)),R)
    return (m+2, I+[(0,R)], F+[(0,R)], 0)
def compat(g1,g2,var=1):
    h1=single(g1); h2=single(g2)
    P=pair(h1,h2,var)
    if P is None: return None
    n,I,F,_=P; v=h1[0]-1
    miss=len(set(F)-set(I))
    inp=f"{n} {miss+2} 3\n"+"\n".join(f"{a} {b}" for a,b in I)+"\n"+"\n".join(f"{a} {b}" for a,b in F)+f"\n0 {v}\n"
    out=subprocess.run(['./flip2'],input=inp,capture_output=True,text=True).stdout
    return any('FOUND' in l for l in out.split('\n'))
if __name__=='__main__':
    print('G7-G7', compat(G7,G7))
