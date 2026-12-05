import random, itertools
random.seed(11)
def stats(M):
    n=20
    cols=list(zip(*M)); rho=[sum(c)-10 for c in cols]; rhop=[sum(r)-10 for r in M]
    s=sum(a*a for a in rho); sp=sum(a*a for a in rhop); d=sum(rho)
    def side(V):
        S1=S2=D2=X=0
        for i in range(n):
            for j in range(i):
                e1=5-sum(a&b for a,b in zip(V[i],V[j])); e0=5-sum((1-a)&(1-b) for a,b in zip(V[i],V[j]))
                S1+=e1+e0; S2+=(e1+e0)**2; D2+=(e1-e0)**2; X+=e1*(e1-1)+e0*(e0-1)
        return S1,S2,D2,X
    return s,sp,d,side(cols),side(M),rho
ok=True
for trial in range(60):
    p=random.choice([.5,.5,.3,.7,.45])
    M=[[int(random.random()<p) for _ in range(20)] for _ in range(20)]
    if trial%3==0:  # row-balanced
        M=[random.sample([1]*10+[0]*10,20) for _ in range(20)]
    s,sp,d,(S1c,S2c,D2c,Xc),(S1r,S2r,D2r,Xr),rho=stats(M)
    ok&= S1c==100-sp and S1r==100-s          # I1
    ok&= D2c==18*s+d*d and D2r==18*sp+d*d    # I2
    ok&= S2c==S2r                            # I3
    ok&= 8*(sp-s)==(Xr-Xc)                   # I4
    ok&= Xc+Xr==S2c-200+10*(s+sp)+d*d        # Y11 identity
    ok&= 2*(Xc+Xr)>=19*(s+sp)-200            # Y11 inequality
print('I1,I2,I3,I4 and Y11 identity/inequality on 60 random 20x20 matrices:',ok)
# Y1 (D): sum_{i<j}|b_i+b_j| >= 9 sum|b_i| : adversarial hill-climb over integer 20-vectors in [-10,10] and reals
def ratio(b):
    den=sum(abs(x) for x in b)
    return sum(abs(b[i]+b[j]) for i in range(20) for j in range(i))/den if den else 99
best=99
for rep in range(300):
    b=[random.randint(-4,4) for _ in range(20)]
    r=ratio(b)
    for it in range(400):
        i=random.randrange(20); old=b[i]; b[i]=random.randint(-10,10); r2=ratio(b)
        if r2<=r: r=r2
        else: b[i]=old
    best=min(best,r)
print('min ratio found for (D):',best)
