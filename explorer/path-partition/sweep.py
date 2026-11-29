import random, pickle, sys, time
from multiprocessing import Pool
from pp import check
from search import descend
reps=pickle.load(open('icreps.pkl','rb'))
def work(k):
    ic=list(reps[k]); rng=random.Random(k); best=None; t0=time.time()
    tries=0
    while time.time()-t0<25:
        tries+=1
        if best is None:
            s=[rng.choice([1,1,1,rng.randint(1,10),rng.randint(5,50)]) for _ in range(9)]
            if check(s,ic) is not None: continue
        else:
            s=list(best)
            for _ in range(rng.randint(1,3)): s[rng.randrange(9)]+=rng.randint(1,10)
            if check(s,ic) is not None: continue
        s=descend(s,ic,rng)
        if best is None or sum(s)<sum(best): best=s
    return k,ic,best,tries
if __name__=='__main__':
    with Pool(4) as p:
        for k,ic,best,tries in p.imap_unordered(work,range(len(reps))):
            print(k, sum(best) if best else None, best, ic, tries, flush=True)
