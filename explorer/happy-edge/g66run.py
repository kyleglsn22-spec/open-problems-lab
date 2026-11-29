import sys, pickle
FR=float(sys.argv[1])
import builtins; builtins.FR=FR
exec(open('g66.py').read())
if __name__=='__main__':
    from multiprocessing import Pool
    out=open(f'g66_{FR}.txt','w')
    with Pool(4) as p:
        for k,part in enumerate(p.imap_unordered(ch,range(len(P)),chunksize=8)):
            for x in part: out.write(repr(x)+'\n'); out.flush(); print('COMPAT',x,flush=True)
            if k%1000==0: print('done',k,flush=True)
    print('finished',flush=True)
