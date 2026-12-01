"""Random near-cubic F7/Q8-free linear circuits on n points (CONJB case (A) shape), via conjb_caseA_anneal.random_start.
usage: python3 casea_gen.py n N seed > file"""
import sys,random
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from conjb_caseA_anneal import random_start
n,N,seed=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); rng=random.Random(seed)
for i in range(N):
    E=None
    while E is None: E=random_start(n,rng)
    print(tuple(sorted(tuple(sorted(e)) for e in E)),flush=True)
