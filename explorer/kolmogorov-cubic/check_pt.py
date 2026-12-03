import sys, random, pickle
import mpmath as mp
from climb import Ls, jac, newton
from homotopy import climb
mp.mp.dps = 60
s = int(sys.argv[1]); kmax = int(sys.argv[2])
random.seed(s)
p = [mp.mpf(random.uniform(-3, 3)) for _ in range(8)]
p, ok = newton(p, 1)
p, k = climb(p, 2, kmax=kmax, tag=f"seed {s}")
pickle.dump([str(x) for x in p], open(f"logs/pt_seed{s}_k{kmax}.pkl", "wb"))
f0, J = jac(p, kmax)
L = Ls(p, kmax + 2)
print("L:", [mp.nstr(x, 6) for x in L])
# singular values of row-normalised Jacobian
import numpy as np
Jn = np.array([[float(J[i, j]) for j in range(8)] for i in range(kmax)])
Jn = Jn / np.linalg.norm(Jn, axis=1, keepdims=True)
print("sv:", np.linalg.svd(Jn, compute_uv=False))
print("p:", [mp.nstr(x, 40) for x in p])
