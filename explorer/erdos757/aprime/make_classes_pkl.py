"""Write the cached class list used by several 757-22 scripts: python3 make_classes_pkl.py NMAX OUT.pkl (NMAX = 12: ~55 min)."""
import os, pickle, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
NMAX = int(sys.argv[1]); OUT = sys.argv[2]; sys.argv = [sys.argv[0], str(NMAX)]
import forced_vertices as fv
pickle.dump(fv.enumerate_classes(), open(OUT, 'wb'))
