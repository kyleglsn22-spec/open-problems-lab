"""Enumerate all ordered progression structures of 12-point (4,5)-sets with at most 10 progressions and
largest Sidon subset 7 (tau = 5), one explicit integer set per structure. Output: blocks12.json"""
import json, sys
from cell import search
found = []
res, info = search(12, 10, 5, tlim=float(sys.argv[1]) if len(sys.argv) > 1 else 3000, enumerate_all=True, found=found)
print(res, "structures:", len(found), "without exact set:", sum(1 for e, A in found if A is None))
json.dump([{"edges": e, "set": A} for e, A in found], open("blocks12.json", "w"))
