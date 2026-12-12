# Density of the auxiliary graph Γ (Erdős #64, STRUCTURE.md section 6)

`gamma_density.c h S` answers: is there a 2-degenerate graph on `h` vertices with at least `2h − S` edges and no
cycle of length 4, 8, 16, 32 or 64? It builds graphs vertex by vertex, each new vertex joining at most two earlier
ones (every 2-degenerate graph arises this way), with no symmetry pruning, and checks the new cycles through each
new vertex by listing all paths between its two neighbours. Prints a witness edge list if one exists.

```
cc -O2 -o gamma_density gamma_density.c
for h in $(seq 3 12); do for s in $(seq 3 8); do ./gamma_density $h $s | tail -1 | grep -q found=1 && { echo "h=$h s=$s"; break; }; done; done
python3 check_small.py 7      # independent brute force over all edge sets, h <= 7
```

Results (smallest deficiency `s(h) = 2h − e`): 3, 4, 4, 5, 5, 5, 6, 6, 7, 7 for `h = 3..12`. The brute force agrees
for `h ≤ 7`. For `h ≤ 12` only the 4- and 8-cycle bans can matter (no room for a 16-cycle).

Heuristic lower bounds for larger `h`: `gamma_anneal.c`, `verify_gamma.py`, `results/`, and `../ideas/gamma-anneal.md` (evidence only).
