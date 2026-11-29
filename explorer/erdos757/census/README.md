# Erdős #757 census tools (task T2) and realisability checks

- `census.py`: SAT search (CaDiCaL) for ORDERED abstract progression structures in a cell `(n, m, τ ≥ t)`, with lazy
  τ and F7 cuts; every solution is classified exactly by `realise.py`. Self-test: `python3 census.py selftest`
  (F7 has 6 monotone orderings up to reflection, none realisable). The ordered sweep is slow above 12 points
  (lazy τ cuts), so it was paused; nothing found up to the cells it finished (all UNSAT except F7 at (7,5,3)).
- `realise.py`: exact realisability of an ordered structure (Motzkin certificate for order infeasibility via an
  exact simplex; exact row-space test for forced relations), with deletion-minimal cores.
- `realise_unordered.py`: realisability in any order. Results (for the proof seats): all 30 members of the
  Henning–Yeo H10 family (`Lab/HenningYeo/Framework.lean`, `gadget l a b`) are realisable, and each realisation is
  a 10-point record set (7 APs, largest Sidon subset 6, checked by brute force); F7 minus any line is realisable.
- `glue_h10.py`: the 24 "pendant H10 on a centre line" configurations of PR 283, in their smallest form (all outside
  vertices new), are all realisable as 22-point (4,5)-sets.
