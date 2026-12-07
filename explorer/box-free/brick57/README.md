# 5 × 7 × 52 by one-axis doubling (Alm–Miller Problem 3)

Alm and Miller (arXiv 2611.19635, Problem 3) ask for N(a, b), the largest c such that the a × b × c grid
has a 2-colouring with no monochromatic box. For (5, 7) they show 50 ≤ N(5, 7) ≤ 52 (the upper bound is
their layer bound, since ρ(5, 7) = 8) and conjecture N(5, 7) = 50.
*Update (2026-12-07): this is no longer open. Genkin's preprint (Zenodo, v1 20 Nov 2026) and Trit3 (22 Nov
2026) each gave a 5 × 7 × 51 block, and Genkin's v2 (doi:10.5281/zenodo.24457907, 23 Nov 2026) proves N(5, 7) = 52.
All predate this note.*

**Idea (doubling along one axis).** Take L layers whose monochromatic rectangles sit in pairwise
different *positions* (row pair × column pair), ignoring colour. Add the colour-flipped copy of every
layer. A flipped copy has the same rectangle positions in the opposite colour, so it never clashes with
its own original, and it cannot clash with another layer because the positions are disjoint. The stack
of 2L layers is box-free. This is the 2-colour cube doubling rule of BF-5 applied to one axis only; the
Alm–Miller 5 × 5 × 100 construction has exactly this form.

For (5, 7), 26 such layers would give N(5, 7) = 52 and disprove the conjecture. 26 × 8 = 208 of the
210 positions would be used, so every layer has exactly 8 rectangles and only 2 positions stay free.

**Catalogue.** `enum.c` lists every 5 × 7 layer with exactly 8 monochromatic rectangles (2,192,400 up to
colour flip; none has 7, so ρ(5, 7) = 8 is confirmed). `orbits.py` splits them into **6 classes** under
row permutations × column permutations × colour flip (orbit sizes 1,209,600, 1,209,600, 604,800, 604,800,
604,800, 151,200). Every layer has a different position set. No nontrivial row/column symmetry can help:
an involution fixes at least 6 positions, and a fixed position can't be used, which leaves fewer than 208.

**Search.** `brick.py run --rep K` fixes layer 0 to class K (K = 0 to 5; together they cover every case)
and asks CaDiCaL for the other 25 layers. A plain search without this split ran 40 minutes with no answer.

```
python3 -I brick.py selftest          # rebuilds Alm–Miller 5x5x100 and a small 5x7 case (~20 s)
python3 -I brick.py run --rep K --secs 4500 --log logs/rep-K.json
```

`SAT` = a box-free 5 × 7 × 52 (the script re-checks every box itself). `UNSAT` for all six classes would
show that one-axis doubling cannot reach 52 (it would *not* prove N(5, 7) < 52). `TIMEOUT` is inconclusive.

## Evidence on smaller bricks (2026-12-01)

The same construction with no symmetry split (`smaller.py`, at most 15 min each, one core) gives:

| Brick | Layer bound (Alm–Miller Table 3) | One-axis doubling | Time |
| --- | --- | --- | --- |
| 3 × 7 | 126 (attained in their paper) | **126** | 3 s |
| 4 × 7 | 126 (attained in their paper) | **126** | 16 s |
| 3 × 8 | 84 (not marked attained) | **84**, so N(3, 8) = 84 | 1 s |
| 4 × 8 | 84 (not marked attained) | **84**, so N(4, 8) = 84 | 18 s |
| 5 × 8, 6 × 7, 6 × 8, 7 × 7 | 46, 52, 46, 42 | no answer in 15 min | |

Certificates are in `certs/` (one layer per entry, rows of 0/1). Each one was checked by `brick.verify` and by a second independent
counter (every rectangle position is monochromatic at most once per colour across all layers). Cooper, Fenner and
Purewal (2011) say they had matching lower bounds "in many cases" without listing them, so N(3, 8) and N(4, 8) may
already be known to them. Alm–Miller's table does not mark them as attained.
