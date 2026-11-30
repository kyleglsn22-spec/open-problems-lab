# mixgen: graphs that are not cubic (dead end, kept for the record)

`mixgen.c` is the mixed-degree sibling of `../cubgen.c`: an orderly generator for connected graphs with minimum
degree 3 and maximum degree `D ≥ 4`, avoiding given cycle lengths, and (by default) restricted to graphs with the
proven structure of a minimal counterexample (`../STRUCTURE.md`, lemmas M0–M5). It was built to see whether
structure lemmas let us push "no counterexample of any kind" past the 40 vertices of Ducoffe–Dumitru. They do not:
it grows about 2.2 times per vertex, about as fast as their SAT search. See `../STRUCTURE.md`, section 4, for the
timings and what would change this.

How it differs from `cubgen`:

- Every vertex gets a target degree when it is created. Rows of the canonical code end with a marker larger than any
  label, so in the canonical numbering vertex 0 has the largest degree `D`. Cubic graphs (`D = 3`) are not generated.
- Structure mode (default): no edge between two vertices of degree ≥ 4 (M1); every finished degree-3 vertex has a
  degree-3 neighbour (M2); at most `2n − 2` edges (M3); at most `n/3 − 1` vertices of degree ≥ 4 (M4); and the
  peeling test (M5, `-P` turns it off).
- `-X` turns structure mode off (plain generator), `-D d1:d2` picks the maximum degrees, `-H k` caps the number of
  vertices of degree ≥ 4 (for timing experiments only; not a proven restriction).

## Checks

```
cc -O2 -o mixgen mixgen.c
./mixgen 8 -f none -X -q        # TOTAL ... accepted=2584
```

| Check | Result |
| --- | --- |
| All connected graphs with minimum degree ≥ 3 that are not cubic, 5 to 8 vertices (`-f none -X`), against OEIS A007111 minus the cubic ones (A002851) and the one disconnected graph on 8 vertices | 3, 17, 150, 2,584: exact match |
| Forbidding 3, 5 or {3, 5} (`-X`), against an independent Python filter of the plain output: 7 and 8 vertices (all `D`), 9 vertices (`D` = 4, 5; 11,273 graphs) | exact match (at 9: 22, 13, 11) |
| Structure mode (M1–M5) with and without forbidden cycles, and with M5 off (`-P`), against the same filter with M1–M4 and M5 | exact match (at 9, `D` = 4, 5: 54 with M5, 58 without; 4, 2, 1 with forbidden 3, 5, {3, 5}) |

The plain run at 9 vertices with all maximum degrees is very slow (the canonicity test tries every order of the
children of a high-degree vertex), so the 9-vertex rows stop at `D = 5`.

The Python filter (`check_mixgen.py`) parses graph6 itself and shares no code with `mixgen.c`.
