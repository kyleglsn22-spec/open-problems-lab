# How long can a box-free 17 × 17 × m box be? (data, 2026-12-02; no claim)

- `ladder.py a b m`: plain SAT for a box-free `a × b × m` colouring (one colour-swap fix). `plain17.jsonl`: 17 × 17 × m
  for m = 7, 8, 10, 11, 12, 13 all TIMEOUT at 900 s (CaDiCaL 1.9.5). This measures the solver, not the mathematics.
- `seeded2.py CUBE 30`: keep a 16 × 16 × m piece (m random levels, any axis) of a known 16-cube and ask for one new
  row and one new column. `seeded.log`: for `cube16.txt` (doubled), `extend/cube16_nondoubled.txt` and
  `extend/ext_12_0_4-4-4.txt`, m = 7 is reached on 8 of the 9 (cube, axis) choices (for `ext_12_0_4-4-4.txt` axis 0 only m = 6
  within the 30 tries), and no try succeeds at m = 8 on any of the 8 choices that reached m = 7 (30 random level choices each; not exhaustive;
  m = 8 was not tried for `ext_12_0_4-4-4.txt` axis 0, since the script stops at the first failing m).
- `box17x17x7.txt`: a box-free 17 × 17 × 7 colouring (from `witness7.py`, seed `cube16_nondoubled.txt`, levels
  2, 4, 6, 9, 11, 13, 15); 0 monochromatic boxes by brute force.

Longest 17 × 17 × m box known to us: m = 7.
