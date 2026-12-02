# Rolling-table hunt for a box-free 17-cube (helper chunks)

**Question.** Is there a box-free 17-cube of the form `c(x,y,z) = M[(x−z) mod 17][(y−z) mod 17]` for a 17 × 17
table `M`? This is the form of Jac0xb's box-free 11-cube. It works instantly for every n = 3, …, 11 and is open at
12, 13, 15 and 17 (`../symsweep/README.md`; the class `A(17; 1,1,1)` there). Kyle chose (Dec 2) to run it as a hunt
on helper seats.

**Split (`rt.py`).** Translating x shifts the rows of `M`, so any row can be row 0. Translating y shifts the columns,
multiplying every coordinate by a unit u maps `M[a][b] → M[ua][ub]`, and swapping colours complements `M`; together
these act on row 0 as `b ↦ ub + s` plus complement. So WLOG row 0 is the smallest string in its orbit under
AGL(1,17) × complement: **261 pieces**, each fixing row 0 (17 bits) and leaving 272 unknowns. Every rolling-table
17-cube lies in at least one piece.

**What it can and cannot show.** At n = 11 two of the 15 pieces give a cube within a minute, but the others do not
refute within a minute. So at 17 this is a **hunt**: a SAT piece is a 17-cube (re-checked box by box), but UNSAT
for all 261 pieces is not expected within the cap. A TIMEOUT is a real result; report it.

**Running a chunk.** Chunk J = pieces 4J..4J+3, run 4 at a time with a 1-hour cap each (about 1 h on 4 cores):

    python3 rt.py selftest
    python3 rt.py chunk --id J --log ../logs/rt17-J.jsonl      # J = 0..65 (chunk 65 has pieces 260 only)

Requires `python-sat` (CaDiCaL 1.5.3). A HIT prints `HIT: piece I verified True`; report it at once.
