# N₃(20): an idea-seat pass on the bounded question (2026-12-04)

Status: **notes, unaudited. No new bound and no new record.** `80 ≤ N₃(20) ≤ 88` stands (see the N₃(20) entry in
`RESULTS.md`). This file records one fresh seat's routes toward "below 88" or "above 80", the cheapest test run on
each, and what survived. Everything here took minutes of CPU; nothing long was run.

`N₃(20)` = the largest number of constant cells (all three slices equal) in a box-free 20 × 20 × 3 stack. The
target `N₃(20) ≤ 84` would give "no box-free 20-cube" (`../upper/README.md`).

## 1. Three equivalent ways to state the problem

Write the slices as ±1 matrices `S₀, S₁, S₂` and give every cell its type in `{0,1}³`.

**(a) Eight-part partition.** A stack is the same thing as a partition of the grid into `T₁` (type 111), `T₀`
(000) and six sets `X₁..X₆` (the six non-constant types) such that `T₁∪X₁, T₁∪X₂, T₁∪X₃, T₀∪X₄, T₀∪X₅, T₀∪X₆`
are C4-free. Any such partition is a stack, and `N = |T₁| + |T₀|`. (This is the "sunflower" remark of
`../upper/README.md`, stated as an equivalence.)

**(b) Cover by six C4-free graphs.** `N₃(20)` is the maximum of `|(G₁∩G₂∩G₃) ∪ (G₄∩G₅∩G₆)|` over six C4-free
graphs that together cover the grid. (Given a cover, give a cell type 111 if it lies in `G₁,G₂,G₃`, else 000 if it
lies in `G₄,G₅,G₆`, else a non-constant type of some `G_i` containing it; the slots are subsets of the `G_i`.) So
the `G_i` may be taken maximal, for example whole `PG(2,4)` pieces, and overlaps between the two colours are only
waste. This is what makes a "move whole pieces" search possible (section 3).

**(c) Correlations.** For a row `x`, with `u⁰,u¹,u²` its three ±1 slice rows, the number of constant cells is
`N_x = 5 + (⟨u⁰,u¹⟩ + ⟨u⁰,u²⟩ + ⟨u¹,u²⟩)/4`. Hence `N = 100 + (⟨S₀,S₁⟩ + ⟨S₀,S₂⟩ + ⟨S₁,S₂⟩)/4`, and the target
`N ≤ 84` reads `Σ⟨S_z,S_z'⟩ ≤ −64` (the trivial bound is `−48`; the N = 80 stack has `−80`).
If every slot has at most 5 ones in row `x`, then `N_x ≤ 5`, with equality exactly when all six slots have 5 ones
there; then the row has type counts `(a; 5−a, 5−a, 5−a; 5−a; a, a, a)` for some `a`, so `u⁰,u¹,u²` are balanced
and mutually orthogonal. Call such a row (or column) **full**.

**Consequence (pigeonhole).** If no slot has a line with more than 5 ones (true whenever all slots have ≥ 94
ones, by BF-11), then `N ≤ 80 + f` and `N ≤ 80 + f′`, where `f, f′` count the full rows and full columns. The
N = 80 stack has `f = 16, f′ = 0`. So **any stack with N ≥ 81 has a full row and a full column at once, and
N ≥ 85 needs at least 5 of each.** The cap-19 proof seat reached the row half of this independently. The point
added here is the row-against-column tension: the known construction is as row-full as possible and has no full
column.

## 2. Ideas that died (do not re-propose)

| idea | cheapest test | outcome |
| --- | --- | --- |
| **One colour at a time.** Bound the common kernel `t` of three C4-free graphs that pairwise meet exactly in it, in terms of their total deficit below 3·96; a strong enough trade-off would give `N ≤ 84` without looking at the other colour. | `sun.c`: anneal three relabelled copies of the 96-piece. | **Dead.** Three 96-pieces with 47 common cells and only 3 cells in exactly two of them (`witness/sunflower_k47_d3.txt`), and 44 common with 2 (`witness/sunflower_k44_d2.txt`), both checked by `chksun.py`. Deleting the doubly covered cells gives kernel 47 at deficit 3 and kernel 44 at deficit 2. Sides like these (for example kernel 44 at deficit 2 with kernel 41 at deficit 4) would add up to N = 85 if they could be made complementary, so the obstruction, if there is one, is in how the two colours fit together, not in either colour alone. |
| **Cyclic family.** All six slots of the form `[a·j − b·i ∈ D + s]` on `Z₂₁` (D a planar difference set, a, b units), with one row and one column deleted. | by hand | **Dead for N = 88.** For pieces `(a,b)` and `(a′,b′)` put `Δ = a′b − ab′`. If Δ is a unit mod 21 the two pieces meet in 25 cells of which at most 10 are deleted; if Δ is a non-zero multiple of 7 (of 3), disjointness needs their sets to avoid each other mod 7 (mod 3), but a planar difference set occupies 4 of the 7 classes mod 7 and all 3 classes mod 3 (the common cells then come in fibres of 7 (of 3) cells with distinct rows and columns, so the deleted row and column remove at most 2 cells of a fibre). So Δ = 0 for every pair of opposite colours, all six pieces have the same ratio `a/b`, the type of a cell would depend only on `a·j − b·i`, and `Z₂₁` would be split into the eight parts with `30 − 2N′ = 21`, which is odd. |
| **Blind search over whole pieces.** Formulation (b) with six relabelled 96-pieces, annealing on row/column swaps (`psa.c`), also with a colour-swap symmetry built in (`sym.c`). | 4 + 4 runs of 3·10⁸ moves | **Uninformative.** Best valid N in the low 40s (56 with 8 cells left uncovered). Worse than cell-level search near the known stack. |
| **"Which line is this row" SAT encoding.** Every slot of a perfect triple (N = 88) is `PG(2,q)` minus a flag, so encode each slot by two bijections instead of by cells (`perm.py`). | q = 2: UNSAT in 0.2 s (agrees with `trilex.py`). q = 3: four variants (with deficiency-parity and explicit C4 clauses, CaDiCaL and Glucose). | **No gain.** No answer at q = 3 in 13 to 15 minutes each, the same wall the cell encoding hit. The relabelling symmetry of each slot (the flag stabiliser) is not broken; that would be the next thing to add, not tried. |
| **Full rows against full columns by plain SAT.** `qff.py f f′`: is there a stack with `f` full rows and `f′` full columns (all line degrees ≤ 5)? | see below | **Local tension is absent; beyond that the test is uninformative.** (5,5) SAT in 5 s, (6,6) in 16 s (`witness/full6x6.txt`, N = 50), (8,4) in 105 s. (7,7), (8,8), (8,6) gave no answer in 2.5 to 20 minutes, but neither did (12,0) and (16,0), which are known to exist (the N = 80 stack). So the solver stalling says nothing. |
| **Two-stage.** Fix a strong colour-1 side (kernel 47), solve the colour-0 side by SAT (`stage2.py`). | kernel 10: SAT at once; kernel 20: no answer in 2 min | **Uninformative**, same wall as `../upper/sunflower.py`. |

## 3. A small positive check: the N = 80 stack against block re-solves

`lns.py T rows cols` keeps the N = 80 stack (`../tournament/seat-scripts/a/stack80.txt`) outside the listed rows
and columns, lets every cell in them take any type, and asks for `N ≥ T`. UNSAT is a proof that no better stack
agrees with it outside those lines. No assumption on planes or degrees.

| freed | T = 81 |
| --- | --- |
| rows 16–19 (the four extra rows) | UNSAT, 0.1 s (T = 80 is SAT, as it must be) |
| rows 16–19 and rows 0, 1 | **UNSAT, 3 s** |
| rows 16–19 and rows 0–3 | no answer in 10 min |
| rows 16–19 and rows 0–5 | no answer in 15 min |
| rows 16–19 and columns 0–3 | no answer in 10 min |
| rows 0–3 and columns 0–3 | no answer in 10 min |

So the stack cannot be improved by rewriting its four extra rows together with rows 0 and 1 (only that pair of full rows was run). The
larger blocks are open and were stopped, not exhausted.

## 4. What is left standing

1. **First rung: N ≤ 87 ("no perfect triple").** Still open, and it is the cleanest sub-target: all six slots are
   then the unique 96-piece, every row and column is deficient in an even number of slots, at least 8 rows and 8
   columns are full, and every full line has the exact type profile of section 1(c). Section 2 shows that neither
   one-colour arguments nor an off-the-shelf solver settle it, at q = 4 or even at q = 3. A custom search has to
   use the 1152-element flag stabiliser; nothing here suggests it is cheap.
2. **Rows against columns.** By section 1, a proof of `N ≤ 84` (in the regime where all slots are plane pieces) is
   the statement "no stack has 5 full rows and 5 full columns with total row deficiency ≤ 30". Local versions
   (5 + 5, 6 + 6, 8 + 4 with nothing else required) are satisfiable, so the proof must use the global deficiency
   budget, not just the existence of a few full lines.
3. **No evidence either way on the truth of N₃(20) ≤ 84.** Every search here that starts from scratch stalls far
   below 80, including ones that start from perfect pieces, and every solver question large enough to matter
   times out. The only stack known above 60 is still the algebraic one.

## 5. Four slices (added later on 2026-12-04; unaudited)

Suggested by an external AI review (Gemini) passed on by Kyle, and checked by the cap-19 proof seat: a box-free
20-cube needs some four slices whose 12 slots total `S₄ ≥ 1137` (the trivial bound is `12·96 = 1152`), so
"every `S₄ ≤ 1136`" also gives cap 19.

How this relates to N₃. Every slot of a 4-stack lies in exactly two of its four triples, so
`S₄ = (sum of the four S₃)/2 = 800 + N_a + N_b + N_c + N_d`, the `N`'s being the constant-cell counts of the four
triples. Hence **`S₄ ≥ 1137` is the same as `N_a + N_b + N_c + N_d ≥ 337`**, which forces at least one triple with
`N ≥ 85`. So:

- `N₃(20) ≤ 84` implies the 4-slice statement; the 4-slice statement is weaker, and can be true even if
  `N₃(20) ≥ 85`. It asks only that four triples sharing slices cannot average above 84.
- It cannot be tested from the known stack: any 4-stack containing a triple with `N = 80` has
  `S₄ ≤ 560 + 6·96 = 1136` automatically. A 4-stack that matters must have all four triples at 81 or more, and no
  triple above 80 is known.
- What the known stack does show is that it extends badly. `s4.c` anneals a fourth slice on top of it (the six new
  slots C4-free, maximising their total): best 439 of 576 in four runs of 3·10⁸ moves, i.e. `S₄ ≈ 999`. This is a
  weak search and only a lower bound for that extension. The proof seat's hand count gives `S₄ ≤ 992` inside the
  translation-invariant family.

So the 4-slice target is a legitimate, weaker goal, but it does not make the search side easier: the same wall
(no structured example near the threshold, solvers stalling) applies, on a larger object.

## Files

`psa.c`, `sym.c`, `sun.c`, `s4.c` (annealers; `gcc -O2 x.c -lm`), `perm.py`, `qff.py`, `lns.py`, `stage2.py` (need
`pip install python-sat`), `chk.py` (independent box / slot / N checker for a stack file), `chksun.py` (checker for
the three-piece witnesses), `witness/`.
