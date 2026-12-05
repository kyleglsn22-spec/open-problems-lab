# Proposals for "no box-free 20-cube" (seat c, no assigned lens)

Notation as in `upper/README.md`: three slices A₁, A₂, A₃; colour-1 slots E_ij = A_i∘A_j, colour-0 slots F_ij;
T = cells 111, T' = cells 000, N₁ = |T|, N₀ = |T'|, N = N₁ + N₀. "Deficit" of a slot = 96 − |slot|.
"Embeds" = is contained, after permuting rows and columns, in PG(2,4) minus one point and one line.
Everything below is unaudited; scripts are in this folder (`c/`).

---

## Proposal 1

**Title.** BF-9 goes one step further: every C4-free 20 × 20 matrix with ≥ 94 ones embeds in PG(2,4); and 94 is
sharp (a 93-one piece that does not embed is written down).

**Wall.** 2 (and it enlarges what Wall 1's finite problem covers).

**Statement.** (a) Every C4-free 20 × 20 0/1 matrix with at least 94 ones embeds in PG(2,4). The 94-one pieces are
exactly: plane minus a flag minus two incidences, or plane minus an anti-flag minus one incidence.
(b) This fails at 93: PG(2,4) minus a line ℓ and two points a, b ∈ ℓ (20 rows = lines, 19 columns = points, 92 ones)
plus one new column with a single one placed on a row of degree 5 is C4-free with 93 ones and a row of degree 6.

Proof sketch of (a), following BF-9's lemmas with 95 → 94:
1. *Max degree 5.* A row of degree d ≥ 6 forces at most 93, 90, 87, … ones (d = 6, 7, 8, …; same count as BF-9
   Lemma 2: the other 14 columns hold ≤ 68 ones in 19 rows because Σ C(r,2) ≤ 91). So with ≥ 94 ones all degrees ≤ 5.
2. Let a = number of columns of degree 5; 94 ≤ 80 + a gives a ≥ 14.
3. *a ≥ 16*: BF-9 Lemma 3 verbatim (16 full columns form the dual affine plane; the other four columns carry ≥ 14
   ones, two in one parallel class carry ≤ 5, so 13 < 14 if two share a class; hence four distinct ideal points).
4. *a = 15*: the first paragraph of BF-9 Lemma 5 does not use the deficient columns, so the 15 full columns again give
   AG(2,4) with the extra point ∞. The five other columns have degrees (4,4,4,4,3); each is a set of pairwise
   "parallel or meeting only at ∞" lines, so it is (a subset of) a parallel class or of the pencil at ∞; two columns
   in the same class or both in the pencil would share ≥ 2 rows. So they are five of the six points
   {5 ideal points, ∞}, minus one incidence. Embeds.
5. *a = 14* (six columns of degree exactly 4). Let k_r = ones of row r inside the 14 full columns F. Σ k_r = 70 and
   Σ C(k_r,2) ≤ C(14,2) = 91, while the convex minimum is 90. Only three row patterns are possible:
   (i) ten 4s + ten 3s (one pair of full columns shares no row); (ii) eleven 4s, eight 3s, one 2; (iii) one 5,
   eight 4s, eleven 3s.
   - (iii) is impossible by hand: the degree-5 row lies in five full columns, which contain 5·4 = 20 further distinct
     rows, but only 19 exist.
   - (i) is impossible by computer: it is a linear space on 14 points with lines 4¹⁰3¹⁰ plus one uncovered pair;
     exhaustive exact-cover search finds none (`p94r.c`: 0 structures, 2.7 s; independent re-implementation
     `p94v.c 0`/`p94w.c 0`: 0 solutions in 3·10⁷ nodes).
   - (ii) is a linear space 4¹¹3⁸2¹ on 14 points. All 1296 labelled solutions (five lines through one point fixed)
     have a bipartite intersection graph on the eight 3-lines (`p94w.c 1`), i.e. they are AG(2,4) minus two points
     a, b. In that space four pairwise disjoint lines are a parallel class, or four of the five lines through a, or
     four of the five through b (short hand check, mixed sets fail). The six degree-4 columns pairwise share ≤ 1
     row, so they are six of the seven points {5 ideal, a, b}. Embeds (flag minus 2 if the missing one is ideal,
     anti-flag minus 1 if it is a or b).

**What it would close.** Not a case by itself. It makes every triple whose six slots all have ≥ 94 ones a finite
question about six explicit plane pieces. Concretely, "S₃ ≥ 570" (six deficits ≥ 0, even sum ≤ 6) splits into:
- *all deficits ≤ 2*: every slot is a known plane piece (this contains Case II and most of Case I);
- *some deficit ≥ 3*: only the profiles {3,1,0,0,0,0}, {3,3,0,0,0,0}, {3,2,1,0,0,0}, {3,1,1,1,0,0}, {4,0⁵},
  {4,2,0⁴}, {4,1,1,0³}, {5,1,0⁴}, {6,0⁵}. Each has at most two unclassified slots and at least two perfect ones
  (at least three perfect ones except {3,1,1,1,0,0}); three perfect slots always include two of the same colour.
Remaining after this: the finite problem itself (Proposal 2), and the nine profiles above (Proposals 4, 5).

**Why it might be true / work.** It is the same convexity-at-equality mechanism as BF-9; at 94 there is exactly one
unit of slack, which produces three patterns instead of one, and two of them die.

**Cheapest test.** Audit steps 3–5 line by line (an hour by hand); independently enumerate case a = 14 with a
different tool (e.g. a SAT run "94 ones, max degree 5, two disjoint degree-5 columns": must be UNSAT). Calibration
at q = 3 is *not* a fair test here: at q = 3 the degree bound already fails at Z − 2 (a 12 × 12 row of degree 5 is
allowed by the count at 43 ones), so the q = 3 analogue of (a) may be false while q = 4 holds.

**Prior-art check.** Direct extension of `stability/README.md` (BF-9), whose "What it gives" section says Case I is
open because 90–94 are unclassified. This classifies 94 and shows 93 cannot be handled by the same statement.
Honest label: a variant of BF-9, one notch down, plus the sharpness example. I did not search the literature.

**Evidence gathered.** Steps 1–4 and the two hand arguments in step 5 checked by hand now; the two enumerations
ran to completion (`p94r.c`, `p94v.c`, `p94w.c`, a few seconds each; the sanity mode finds the 1296 expected
solutions, so the code is able to find structures). `checks.py` reproduces the degree bound (93 at d = 6).
`w93.py` builds the 93-one example and verifies: 93 ones, C4-free, max row degree 6.

**Risk.** 80 % that (a) survives an audit (most likely failure: a slip in my "four pairwise disjoint lines" case
analysis in (ii), or a missed pattern at a = 14). (b) is verified. The reduction of profiles is plain arithmetic.

---

## Proposal 2

**Title.** Solve the "six plane pieces" problem by a row-type search, not by cell-level SAT.

**Wall.** 1 (Case II) and the all-deficits-≤-2 part of Case I.

**Statement.** Assume all six slots have ≥ 94 ones (so all slot row and column degrees are ≤ 5, Proposal 1).
For a row r let t, t' be its numbers of 111 and 000 cells and e_ij, f_ij ≥ 0 its deficiencies (5 − degree) in E_ij,
F_ij. Then:
- (R1) the numbers of 110, 101, 011 cells are 5 − t − e₁₂, 5 − t − e₁₃, 5 − t − e₂₃, and of 001, 010, 100 are
  5 − t' − f₁₂, 5 − t' − f₁₃, 5 − t' − f₂₃; hence t + t' = 5 − (Σe + Σf)/2. A row with no deficiency ("full row")
  is determined up to arranging symbols by one number t ∈ {0..5}: t cells each of 111, 001, 010, 100 and 5 − t
  cells each of 000, 110, 101, 011, and it has exactly 10 ones in every slice.
- (R2) f_ij − e_ij = b_i + b_j where b_i = (ones of row r in slice i) − 10; so (e, f) is determined by three
  integers and three non-negative "slack" numbers.
- (R3) in Case II the total row deficiency is 30, every row's is even, so at least 5 rows are full; any two rows
  that are both non-deficient in a slot share exactly one column of that slot, so two full rows have exactly six
  "hits", and on the colour-1 side these are either one column 111/111 or three different columns (same for 0).
- (R4) the three colour-1 pieces form a 3-way trade: E_ij = T ⊔ C_ij with the C_ij pairwise disjoint,
  |C_ij| = 95 − N₁ = 10 + N₀, and likewise |C'_ij| = 10 + N₁. So the two trades have volumes summing to 105 and one
  of them has volume ≤ 52.
The proposal: pin E₁₂ to one of the four BF-9 pieces (rows = points, columns = lines), and search **row by row over
row types** (R1–R2) with the pairwise rule (R3) as the compatibility test, full rows first, using the pinned
piece's stabiliser (anti-flag piece: order 48 at q = 3, 360 at q = 4) to fix the first full row. With E₁₂ pinned a full row
of type t has only C(5,t)·15!/((5−t)!³ t!³) completions at q = 4 and, at q = 3, about 3·10⁴ in total.

**What it would close.** If the search is exhaustive and empty at q = 4 for the four pinned types: Case II. The
same engine with the 94-pieces of Proposal 1 covers every Case I triple with all deficits ≤ 2. Remaining: the nine
profiles with a slot ≤ 93.

**Why it might be true / work.** The cell-level SAT encodings carry three 400-input "exactly 95" counters and learn
nothing about planes. Here the counters disappear (degrees are built into the row types), the C4 clauses of the
pinned slot disappear, and each row variable has ~10⁴–10⁷ values with a very selective pairwise test (six
popcounts, each must be ≤ 1 and mostly = 1). That is the shape of problem where row-wise backtracking with
forward checking finishes and CDCL does not.

**Cheapest test.** q = 2 must reproduce the known answers (all-15 is SAT; N = 29 UNSAT). Then the q = 3 analogue
(12 × 12, six slots at 44; there full rows have t + t' = 6 with t ∈ {2,3,4}; note at q = 3 the deficiency total
is 24 over 12 rows so there may be *no* full row, which makes q = 3 harder than q = 4 in this respect, not easier).
A first one-hour run: at q = 3, type-0 pin, count how many ordered pairs/triples of compatible rows exist per row
pair; if the triple count per fixed pair is already ≥ 10⁶, the plan is dead.

**Prior-art check.** Closest: `case2.py` (one slot pinned, plain SAT, no answer at q = 3) and the README's wish for
"a custom search built on PG(2,4)". Different in that the search variables are whole rows with the exact symbol
counts forced by (R1)–(R2), and that the trade identity (R4) lets one choose the colour whose trade is small. The
"sunflower" remark in the 2026-12-02 probe is (R4) without the volume count.

**Evidence gathered.** (R1)–(R4) derived by hand now (R1–R2 are bookkeeping; R3 uses that non-joined pairs of a
BF-9 piece always involve a deficient row). No search was run.

**Risk.** 35 % that the q = 3 calibration finishes within a CPU-day; what kills it is the number of deficient-row
candidates (rows with deficiency 2 or 4 have many more completions) and the leftover row/column symmetry. A
finished q = 3 answer of "SAT" would also be a result: it would say the triple route is probably false at q = 4.

---

## Proposal 3

**Title.** Couple the three axes: slot row-deficiency in one direction pays for line imbalance in another.

**Wall.** 3.

**Statement.** For a 2-colouring of [20]³ let ρ_xy = (ones on the z-line through (x,y)) − 10, b_i(x) = (ones on the
y-line {x} × [20] × {i}) − 10, I_z = Σ ρ², I_y = Σ b², D_z = Σ over the 380 z-slots of (96 − |slot|).
- (A) *Budget.* In a box-free 20-cube, D_z + I_z = 480 exactly, in each direction (the README count with the
  excess (r − 10)² of each line kept: Σ|slots| = 36000 + I_z = 36480 − D_z).
- (B) *Row identity.* For fixed x, with ε_ij(x) = 10 − (row-x degree in E_ij) − (row-x degree in F_ij):
  Σ_{i<j} ε_ij(x) = 100 − Σ_y ρ_xy². (In ±1 form: the 20 columns of the x-slice have pairwise inner products −2ε.)
- (C) *Coupling.* (row-x degree in E_ij) − (row-x degree in F_ij) = b_i(x) + b_j(x). Hence if both slots have
  ≥ 94 ones (degrees ≤ 5), ε_ij(x) ≥ |b_i(x) + b_j(x)|.
- (D) For 20 integers, Σ_{i<j}|b_i + b_j| ≥ 9 Σ|b_i|.
Consequences (when all z-slots have ≥ 94 ones; otherwise with a correction for degree-6 rows):
9 Σ_{x,i}|b_i(x)| ≤ 2000 − I_z, so at most 222 of the 400 y-lines in each z-slice family are unbalanced; if all
z-slots are perfect then every x has at most one b = +1 and one b = −1, so I_x, I_y ≤ 40 and D_x, D_y ≥ 440; and in
a cube with all lines balanced in all three directions every pair has |E_ij| = |F_ij|, every row has equal degree
in E_ij and F_ij, and for every slice i and row x the E-deficiencies e_ij(x) over the 19 partners j sum to exactly 5
(so Σ_j deficit(E_ij) = 24 for every i).
The conjecture to attack: **(C)+(D) applied in all six (direction, row-axis) choices, together with the
classification of slots ≥ 94, force I_x = I_y = I_z = 0**, i.e. a box-free 20-cube is fully balanced. Then every
good triple is "colour-symmetric" (deficit profile (d,d,d',d',d'',d'') with d + d' + d'' ≤ 3).

**What it would close.** Not cap 19. It would cut the triple cases to the symmetric profiles (0,0,0), (1,0,0),
(1,1,0), (1,1,1) = Case II, (2,0,0), (2,1,0), (3,0,0) per colour, with every row having equal E- and F-degree in
every pair (a strong extra constraint for Proposal 2's search: b_i = 0, so e_ij = f_ij in every row), and it
removes all odd-deficit and all "one 90-slot" profiles except (3,0,0).

**Why it might be true / work.** At k = 21 statement (C) with all ε = 0 is exactly Alm–Miller's parity step, done
row by row (a_i + a_j = 21 for three slices is impossible). At 20 the same mechanism is quantitative: imbalance in
y-lines is paid for at rate 9 in z-slot row deficiency, and the budget is only 480 + 1520.

**Cheapest test.** Try to break the conjecture on paper: the numerical system "I_d ≤ (2000 − I_d')/9" alone is
satisfiable with I ≈ 200 in every direction, so the extra input must come from which x-slices can be unbalanced
(equality in (D) needs ten b = +1 and ten b = −1 in the same x, which forces ε = 2 on 90 pairs for that x). A
1-hour test: enumerate the per-x profiles (multiset of b's, Σρ²) compatible with (B)–(D) and ε ≤ 2 on ≥ 94-slots,
and see whether any unbalanced profile fits the global budget in both the row and the column version.

**Prior-art check.** The README has the pair count and the triple count; the stability note has the parity fact
"each row's total slot deficiency is even". (B) and (C) are the per-row refinement of those and I did not find them
stated; the cross-direction use (y-lines controlled by z-slots) is not in the notes. The brief lists "3-slice
counting alone" as dead: this is not a new count for 18 or 17, it is a structural reduction at 20 only.

**Evidence gathered.** (A)–(C) derived by hand; (B) checked on `cube16.txt` (k = 16 form of the identity holds for
all x); (D) checked exhaustively for all 20-tuples with entries in [−3, 3] (minimum ratio exactly 9, at ten +1 and
ten −1) in `checks.py`. The conjecture itself is untested.

**Risk.** Lemmas: 90 % correct. Conjecture "fully balanced": 30 %; it dies if a profile with a few lines at
ρ = ±1 per x-slice turns out to be free (my count says one unbalanced line costs about 19 units of row deficiency
per unit of I, which the budget can afford for up to ~25 lines).

---

## Proposal 4

**Title.** Classify the 93-pieces (and hope: 90–93) as "plane piece on a 20 × 19 or 19 × 20 board plus pendant
ones".

**Wall.** 2.

**Statement.** Conjecture: a C4-free 20 × 20 matrix with 93 ones either embeds in PG(2,4), or has a row or column
of degree 6 and is then the Proposal 1(b) example up to the choice of the pendant one: a 92-one matrix on 20 × 19
that is PG(2,4) minus a line and two of its points (or the transpose), plus one column (row) of degree 1.
Supporting lemma (equality case of the degree count): if a 93-piece has a row x of degree 6, then every other row
meets exactly one of x's six columns, and the remaining 19 × 14 block has 68 ones with row pattern 4¹¹3⁸, 4¹²3⁶2¹
or 5¹4⁹3⁹ and at most one pair of its columns sharing no row.

**What it would close.** With Proposal 1: the profiles {3,1,0⁴}, {3,3,0⁴}, {3,2,1,0³}, {3,1,1,1,0,0} become
explicit. A pendant column (degree 1) in a slot is very restrictive in a triple (that column has 19 cells that are
"not colour-γ in both slices"), so these profiles should die by a short argument. Still open after it: slots with
90–92 ones ({4,…}, {5,1}, {6}).

**Why it might be true / work.** At 93 the degree-6 case is an exact equality case, and equality cases of these
convexity counts have been rigid every time so far (BF-9 Lemma 5; Proposal 1 step 5). The degree-≤-5 case at 93 is
"a = 13, 14, 15, …" with slack 2 and is a larger but same-style enumeration.

**Cheapest test.** Reuse `p94v.c`: enumerate linear-space-like systems on 14 points with 19 lines of the three
patterns above that split into ≤ 6 classes of pairwise disjoint lines (minutes). Then the degree-≤-5 branch:
exact-cover enumeration for a = 13 (seven columns of degree 4; Σk = 65, slack 2 in Σ C(k,2) ≤ 78). A SAT search for
"93 ones, max degree 5, not containing…" is the adversarial version.

**Prior-art check.** Nothing in the notes on ≤ 94. Tan (arXiv 2203.02283) lists maximal matrices near z; whether
his lists reach 93 at 20 × 20 I did not check.

**Evidence gathered.** The example exists (`w93.py`). The supporting lemma is the equality case of the count in
`checks.py` (d = 6 gives exactly 93), derived by hand. No enumeration at 93 was run.

**Risk.** 40 % that the conjecture as stated is right (there may be further non-embedding families with all
degrees ≤ 5, e.g. pieces living in PG(2,4) minus two lines and one point with two pendant ones removed/added).
Even if it is wrong, the enumeration output is the list that Case I needs.

---

## Proposal 5

**Title.** Two perfect slots of the same colour cannot sit in a good triple.

**Wall.** 2.

**Statement.** Conjecture: if E₁₂ and E₁₃ both have 96 ones (two PG(2,4)-minus-flag pieces meeting exactly in T),
then N ≤ 84. Equivalent reading via Proposal 2 (R4): a 2-way trade between two perfect pieces with kernel T forces
the third colour-1 slot E₂₃ ⊇ T and the three colour-0 slots to lose at least 8 in total.

**What it would close.** With Proposal 1, every profile containing a slot ≤ 93 except {3,1,1,1,0,0} has at least
three perfect slots, hence two of one colour; so this lemma removes eight of the nine leftover profiles without
any classification below 94, and also all all-≥-94 profiles with two perfect same-colour slots.

**Why it might be true / work.** In a perfect piece every row is joined to every other row except inside one
4-set, so two perfect pieces sharing T impose two full "planes" on slice 1's ones: row r has 10 − t_r ones forced
in slice 1 from the two pieces, leaving exactly t_r cells for pattern 100 when the row is balanced; the colour-0
slot F₂₃ then has only t_r + t'_r ≤ 5 cells per row with no freedom, and must itself be a ≥ 90 C4-free piece. The
lab's own sunflower construction (three perfect colour-1 slots) stalls at N = 51 of 63 at k = 12.

**Cheapest test.** q = 3 with two pinned perfect slots: enumerate pairs (G, G') of plane-minus-flag pieces on the
12 × 12 grid up to the stabiliser of G, restricted to |G ∩ G'| ≥ 22 (one colour has N_γ ≥ N/2), by row-wise
backtracking over the second labelling; for each, the rest of the stack has only the cells outside G ∪ G' free.
Adversarial: hill-climb on (σ, τ) for G' and complete by exhaustive search.

**Prior-art check.** `tri_pg.py` / `tri_pg_min.py` pin one perfect slot; `sunflower.py` uses three perfect
colour-1 slots as a construction, not as a case to refute. Pinning two is new here; the conjecture is a guess.

**Evidence gathered.** None beyond the row bookkeeping above. At q = 2 the statement is false (profile
(16,16,16,16,16,12) exists), but q = 2 is degenerate for all of BF-9.

**Risk.** 30 %. Killed by any q = 3 stack with two perfect same-colour slots and N ≥ 59.

---

## Killed during this pass

- "Some 94-piece has two full columns sharing no row" (would have been a non-embedding 94-piece): no such
  structure, `p94r.c` and `p94v.c 0` exhaust with 0 solutions.
- "Stability continues to 93 (every 93-piece embeds)": false, witness `w93.py` (93 ones, C4-free, row of degree 6).
- "All 380 slots of one direction can be perfect, by the per-row count alone": not refuted by (B)–(D) alone; it
  only forces I_x, I_y ≤ 40. (Recorded so nobody claims more from Proposal 3 than it gives.)
- "A spectral/Frobenius identity on the six slot matrices of a Case II triple gives a contradiction": the
  identities Σ slots = J + 2(T + T') and ⟨E_ij, E_il⟩ = N₁ reduce to the known count; no inequality comes out
  (hand computation, both sides agree to within the rank-one terms).
- "Two rows alone give a contradiction in Case II": the six-hit rule for a pair of rows uses at most 6 of 20
  columns and is always satisfiable; any hand proof needs ≥ 3 rows or the plane structure.

Time spent (your estimate, minutes): 170

Files read: tour2/BRIEF.md; explorer/box-free/README.md (first 80 lines); upper/README.md; stability/README.md;
stability/pg.py; stability/case2.py; /mnt/project-files/box-free/neighbour-scout-dec3.md; cube16.txt (as data).
