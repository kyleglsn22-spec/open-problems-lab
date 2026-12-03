# Anonymised proposal packet (cube, cap 19)

Thirteen proposals from three independent seats (scratch folders s1, s2, s3 under tour2/critic/). Order is shuffled. Cross-references inside a proposal to "Proposal N" mean that seat's own Nth proposal; the map is at the end.


## Y1 (seat s2, its Proposal 3)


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



## Y2 (seat s3, its Proposal 1)


**Title.** The affine-shift family: an explicit stack with `N = 80`, and the "common affine block" question it isolates

**Wall.** 3 (it tests whether the target `S₃(20) ≤ 568` of walls 1 and 2 is true at all), with a hand lemma that
removes one sub-case of walls 1 and 2.

**Statement.**
(a) *Construction (verified by brute force).* Rows = 16 affine points `(x, y)` of `AG(2,4)` plus 4 extra rows;
columns = the 20 affine lines, in 5 parallel classes of 4 (`(m, c)`: `y = mx + c`; and `x = c`). On affine rows put
`F(p, L) = y + mx + c` (resp. `x + c`) and `ε = ε(class of L)`, any choice of the 5 class bits. Equivalently, in
each class the three slices are the indicator functions of three 2-subsets of GF(4) forming a "star"
`{ab, ac, ad}` (ε = 1) or a "triangle" `{ab, ac, bc}` (ε = 0), applied to the label of the line of that class
through the point. On the 4 extra rows, every class of 4 columns gets one non-constant pattern, arranged so that no
pattern repeats in a row or in a class (a 4 × 5 partial Latin array on 6 symbols). Result: box-free, slot sizes
(92, 96, 92, 96, 92, 92), `S₃ = 560`, **`N = 80`**. All six slots contain the same `AG(2,4)` on the 16 affine rows,
with lines relabelled inside parallel classes.
(b) *Lemma (hand proof).* If 16 rows are full in all six slots and the six affine planes they form (BF-9 Lemma 1)
have the same parallel classes as partitions of the columns, then the other four rows contain no constant cell, so
`N ≤ 80`. Proof: an outside row lies, in each slot, inside one class (BF-9 Lemma 3), at most 4 cells. A cell `111`
at column `c₀` forces all three colour-1 slots into the class of `c₀`, so `u ≤ 4`; the other ≥ 16 cells are
majority-0 and must be covered by three colour-0 slots of degree ≤ 4: 16 > 12. Same for `000`.
(c) *Conjecture A.* The hypothesis on parallel classes can be dropped: if 16 rows are full in all six slots, then
`N ≤ 80`. Equivalently: six affine planes of order 4 on a common 16-point set, lines indexed by the same 20
columns, in double-sunflower position (three share exactly `T`, three share exactly `T'`, every flag of the
complete bipartite graph in exactly one petal or core), cannot leave room for a constant cell in a 17th row.
(d) *Question B (the real one).* Is `N ≥ 85` reachable from this family by breaking the common block (see cheapest
test)? Either answer is decisive for the triple route.

**What it would close.** (b) already closes the sub-case "one common affine block with common parallelism" of both
Case I and Case II. (c) would close every stack with 16 commonly full rows. What remains: stacks whose 30
(Case II) or 24..30 (Case I) units of row deficiency are spread so that no 16 rows are full everywhere. If (d)
comes out SAT, walls 1 and 2 are false as stated (`S₃(20) ≥ 570`), the triple route is dead, and effort should go
to "cannot extend to a cube" or to other routes.

**Why it might be true / work.** The count `t₁ + t₀ = 5 = q + 1` for a full row holds only at q = 4 (in general a
full row has `(q+1)(6−q)/2` constant cells), and the 2-subsets of GF(4) are exactly the cosets of its three
order-2 subgroups: that is why three slices fit perfectly on an affine row, class by class, at q = 4 and nowhere
else. The family is therefore the natural extremal candidate, and its only loss is on the four non-affine rows,
where the plane structure forces `c = 0`. Getting past 80 needs slots whose affine blocks or parallelisms differ,
which is a small, well-posed design question rather than a blind SAT instance.

**Cheapest test.** For (c)/(d), with a SAT solver (none on this machine): (i) pin the 16 affine rows of slot
`E_01` to `AG(2,4)`, require all six slots to be full on those 16 rows (degree-5 cardinalities), leave everything
else free, ask for one constant cell in rows 17–20: this is Conjecture A, about 1200 variables but with 16 rows
almost determined by the plane; (ii) impose invariance of each slice under a translation subgroup of order 4 or 2
(the construction is invariant under all 16 translations; orbits drop the instance to about 110–210 orbit
variables per slice) and ask `N ≥ 81`, then `N ≥ 85`. Each should take minutes if the structure is as rigid as it
looks. Calibration at q = 3 is **not** meaningful here (see Proposal 4).

**Prior-art check.** The notes record `N ≈ 48` (annealing) and 54 (annealing with one slot pinned) at k = 20, and
the "sunflower" construction `G, sG, s²G` at k = 12 (N = 51 of 63). The affine-shift family is different: all six
slots are simultaneous relabellings of one affine plane, and it reaches 80 of the trivial 88 with no search. The
(F, ε) normal form is not in the notes. The lemma is a direct corollary of BF-9 Lemmas 1 and 3.

**Evidence gathered.** `affine80.py` builds the stack for all 32 choices of class bits and brute-force checks it:
0 monochromatic boxes, slots (92, 96, 92, 96, 92, 92), N = 80 every time; one instance saved as `stack80.txt`
(three 20-line blocks). Simulated annealing started from `stack80.txt` (`sa.c`, 4 runs × 170 s, all cells free;
`sa2.c`, 4 runs × 100 s with only 5, 6 or 8 rows free, the rest pinned) never found a box-free state with
N ≥ 81. That is weak evidence for a local maximum only: annealing is known to be poor on this landscape.

**Risk.** (a), (b): done. Conjecture A: 60 % that it survives test (i); what kills it is a sunflower of affine
planes with different parallelisms (I showed such sunflowers exist for the colour-1 side alone, e.g. a 3-cycle on
three concurrent lines). Question B: I put about 35 % on "N ≥ 85 exists". The numerology (80 from pure algebra,
88 the ceiling, parity the only known obstruction at 21) makes existence a live possibility, which is exactly why
this test should come before more work on proving walls 1 and 2.

---



## Y3 (seat s1, its Proposal 2)


**Title.** BF-9 two below the maximum: C4-free 20 × 20 matrices with 94 ones, by the same convexity counts plus one tiny enumeration

**Wall.** 2 (and it is the input Proposal 1 needs to go beyond H95)

**Statement.** Conjecture: every C4-free 20 × 20 0/1 matrix with 94 ones embeds in PG(2,4) (plane minus a flag
minus two incidences, or minus an anti-flag minus one). Reduction already in hand: (i) Lemma 2 of BF-9 holds
verbatim at 94 (d = 6: 93 > 91; d = 7: 90 > 78; …), so all degrees ≤ 5; (ii) so ≥ 14 columns and ≥ 14 rows are
full; (iii) if ≥ 16 columns (or rows) are full, Lemma 3 embeds it (the four remaining lines carry ≥ 14 ones and two
in one parallel class carry ≤ 5 + 4 + 4 = 13); (iv) 15 full columns: the Lemma 5 count is again tight
(`Σk = 75`, `ΣC(k,2) = 105`), so the same argument embeds it; (v) open case: exactly 14 full columns and exactly
14 full rows, six columns and six rows of degree 4. There `Σk_r = 70`, `ΣC(k_r,2) ≤ 91`, and the only row
profiles are `4^10 3^10` (one pair of full columns shares no row), `4^11 3^8 2^1`, and `5^1 4^8 3^11` (both with
every pair sharing a row). This is a near-linear space on 14 points with 20 lines: a finite enumeration that
finishes in seconds.

**What it would close.** The sub-case of Case I in which no slot drops below 94 (deficit profiles using only
0, 1, 2), and it turns the slice LP of Proposal 1 into a statement about cubes with slots ≥ 94 (it would bound
the number of 94-slots and `E_b` from both sides). Still open after it: slots with 90–93 ones.

**Why it might be true / work.** Every count in BF-9 has slack ≤ 1 at 94 instead of 0, so the equality analysis
turns into "equality or one defect", which is still rigid.

**Cheapest test.** Enumerate case (v) directly (14 points, 20 lines, profiles above, then add the six short
columns); or run the lab's `z95.py`-style SAT query "94 ones, 14 full rows, 14 full columns, not a sub-plane".
Calibration warning: at q = 3 the analogue (43 ones) already loses Lemma 2 (`lemma2_ext.py`: fails at d = 5),
so q = 3 is NOT a faithful calibration for Z − 2; q = 5 keeps Lemma 2 down to Z − 3.

**Prior-art check.** Direct variant of BF-9 (same lemmas, one step lower). The notes say 90–94 is unclassified
and suggest a Tan-style classification; they do not record that Lemma 2 survives at 94 and dies at 93.

**Evidence gathered.** `lemma2_ext.py` (table for q = 3, 4, 5, deficits 1..6): at q = 4 "all degrees ≤ 5" is
forced for 95 and 94, and fails at 93 (d = 6: 90 ≤ 91). Cases (iii), (iv) and the profiles in (v) were checked
by hand; case (v) itself was not enumerated.

**Risk.** 60% that every 94-piece embeds. Killer: a sporadic non-embeddable matrix in case (v). At 93 I
expect non-embeddable pieces (a degree-6 row is no longer excluded), so this route stops at 94.

---



## Y4 (seat s2, its Proposal 5)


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



## Y5 (seat s2, its Proposal 1)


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



## Y6 (seat s1, its Proposal 3)


**Title.** Non-collinearity is the same relation seen from two axes: a clique condition tying missing lines to missing points

**Wall.** 3 (exact cross-axis coupling for any search; also a source of divisibility conditions)

**Statement.** For x-values `x ≠ x'`, z-values `i ≠ j` and colour `γ`: rows `x, x'` of the z-slot `(i,j,γ)` share
a column iff columns `i, j` of the x-slot `(x,x',γ)` share a row (both say: some `y` has the four cells
`(x|x', y, i|j)` of colour `γ`). When both slots are BF-9 pieces of flag or anti-flag type, the pairs that do
NOT share are exactly the pairs inside the deficient set (`R^z_{ijγ}` = the 4 or 5 deficient rows = points of the
removed line; `C^x_{xx'γ}` = the 4 or 5 deficient columns = lines through the removed point). Hence

  `{x,x'} ⊆ R^z_{ijγ}  ⇔  {i,j} ⊆ C^x_{xx'γ}`,

so for every pair `x, x'` the graph `{ij : R^z_{ijγ} ⊇ {x,x'}}` on the z-values is a single clique of size 4 or 5
(with a star attached for flag-minus-incidence pieces), and symmetrically. The same holds for the other two
pairs of axes. Counting consequence for fixed `(x, γ)`:
`Σ_{x'} C(|C^x_{xx'γ}|, 2) = Σ_{ij : x ∈ R^z_{ijγ}} (|R^z_{ijγ}| − 1)`.

**What it would close.** Nothing alone. It converts "which lines/points are missing" into a design problem on
small sets, and adds implied constraints that link the three slot families. Example of bite: for no `(x, γ)` can
all the slots involved be anti-flags (the identity would read `190 = 4·|H|`).

**Why it might be true / work.** The first sentence is a tautology; the clique form is BF-9. Together with
(I2) of Proposal 1 (deficient sets of the two colours of a pair differ exactly on unbalanced lines) it describes
the "skeleton" of a hypothetical cube completely in terms of 4- and 5-subsets.

**Cheapest test.** Take the family `{R, C}` of a translation-type pair (see Killed, twin pairs) and check that
a consistent skeleton exists for one pair of axes; if no skeleton exists even for H94-type data, that is a kill.

**Prior-art check.** Not in the notes (they work inside one slot family). Structural in flavour; I list it
because it came out of the double count of monochromatic rectangles
(`Σ_slots Σ_cols C(deg,2)` counted from two axes).

**Evidence gathered.** Hand-checked on the four 95-types and the 96-type which pairs are non-collinear.
No computation.

**Risk.** The statement is safe (95%); the chance that it leads to a contradiction by itself is low (15%).

---



## Y7 (seat s3, its Proposal 2)


**Title.** Case II under an order-5 symmetry is exactly "six anti-flag pieces": a small decisive existence scan

**Wall.** 1

**Statement.** Let `g` be a permutation of the grid acting on rows and on columns as four 5-cycles each, and
suppose each slice is `g`-invariant. Then (hand facts): (i) every slot size and `N` are multiples of 5, so within
`S₃ ≥ 570` the only possibility is `N = 85` with all six slots equal to 95, i.e. exactly Case II; (ii) each slot is
then a 95-piece with an automorphism of order 5, and a collineation of order 5 of `PG(2,4)` fixes exactly one
point and one line, not incident, so all six slots are anti-flag pieces whose missing point and line are the
fixed ones; rows and columns split as 15 + 5 for every slot in the same way. (iii) Under the full Singer group
`Z_15` of the anti-flag stabiliser no such stack exists (killed by hand, see below). Proposed claim to decide:
**no `Z_5`-invariant Case II stack exists.** The instance has 80 cell orbits per slice (240 variables).

**What it would close.** If UNSAT: Case II stacks have no order-5 symmetry; a negative result on the most natural
symmetric sub-family, and a tested encoding (the (F, ε) form plus the row facts) to reuse for the asymmetric case.
If SAT: Case II exists, wall 1 changes from "show no stack" to "show it does not extend", and the witness shows
how six plane pieces actually sit together. Remaining either way: asymmetric Case II.

**Why it might be true / work.** Plain SAT failed because nothing in the instance tells the solver that slots are
planes. Here the symmetry forces the piece type (anti-flag), the common 15 + 5 split and the block structure
(15 × 15 block: orbits of size 5 under `Z_5`, circulant under `Z_15`), and cuts the variables by 5. The `Z_15`
case dies to a one-line parity count, which suggests the `Z_5` case is small enough to finish and is not
trivially dead (the parity count does not apply: 15-orbits split into three 5-orbits).

**Cheapest test.** `case2.py`-style encoding with slice variables indexed by `g`-orbits, all six slots = 95,
row/column degrees ≤ 5, each slice row sum 10 on rows that are full; `g` = an order-5 element of the anti-flag
stabiliser from `pg.py` (any semiregular `g` of this cycle type is conjugate to it inside the grid's row/column
symmetric groups, so one `g` suffices). Minutes on one core, I expect. No q = 3 calibration (not faithful).

**Prior-art check.** `case2.py` pins one slot and uses no symmetry; `gsat.py`/`ansatz.py` use symmetry for
constructing cubes, not for the triple problem. This is a variant in method (symmetric SAT), new in the hand
reductions (i)–(iii).

**Evidence gathered.** Hand only: (i), (ii) as stated. (iii): under `Z_15` a slot is given by a difference set
`D ⊂ Z_15` in the 15 × 15 block and one residue mod 5 in each of the three other blocks; 95 ones and degrees ≤ 5
force `(|D|, e, f, g) = (4, 1, 1, 1)` in every slot; then the 15 × 15 blocks `S_i ⊂ Z_15` of the slices satisfy
`|S_i ∩ S_j| = 4` and `|S̄_i ∩ S̄_j| = 4`, so `|S_i| + |S_j| = 15` for all three pairs: sum 22.5. Not run: the
`Z_5` instance (no SAT solver here).

**Risk.** As a test it cannot fail to be informative. Chance the `Z_5` instance is UNSAT: 75 %. Chance it finishes
in an hour: 70 %.

---



## Y8 (seat s2, its Proposal 4)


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



## Y9 (seat s1, its Proposal 1)


**Title.** Slice Gram identities across axes, and a certificate that no box-free 20-cube has all slots ≥ 95

**Wall.** 3 (other route; cube level, all three axes at once)

**Statement.**
Fix an x-slice `M` (20 × 20, rows `y`, columns `z`). For columns `i<j` and colour `γ` let
`e_γ(i,j) = 5 − #{y : M[y][i] = M[y][j] = γ}`; this is `e` of row `x` in the z-slot `(i,j,γ)`. Let
`ρ_i` = (column sum) − 10, `ρ'_y` = (row sum) − 10, `s = Σρ_i²`, `s' = Σρ'_y²`, `δ = Σρ_i`. Define the same
quantities `e'` for row pairs (these are `e` of row `x` in the y-slots). Then, for **every** 0/1 matrix:

- (I1) `Σ_{i<j} (e_1 + e_0) = 100 − s'`  (and `Σ_{y<y'} (e'_1 + e'_0) = 100 − s`);
- (I2) `e_1(i,j) − e_0(i,j) = −(ρ_i + ρ_j)`, hence `Σ_{i<j} (e_1 − e_0)² = 18 s + δ²`;
- (I3) `Σ_{i<j} (e_1 + e_0)² = Σ_{y<y'} (e'_1 + e'_0)²` (both are `(tr (MᵀM)² − 8000)/8` for the ±1 version);
- (I4, from I1–I3) `s' − s = (X_rows-side − X_cols-side)/8`, where `X` sums `e(e−1)` over the pairs of that side.

Summed over the 20 slices, (I2) is a cross-axis law: `18·E_y + Σ_x δ_x² = Σ_{z-pairs} Σ_x (e_1 − e_0)²`,
i.e. the imbalance of the lines in direction y is paid for by the row-degree mismatch between the two colour
slots of every pair of z-slices.

**Claim T95 (derived here, machine-checked bookkeeping, NOT audited).** There is no box-free 20-cube
satisfying H95. Sketch:
1. Under H95, `e ∈ {0,1,2}`, so `|ρ_i + ρ_j| ≤ 2` for all pairs on every slice side; with (I1) (`Σ|ρ_i+ρ_j| ≤ 100 − s'`)
   only 33 side types survive (nonzero entries: `p` ones and `m` minus-ones; or one `±2` with ≤ 3 entries of the
   opposite sign `∓1`; or `(2,−2)`).
2. A pair with `|ρ_i+ρ_j| = 2` forces `(e_1,e_0) = (2,0)`: the slot is special at this row. So a side with
   `n_2` such pairs consumes `n_2` specials of that slot family; (I3) forces extra specials when the two sides
   of a slice have different energy (`(8b+4c) − (8b'+4c') = (2s' + n_1) − (2s + n_1')`, `b` = pairs of type (2,2),
   `c` = pairs of type (2,1)). 68 slice types `(side, side')` survive.
3. Every slice type with even weight has `specials ≥ 8·(s+s') − 60`; odd weight: `≥ 8·(s+s') − 74`.
4. Supply: direction-b slots give at most `#95-slots = 480 − E_b` specials. Sum over 60 slices:
   `16·ΣE − 3600 − 14K ≤ Σ specials ≤ 1440 − ΣE`, `K` = number of slices of odd weight. So `ΣE ≤ 296.5 + 0.83K`.
5. H95 gives `E_b ≥ 100`, and slice weights satisfy `|δ_i + δ_j| ≤ 1` for all pairs, so each direction has at
   most one slice with `δ = +1` and one with `δ = −1`, the rest `δ = 0`; each odd slice forces ≥ 18 slots of
   size 96 in its direction, so `ΣE ≥ 300 + 18K`. Contradiction for every `K`.

**What it would close.** Not a wall by itself. It kills the cube-level version of Case II ("every slot is a
BF-9 piece"), so any box-free 20-cube must contain slots with ≤ 94 ones: the cube cannot be assembled from
classified pieces only. What remains: cubes with slots ≤ 94, in particular the balanced regime (all `E_b` small,
≥ 100 slots per direction at ≤ 94), which passes every degree-level count I tried (see Killed). The identities
are also new exact linear side-constraints for any structured search (they are invisible to the 3-slice SAT).

**Why it might be true / work.** The plain count uses only the first moment of each slice's Gram matrix. (I2)
and (I3) are the second moment, and they tie the three directions together: unbalanced lines are needed to keep
`D_b ≤ 380`, but an unbalanced line can only be absorbed by slots with a degree-3 row, and BF-9 says each
95-piece has at most one. The margin is thin (296.5 vs 300), which is the main risk.

**Cheapest test.** (a) Independent re-derivation of the 33/68 type tables and of step 3 (a 100-line script;
mine is `slicetypes.py`). (b) Audit of step 5's count of forced 96-slots and of "at most one special per
95-piece" against `stability/pg.py`. (c) Build an explicit 20 × 20 matrix of slice type `(2,2)-(2,2)` or
`(2,−1,−1)-(2,−1,−1)` with all codegrees in {3,4,5} and check the predicted counts on it.

**Prior-art check.** The notes have the pair/line count (`D + E = 480` in my notation), the parity fact for
rows of a 3-stack, and "per-row bookkeeping forces constant cells to spread evenly". Nothing in the notes uses
two axes at once or the Gram second moment. Alm–Miller's 21 proof is the degenerate case (all `e = 0`).
T95 is a cube-level statement and does not touch the lab's triple reduction.

**Evidence gathered.** `ident.py`: (I1)–(I4) hold exactly on 120 random matrices (n = 12, 16, 20; (I4) with
factor (n−4)/2) and on all slices of `cube16.txt`. `slicetypes.py`: enumerates side and slice types and
verifies step 3 (minimum of `specials − 8·energy + 60` is 0 over even types, −14 over odd types) and step 4/5
(`8.5·(600+36K) − (5040+14K) = 60, 352, …> 0` for K = 0..6). Hand check of two rows of the table:
`(3,3)-(2,2)` is impossible by (I3) (108 ≠ 124); `(2,2)-(2,2)` needs 2 specials per side.

**Risk.** 70% that T95 survives an audit. Killers: an overlooked 95-piece feature that supplies a second
special; an arithmetic slip in the type table (margin is 1 special per slice); a mistake in step 5. Even if
T95 is right, it is a partial result: it does not exclude cubes containing 94-slots.

---



## Y10 (seat s3, its Proposal 3)


**Title.** Two-axis rigidity: non-collinear pairs of z-slots are non-concurrent pairs of x-slots

**Wall.** 3 (uses all 20 slices and two axes at once)

**Statement.** In a box-free 20-cube, for a pair of layers `{x, x'}`, a pair of z-values `{i, j}` and a colour γ,
say the pairs are *joined* if some `y` has the face `{x, x'} × {y} × {i, j}` monochromatic γ (then `y` is unique).
(i) *Duality (trivial but unused so far).* Rows `x, x'` are joined in the z-slot `S^z(i, j, γ)` iff columns `i, j`
are joined in the x-slot `S^x(x, x', γ)`. So the unjoined relation `U_γ ⊂ pairs(X) × pairs(Z)` is at once the
family of "non-collinear row pairs" of all z-slots and of "non-concurrent column pairs" of all x-slots.
(ii) *Fibre shapes (computed).* For a 96-piece the unjoined row pairs form a `K₄` (the 4 deficient rows), and
likewise the columns; for the anti-flag 95-piece a `K₅` on both sides; for the three flag-minus-incidence types a
`K₄` plus a star (9 or 10 pairs). In general a slot with `96 − d` ones and degrees ≤ 5 has at most `6 + 4d`
unjoined pairs.
(iii) *Exact budgets.* For each axis, (line excess) + (slot deficit) = 480 exactly:
`L_z + D_z = 480` with `L_z = Σ_lines (r − 10)²`, `D_z = Σ_slots (96 − |S|)`; hence at least 140 of the 380 z-slots
are plane pieces (deficit ≤ 1), and the same for x-slots and y-slots. Layer form: in the layer `x`, with
`agree_x(i, j)` = number of `y` where slices `i, j` agree, `Σ_{i<j} (10 − agree_x(i, j)) = 100 − L_z(x)`, and
`10 − agree_x(i, j) ≡ w_i(x) + w_j(x) (mod 2)` where `w` are the weights of the two y-lines; and
`Σ_{i<j} (10 − agree_x(i,j))² = Σ_{y<y'} (10 − agree_x(y,y'))²` (Frobenius norm of `MMᵀ` and `MᵀM`).
(iv) *Conjecture C.* There is no "clique-fibred relation with budget": no pair of relations `U_0, U_1` on
`pairs([20]) × pairs([20])` whose fibres on both sides have the shapes in (ii) for at least 140 fibres per side
and at most `6 + 4d` pairs otherwise, with `Σ d ≤ 480` on each side, and compatible with (iii).

**What it would close.** Conjecture C would give cap 19 outright, with no classification of 90–94 pieces (only
the bound `6 + 4d` on their fibres is used). Short of that, the duality gives every x-slot information about 190
z-slots at once, which is the missing coupling in the triple reduction (three slices see no second axis: inside a
20 × 20 × 3 stack the x-slots are only 20 × 3 and impose nothing new, so walls 1 and 2 are closed systems; any
proof that uses "cannot extend" has to pass through something like (i)).

**Why it might be true / work.** In the idealised case where all fibres are `K₄`: for fixed `x` the graph
`A_x = {ij : x deficient in S^z(i,j,γ)}` has exactly 38 edges and is covered by the 19 cliques `Z_{xx'}`, every
edge in exactly 3 of them; components that do this (`K₅` with its five `K₄`s, a `K₄` taken three times) need 22
vertices to make 38 edges, more than 20, so other components (with repeated or overlapping cliques, or `K₅`/`K₆`
fibres from 95-slots) are forced. This is a rigid design-type condition of the kind that tends to have no or few
solutions; it is the 3D shadow of "the 4 missing points are collinear".

**Cheapest test.** (1) Measure on the lab's own data: for `cube16.txt` compute `U_γ` and check how far the fibres
are from cliques (expected: far, since 16 is not near-extremal; this only validates code). (2) The real test:
exhaustive or SAT search for the idealised structure at "all fibres `K₄`/`K₅`" on 20 points (variables: one
4- or 5-subset per pair on each side, with `{x,x'} ⊂ X_ij ⇔ {i,j} ⊂ Z_xx'`); if it has solutions, Conjecture C
needs the weights and parity of (iii) and is much harder. Under 1 CPU-hour with a solver and symmetry breaking.

**Prior-art check.** The notes use one axis only (slot matrices for z-pairs) and say "all three axes at once" is
open. The count through monochromatic `xz`-rectangles is the same inequality as the README's (I checked: it gives
a 5.8 % slack bound, weaker), so (iii) alone is **not** new; the new part is the duality (i) with the fibre
shapes (ii) as a structural, not counting, constraint.

**Evidence gathered.** `fibres.py`: unjoined graphs of the five piece types: flag-96 `K₄ / K₄`; anti-flag
`K₅ / K₅`; flag-minus-incidence types with (rows, columns) = (10, 10), (10, 9), (9, 10) pairs, degree sequences
`[4,4,3,3,3,1,1,1]` or `[7,3,3,3,1,1,1,1]` / `[3,3,3,3,3,1,1,1]`. Hand: the identities in (iii), the 38-edge count,
and the rank bound (a layer with balanced lines needs `Σ (10 − agree)² ≥ 53`, which the 100 available units
supply, so no contradiction from rank alone). Not run: test (2).

**Risk.** 30 % that the idealised structure has no solution (which would be a strong sign); 10 % that this leads to
cap 19 within weeks. What kills it: the idealised structure exists in abundance and slots of deficit ≥ 2 (up to
240 per axis) give too much freedom.

---



## Y11 (seat s1, its Proposal 4)


**Title.** Unconditional slot-stability inequality: `Σ_slots [X(S) + 19·(96 − |S|)] ≥ 21360`

**Wall.** 3

**Statement.** For every 0/1 20 × 20 matrix, with the notation of Proposal 1,
`X_cols-side + X_rows-side = Σ(e_1+e_0)² − 200 + 10(s+s') + δ² ≥ 9.5·(s + s') − 100`
(only integrality `t² ≥ t` and (I1) are used). Summing over the 60 slices of a box-free 20-cube and using
`ΣE_b = 1440 − ΣD_b`: `Σ over all 1140 slots of Ψ(S) ≥ 21360`, `Ψ(S) = X(S) + 19·(96 − |S|)`, average ≥ 18.74.
A 96-piece has `Ψ = 0`, a 95-piece has `Ψ ∈ {19, 21}`. Conjecture (stability constant): every C4-free
20 × 20 matrix has `X(S) ≤ κ·(96 − |S|)` with `κ ≤ 5`.

**What it would close.** With the conjecture: `ΣD_b ≥ 21360/(19+κ) ≥ 890`, i.e. the usable slack of the plain
count drops from 480 to ≤ 183 per direction without any classification (to ≤ 141 if `κ = 2`). Does not close a
wall; it is the classification-free form of Proposal 1.

**Why it might be true / work.** `X` measures how far the degree sequence is from "all 4 or 5"; deleting
incidences from a plane piece raises `X` by at most 5 per deleted incidence (worst case: empty a row).

**Cheapest test.** Maximise `X(S)/(96 − |S|)` over sub-pieces of PG(2,4) minus a flag (exact, small), then an
adversarial local search over C4-free matrices with 85–93 ones for a counterexample to `κ ≤ 5`.

**Prior-art check.** New as far as the notes go. The convexity bound alone gives only `X ≤ 24 + 16·deficit`
(rows and columns), whose constant term makes it useless here; that is why a real stability statement is needed.

**Evidence gathered.** The per-matrix inequality checked on 300 random and row-balanced matrices (never
violated, far from tight on random data). `κ` not tested.

**Risk.** Inequality: safe. Conjecture `κ ≤ 5`: 50%. Value even if true: moderate.

---



## Y12 (seat s2, its Proposal 2)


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



## Y13 (seat s3, its Proposal 4)


**Title.** Stop calibrating on q = 3; use the row facts and (F, ε) as the Case II/I encoding and calibrate on q = 4 sub-objects

**Wall.** 1 and 2 (method)

**Statement.** (i) *q = 3 is not a faithful analogue.* A row full in all six slots has `(q+1)(6−q)/2` constant
cells: 6 of 12 at q = 3 (with `t₁, t₀ ∈ {2,3,4}`), 5 of 20 at q = 4, 3 of 30 at q = 5, 0 at q = 6. Likewise the
counting bound is tight (399 vs 400) only for 2 colours at q = 4; the relation is `q ≈ (number of colours)²`. The
affine-shift family of Proposal 1 does not even exist at q = 3 (three subsets of GF(3) with all pairwise
intersections and co-intersections of size 1 would have sizes summing to 4.5). So "did not finish at q = 3" and
"N = 51 of 63 at k = 12" say little about k = 20.
(ii) *Encoding.* Replace the three slice bits per cell by the pattern in `GF(4) × GF(2)`, and add, for Case II:
`t₁ + t₀ = 5` and slice weight 10 on rows full in all slots; `5 + 2t₀ ≤ u ≤ 15 − 2t₁` for every row; every row
and column has even total deficiency; at least 5 rows and 5 columns are full in all six slots; the unjoined-pair
graphs of each slot are among the shapes of Proposal 3 (ii). (iii) *Calibration objects at q = 4:* the 16 × 20
and 15 × 20 sub-stacks (affine rows only) and Conjecture A, which are small and have the same arithmetic as the
full problem.

**What it would close.** Nothing by itself; it is the encoding under which Proposals 1 (c), (d) and 2 are meant
to be run, and it removes a misleading calibration. What remains: everything.

**Why it might be true / work.** The existing `case2.py` gives the solver degrees ≤ 5 and slice weights only;
the facts above are consequences the solver cannot find by unit propagation (they are counting identities), and
in Case II they fix the type of 5 or more whole rows.

**Cheapest test.** Run `case2.py` at q = 4 on the 16-row sub-problem with and without the added constraints and
compare conflicts to a fixed depth; 30 minutes.

**Prior-art check.** The parity fact is in `stability/README.md`; the rest are small extensions of it. Honest
label: a variant / toolkit, not a new idea; the q = 3 warning is the part I would not want lost.

**Evidence gathered.** Hand derivations only (each is a two-line count; the full-row fact was cross-checked on
`stack80.txt`, where the 16 affine rows have 5 constant cells and 10 ones per slice).

**Risk.** Low risk, low reward. 50 % that the added constraints change solver behaviour noticeably.

---



# Appendix: preambles and other sections from the seats' files


## [s3] preamble

Folder: `tour2/critic/s3/`

Notation used throughout. A 20 × 20 × 3 stack is three 0/1 matrices `A_0, A_1, A_2`. A cell is *constant* if the
three slices agree on it; `N` = number of constant cells, `S₃ = 400 + 2N`. `T` / `T'` = cells constant 1 / constant 0
(`|T| = N₁`, `|T'| = N₀`). The colour-1 slots are `T ∪ P_a` (a = 1, 2, 3) with disjoint "petals" `P_a`, the
colour-0 slots are `T' ∪ Q_a`. For a row `r`: `t₁, t₀` = number of its cells in `T, T'`; `c_r = t₁ + t₀`;
`u` = number of its majority-1 cells. A row is *full* in a slot if it has degree 5 there.

Two hand facts used below (each a three-line count):

- **Row accounting.** The six slot degrees of a row sum to `20 + 2c_r` (a non-constant cell lies in exactly one
  slot, a constant one in three). If all six degrees are ≤ 5: `c_r ≤ 5`, and always `5 + 2t₀ ≤ u ≤ 15 − 2t₁`.
  A row full in all six slots has `t₁ + t₀ = 5`, petal sizes `5 − t₁` (colour 1) and `t₁` (colour 0), and
  exactly 10 ones in each slice (the three slice rows are pairwise orthogonal as ±1 vectors).
- **(F, ε) normal form.** The 8 cell patterns are in bijection with `GF(4) × GF(2)`: write the three slices as
  `A_i = λ_i(F) + ε` where `λ_1, λ_2, λ_3` are the three nonzero GF(2)-linear maps `GF(4) → GF(2)`,
  `F : grid → GF(4)`, `ε : grid → GF(2)`. Constant cells = `F⁻¹(0)`. The six slots are exactly the six sets
  `{F = a·ε}` and `{F = a·(1+ε)}`, `a ∈ GF(4)*`. So a stack is "six incidence structures cut out of one
  GF(4)-valued matrix"; box-free means all six are C4-free.

---



## [s1] preamble

Notation used throughout. `c` is a 2-colouring of `[20]^3`. For a direction `b ∈ {x,y,z}`:
`E_b = Σ over the 400 lines in direction b of (r − 10)²` (`r` = number of ones on the line) and
`D_b = Σ over the 380 slots of direction b of (96 − |S|)`. The basic count is the identity
`D_b + E_b = 480` (so `E_b = 100 + #96-slots − Σ_{slots ≤ 94}(96 − |S| − 1)`).
"H95" = every slot matrix, in all three directions, has ≥ 95 ones (so BF-9 applies to all 1140 slots).
For a slot `S`, `e_r = 5 − deg(r)` for a row or column `r`; `X(S) = Σ_rows e(e−1) + Σ_cols e(e−1)`.
By BF-9: a 96-slot has all `e ∈ {0,1}`; a 95-slot has all `e ∈ {0,1}` except that the type
"flag minus an incidence at a point of the removed line" has exactly one row with `e = 2`, and its transpose
has exactly one such column. Call that row/column the slot's **special**. Every slot has at most one special.

---



## [s2] preamble

Notation as in `upper/README.md`: three slices A₁, A₂, A₃; colour-1 slots E_ij = A_i∘A_j, colour-0 slots F_ij;
T = cells 111, T' = cells 000, N₁ = |T|, N₀ = |T'|, N = N₁ + N₀. "Deficit" of a slot = 96 − |slot|.
"Embeds" = is contained, after permuting rows and columns, in PG(2,4) minus one point and one line.
Everything below is unaudited; scripts are in this folder (`c/`).

---



## [s3] Killed during this pass

- **Homology-twisted sunflower** (colour-1 slots `G, hG, h²G` with `h` an order-3 homology acting on line labels;
  core 45 in the full plane, which looked like a perfect fit for `N₁ + N₀ = 85`): dead by the row inequality.
  Wherever the removed point and line are placed, some row or column fixed by `h` (the centre, a point of the
  axis on the removed line, or the line joining the removed point to the centre) has 4 cells in `T` and no
  petal cell, leaving 16 majority-0 cells for three slots of degree ≤ 5 with `16 + 2t₀ ≤ 15`: impossible.
- **`Z_15`-invariant Case II** (Singer group of the anti-flag stabiliser): slice blocks would need
  `|S_i| + |S_j| = 15` for all three pairs; total 22.5.
- **Slice-cycling `Z_3` symmetry with a pure column (or pure row) action**: fixed columns would be all-constant,
  20 constant cells in a column against the bound 5.
- **Counting through monochromatic `xz`-rectangles of the y-layers**: valid but weaker (needs ≥ 68,000 of at most
  72,200; 5.8 % slack against the README's 1.3 %).
- **Rank / Hadamard obstruction per layer** (20 pairwise orthogonal balanced ±1 rows cannot exist): quantitative
  form needs `Σ (10 − agree)² ≥ 53` per layer, and the deficient rows of perfect slots already supply 100.
- **"16 commonly full rows ⇒ N ≤ 80" without the parallelism hypothesis**: my first proof was wrong (the six
  affine planes can have different parallel classes); demoted to Conjecture A.
- **q = 3 version of the affine-shift family**: does not exist in full (4.5 argument); the best partial version
  has at most one constant cell per class and row, about 36–40 of 63 by hand count (not run), below the lab's 51.
- **Annealing upward from the N = 80 stack**: 8 runs, no box-free state with N ≥ 81 (not a proof of anything).

Time spent (your estimate, minutes): 115

Files read: `tour2/BRIEF.md`;
in `/home/user/open-problems-lab/explorer/box-free/`: `README.md`, `upper/README.md`, `upper/sunflower.py`,
`stability/README.md`, `stability/pg.py`, `stability/case2.py` (directory listings of `upper/`, `stability/`,
`stability/logs/`, `upper/stack18/`); `/mnt/project-files/box-free/neighbour-scout-dec3.md`.
Files written (all in the folder above): `proposals.md`, `affine80.py`, `stack80.txt`, `fibres.py`, `sa.c`,
`sa2.c`, `sa_*.log`, `sa2_*.log`.


## [s1] Killed during this pass

- **Twin lemma** ("two disjoint ≥ 95-pieces cannot have equal row-degree and equal column-degree vectors",
  which would have killed the balanced regime `E = 0`): false. Witness: `S_0 = S_1` with every line moved to a
  parallel line of AG(2,4) and the four points of the removed line permuted without fixed point.
- **"(I1) alone forces s + s' ≤ 10 per slice, hence all slots exactly 95"**: false; side type `(2,−2)` has
  `s = 8` with `Σ|ρ_i+ρ_j| = 72`, so `(8,8)` slices pass (I1).
- **H95 by the aggregated LP without the forced-96 count for odd slices**: feasible, 1416 ≤ 1440
  (6 odd slices of type `(−2,1,1,1)`, even slices mixing `(2,2)-(2,2)` and `(2,−1,−1)-(2,−1,−1)`).
- **Any contradiction from degree-level first/second moments alone** (line count, (I1)–(I4), monochromatic
  rectangle count `68000 ≤ 69920`): the balanced regime (all lines 10/10, every slice Gram `20I − 4A` with `A`
  5-regular, `D_b = 480`) satisfies all of them.
- **Classification-free version of Proposal 1 via the convexity bound `X ≤ 12 + 8·deficit` per side**: the
  constant 12 per slot swamps the 480 budget.
- **Adversarial matrix test of the slice inequality** (annealing over 20 × 20 matrices with all codegrees in
  {3,4,5}, `sa_slice*.c`): vacuous; annealing never found a single feasible matrix, from random or Paley starts.
- **SDP / spectral bound on one slot** as a route: not run, but a bare eigenvalue or convexity bound gives 97,
  not 96, for a slot, so a low-level SDP starts 1% behind the combinatorial count it has to beat by 1.3%.

Time spent (your estimate, minutes): 150

Files read: tour2/BRIEF.md; explorer/box-free/upper/README.md; explorer/box-free/stability/README.md;
explorer/box-free/stability/lemma2_check.py; explorer/box-free/verify16.py (head); explorer/box-free/cube16.txt;
/mnt/project-files/box-free/neighbour-scout-dec3.md. Scripts written in this folder: ident.py, slicetypes.py,
lemma2_ext.py, sa_slice.c, sa_slice2.c, sa_slice3.c.


## [s2] Killed during this pass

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
