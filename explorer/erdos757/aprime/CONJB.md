# Conjecture B: reductions of the blocked-triple case (notes 757-20)

These statements come from an on-call exchange on 2026-11-30 between the A′ proof thread and the internal idea
seat. The idea seat wrote the hand proofs. The proof thread checked them against data (scripts below) and
re-read them; they still need the in-house audit. The text below is the idea seat's consolidated version, lightly
edited: notation is matched to `README.md`, and the data lines point to scripts in this folder. It supersedes
the earlier on-call drafts wherever they differ.

**Context.** In `README.md`, job (b) and the leaf case of PAIR-E reduce to Conjecture B and an adjacent sub-case.
Here we work with the equivalent target **F3**: a connected slack-6 member of Q has at most two forced points,
adjacency allowed. That form absorbs the adjacent sub-case. (Update, 757-21: README Lemma 14 shows two forced points on a common edge
give slack ≥ 7, so in an F3 counterexample all forced points are pairwise non-adjacent and (S4) is automatic.) On data, F3 holds up to 12 points
(`results/forced_vertices_12.log`).

## Standing assumptions

(S1) T* holds for every member of Q with fewer points than H (the smallest T*
     counterexample), in the form: slack ≥ number of non-block components; in
     particular slack ≥ 0, and slack 0 only for disjoint unions of 14-point blocks.
(S2) Proved earlier in the notes: F for k ≤ 2 (one forced point ⇒ slack ≥ 3; Lemma 9:
     two forced non-adjacent points ⇒ slack ≥ 6) and "≥ 3 forced points ⇒ slack ≥ 6"
     (Theorem 10), for connected members smaller than H. For a disconnected member
     apply these per component; three forced points always give total slack ≥ 6.
(S3) F3 = "a connected slack-6 member of Q (smaller than H) has at most two forced
     points", adjacency allowed. L denotes a SMALLEST counterexample to F3.
(S4) L has a forced, pairwise non-adjacent triple X = {e,f,x}. H+ = L + efx.
     Then H+ is linear, τ(H+) = τ(L) + 1, s(H+) = −2.

"Blocked" means H+ is not in Q. Exactly one of the following is assumed in each part,
and this is caveat (K1): the named obstruction is the ONLY one, i.e.
  (K1) for every point v of the obstruction (hull S0, F7 copy, or Q8 copy),
       H+ − v is in Q.
Caveat (K2): for no such v is H+ − v a disjoint union of 14-point blocks.
(K1) is automatic for v in X, since H+ − v ⊆ L.

## Lemma V (vertex deletion in H+)

For v with H+ − v in Q: τ(H+ − v) = τ(H+) − 1 and s(H+ − v) = 4 − deg(v) (degree in
H+). Hence deg(v) ≤ 4, and deg(v) ≤ 3 under (K2).
Proof. τ drops by 0 or 1. If 0, slack is −2 − 3 − deg(v) < 0, against (S1).

## Lemma BR (bridge), no hull needed

Let h be an edge of L such that L − h has a part R1 (a union of components) with no
point of X, and let L0 = L − V(R1).
(a) If h = {d, y, y'} with d in L0 and y, y' in R1, then R1 = {y, y'}.
(b) If h = {d, d', y} with d, d' in L0 and y in R1, then R1 = {y}.
Proof of (a). τ(L) = min( τ(L0 through d) + τ(R1), τ(L0) + τ(R1 meeting {y,y'}) ).
 Case 1: some minimum transversal of R1 meets {y,y'}. Then τ(L − h) = τ(L), so
 s(L − h) = 5 = s(L0) + s(R1). X is forced in L0 (a minimum transversal of L0
 through a point of X, plus that transversal of R1, is a minimum transversal of L).
 By (S2) s(L0) ≥ 6. Contradiction.
 Case 2: y and y' are forced in R1. By (S2) s(R1) ≥ 6 (same component: Lemma 9;
 different components: 3 + 3). Let L' = L0 + pendant edge {d, z, z'}. Then
 τ(L) = τ(L') + τ(R1), and the same identity holds for transversals through any
 fixed point of X, so X is forced in L'. W(L) = W(L') − 6 + W(R1), so
 s(L') = 12 − s(R1) ≤ 6. L' is connected and in Q (a pendant edge lies in no F7, Q8
 or tight violation). By (S2) s(L') = 6, so L' is an F3 counterexample; by
 minimality |L'| ≥ |L|, i.e. |R1| ≤ 2.
(b) is identical with: y in a minimum transversal of R1 (Case 1), or y forced in R1,
 s(R1) ≥ 3, L' = L0 + {d, d', z}, s(L') = 9 − s(R1) ≤ 6.

## Part I: sparsity blocker

Assume H+ is F7-free and Q8-free but not sparse.

Lemma CI (circuit). Sparsity is the independence condition of the count matroid
"every non-empty F' spans ≥ |F'| + 2 points". H+ has a unique circuit C, containing
efx. S0 = V(C), |C| = c, |S0| = c + 1, C = all edges of H+ inside S0, C is connected,
and every point has circuit-degree ≥ 2. Z = H+[S0], Y = Z − efx = L[S0].
Under (K1), (K2) for all v in S0: every point of S0 has degree ≤ 3 in H+; exactly
three points (the doors) have circuit-degree 2; a point of circuit-degree 3 has no
edge leaving S0; a door has at most one.

Notation: a0 = 4c + 3 − 9τ(Z); a_d = 4c + 3 − 9τ_Z(d), τ_Z(d) = least transversal of
Z containing the door d. Both are ≡ 4c + 3 (mod 9).

Lemma C0 (no caveat). a0 ≥ −2. If L ≠ Y then a0 ≥ −1.
Proof. τ(Y) is τ(Z) or τ(Z) − 1. If equal, s(Z) = s(Y) + 1 ≥ 1. Otherwise X is
forced in Y, so s(Y) ≥ 6 by (S2) (Y may be disconnected) and s(Z) = s(Y) − 8 ≥ −2.
Equality forces the component of Y containing X to be a connected slack-6 member
with X forced; by minimality it is L.

Lemma C1 (needs Z − d in Q, i.e. (K1) at d). a_d ≥ −3, unless c = 14 and Z − d is a
14-point block, where a_d ≥ −4.
Proof. Z − d has c − 2 edges on c points. By (S1) its slack is ≥ 1 unless it is a
union of blocks, which forces c = 14. So 9τ(Z − d) ≤ 4c − 3 and τ_Z(d) ≤ τ(Z − d) + 1.

Exact formula. Let D' = doors with an outside edge. For D'' ⊆ D',
s(H+) = max over D'' of [ a(D'') + sum over outside pieces of β_j(D'') ],
β_j(D'') = W(R_j) + k_j − 9·(least transversal of R_j that also meets the outside
pair of every link of the piece whose door is not in D''). Pieces = connected
components of the outside when the outside pairs of links are counted as edges.

Theorem I. Under (S1)–(S4), (K1), (K2) on S0, and c ≠ 14, one of:
 (A) L = Y: L is tight on 9k + 2 points and H+ is a circuit, 3-regular except three
     doors;
 (B) all three doors carry an outside edge, and some outside piece has at least two
     link edges or a link through two doors together with another link.
Proof. If L ≠ Y, a0 ≥ −1 and a_d ≥ −3.
 One-link pieces are trivial by BR: a pendant edge at one door (β = 7 if its door is
 in D'', −2 if not) or a single point joined to two doors (β = 4 or −5).
 - Only pendant edges, a ≥ 1 of them: D'' = one used door gives
   s(H+) ≥ −3 + 7 − 2(a − 1) = 6 − 2a ≥ 0.
 - One two-door leaf and a ≤ 1 pendants: D'' = a door of the leaf gives ≥ −3 + 4 − 2a ≥ −1.
 - One piece R with exactly two links d1+P1, d2+P2 and nothing else (R connected,
   else the links are bridges). P+ = R with both doors as leaves.
   D'' = {d_i}: a_i + s(P+ − d_i) − 2 ≤ −2, so s(P+ − d_i) ≤ 3. As s(R) + 4 ≥ 4 > 3
   (NEW: if R is a block this needs s ≥ 4 > 3, still fine), no minimum transversal
   of R meets P_j: both points of P1 and of P2 are forced in R, s(R) ≥ 6.
   D'' = ∅: a0 + s(P+) − 6 ≤ −2, so s(P+) ≤ 5. s(P+) = s(R) + 8 − 9k with k = 1 or 2;
   k = 2 gives s(P+) = s(R) − 10 ≤ −2 (as s(R) ≤ 8, from s(P+ − d1) = s(R) − 5 ≤ 3),
   impossible; so s(R) = 6. (Audit note: β(∅) = s(P+) − 6 needs
   τ(P+) = τ_R(P1, P2 both met). This holds for k = 1: τ(P+) = τ(R) + 1, and since
   every minimum transversal of R misses P1 and P2, reaching τ(R) + 1 means a
   transversal of R meeting both pairs.)
   R is connected, slack 6, ≥ 3 forced points, smaller than L. Contradiction.
 These are all configurations with at most two used doors, and all with three used
 doors and only trivial pieces.

Data: structure of CI confirmed on all 775 C-failures. (A) is empty at 11 points
(enumeration) and at 20 points (extension of the 227 max-degree-3 classes of cell
(19,16,8): τ never rises), the latter modulo "some X point has degree 2 in L, or
(K1) at a degree-3 point".

## Part II: F7 blocker

Assume H+ contains a copy F of F7 on a 7-set P, with (K1), (K2) on P.
- H+[P] = F (the six non-collinear pairs of F7 form a 6-cycle: no triangle).
- By Lemma V the centre has no outside edge and each other point at most one.
- a(D'') = 26 − 9τ_F(D'') equals −1 for ∅, each door, each pair of doors, and the 6
  mixed triples; −10 for the other 14 triples (script-checked).
- For a piece all of whose links are covered, β ≥ k. With q ≥ 1 uncovered ONE-DOOR
  links, β ≥ 1 + k − 4q (S1). Proof: R' = R plus a leaf edge on each uncovered
  pair is in Q, has a leaf, and τ(R') = τ_R(meeting those pairs) (swap each leaf for
  a pair point); so β = s(R') + k − 4q ≥ 1 + k − 4q.
Theorem II. NEW (restriction): assume every link edge has exactly one point in P.
Then a counterexample has t ≥ 4 links, and if t = 4 the used doors are two full
pencil pairs. (t ≤ 2: cover all. t = 3: cover two, 3 + 1 ≥ 4. t = 4 with a mixed
triple inside the used doors: cover three, 4 + 1 ≥ 4.)
Not covered: links with two points in P (for these an uncovered link costs up to 7,
not 4; with t ≤ 2 links of any kind the case is still dead, since any two doors can
be covered).

## Part III: Q8 blocker

Assume H+ contains a Q8 copy on P through efx, with (K1), (K2) on P, and H+[P] = Q8.
Twins have no outside edge, the six other points at most one. a(∅) = 12
(τ(Q8) = 2). With D'' = ∅ and one-door links: s(H+) ≥ 12 + p − 3t.
Theorem III (one-door links): a counterexample has t ≥ 5, and t = 5 only with a
single outside piece.

## Open after this

(B) three doors; (A) at 29 points and beyond; F7 with t ≥ 4 or two-door links;
Q8 with t ≥ 5 or two-door links (update, 757-34, `DOORS.md`: F7 t = 4 and Q8 t = 5 are dead; for one-door links only
a single outside piece with t = 5, 6 remains; by 757-34c, `DOORS.md` §7, this also holds for an F7/Q8 copy together
with a sparsity circuit, P ⊆ S0); mixed obstructions (failure of (K1)); c = 14;
job (a). (The adjacent sub-case is closed by README Lemma 14, 757-21.)

## Also for the record

- Lemma PD + B4 is Lemma 11 of README.md, and the AG(2,3) lemma is Lemma 13. Lemma VX (vertex exchange: for r ∉ X
  with L_r = (L − r) + X in Q, s(L) ≥ s(L_r) + 2 + deg r) and Lemma ID (identification: if p, q share no edge or
  neighbour, are never together, and M/pq ∈ Q, then s(M) ≥ 3 + s(M/pq)) are one-line counts, recorded here unaudited.
- Withdrawn: candidate (O), Hypothesis H, CIRCUIT as first stated, SLACK1, and
  "a = +3" for Q8 (should be a(∅) = 12).
- Realisability: F3 and PAIR-E are statements about Q, which is strictly larger
  than the realisable class at slack 1 (TIGHT.md: P9.2, P10.1, P12.96–100). None of
  those patterns is a counterexample to anything here.

## Data and scripts

- `conjb_circuit775.py` (`results/conjb_circuit775.log`, 20 seconds): Lemma CI's structure on all 775 tight Q8 leaf cases of C.
  Each has exactly 3 doors, every other hull point has circuit-degree 3, and the 2 edges leaving the hull sit at
  doors. In C a door can carry 2 of them, because C allows degree 4.
- `conjb_doors.py` (`results/conjb_doors.log`): the a(D) tables for F₇ and Q8 used in Parts II and III.
- `conjb_caseA.py 19,16,8` (`results/conjb_caseA_20.log`): case (A) at 20 points. The 227 Q8-free classes of the
  slack-1 cell (19,16,8) with maximum degree 3 give 129,140 ways to attach a new point by three disjoint
  non-adjacent pairs. In none of them does τ rise, so there is no 20-point case-(A) counterexample. This relies on
  the near-tight log being complete for that cell (`../tight/TIGHT.md`), and holds modulo "some X point has degree 2
  in L, or (K1) at a degree-3 point".
- `conjb_caseA_anneal.py` (757-34c, data only, for the idea seat's circuit form of (A)): annealing over linear,
  F₇/Q8-free circuits on 9k + 2 points, cubic except three doors, maximising τ. At 29 points two runs of 20,000 steps
  reach τ = 11 (`results/conjb_caseA_anneal_29_s*.log`); a counterexample needs 13, and even 12 = 4k was not reached. At
  20 points, 224 pairwise non-isomorphic circuits with τ = 8 = 4k turned up. Most have no tight proper set below 18
  points, and only 5 contain a 9-point tight set (`conjb_caseA_analyze.py`, `results/conjb_caseA_anneal_20_*`). So the
  extremal circuits are not chains of segments. Sampling only.

Why K1 is needed in C1. The test was: circuits up to 12 points, X forced in Z − X plus a pendant edge at the
used door. There `a_d ≥ −2` everywhere except one 8-point circuit, Z = 012 034 057 245 356 467 137 with X = 012 and
door 6, where `a_d = −5`. There `Z − 6` = {012, 034, 057, 245, 137} is F₇, so K1 fails at `d` (container run,
`circuits_b.py`, not committed).

Not used as evidence: a CIRCUIT inequality for every door set. It fails for 2 or 3 doors on small circuits, even
with X forced. That is why Theorem I only uses `a_d` for one door at a time.
