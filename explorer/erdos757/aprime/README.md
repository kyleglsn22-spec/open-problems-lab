# Erdős #757: towards A′ ("Q8-free means 9τ ≤ 3n + m")

Thread "Prove Q8-free sets are achievable" (2026-11-30). Internal audit: pass (review on PR 3115;
four non-blocking notes applied). Target from `../tight/TIGHT.md`:

> **A′.** Every Q8-free member of class C satisfies `9τ ≤ 3n + m`.

**Start here.** `STRUCTURE.md` states in one place what is proved so far: a conditional structure theorem for a
smallest counterexample, with a table of which lemma and which audited PR each clause rests on. `NEGATIVE.md` lists
routes that were tried and fail. This README holds the original lemmas and proofs.

**Open items as of 2026-12-02 (all audited unless marked).** A′ is still open. The main route is: smallest
counterexample → `STRUCTURE.md` (conditional on F3, plus the atom case) → F3, attacked in `CONJB.md` and
`CASEB.md`. What is closed and what is left of the F3 attack:
- *Closed:*
  - Regime (I) pieces are stars only (`GAD.md` §G8, the tripod, PR 3920).
  - Collinear-door stars (S-b): piece slack 4 (`GAD.md` §G9, PR 3921) and piece slack 5 (`GAD.md` §G11, a
    hull-side argument, PR 3994). A local replacement cannot do slack 5 (`GAD.md` §G10).
  - The star family (S-a) at 9k + 2 points (`GAD.md` §G12, Lemma D2: some pair of non-collinear doors has
    a_ij ≥ −8; PR 3995).
  - The tight family (B3′) (`GAD.md` §G13, the same pair count on D'' = {d1, d3}; PR 3996).
  - Case (B1) of Theorem I, all regimes and all hull sizes including c = 14 (`GAD.md` §G14, a finite accounting
    check with Lemma OUT, plus a block check at c = 14; PR 3999).
  - Q8 blocker with 5 one-door links, and F₇ blocker with 4 one-door links (`DOORS.md`, PR 3925). The F₇ part
    assumes H⁺ is sparse, or that its sparsity circuit contains P (`DOORS.md` §7).
  - Caveat (K2) never fails, and the points of X have degree ≤ 3 in H⁺ (Lemmas K2 and XD, `DOORS.md` §12, PR 4027).
  - Mixed obstructions made of two F₇/Q8 copies through efx: 34 of the 35 shapes die (`DOORS.md` §12, PR 4027).
  - Lemma CG: the slack of a single outside piece is fixed mod 9, which removes F₇ t = 6 slacks 1, 10, 19
    (`DOORS.md` §10, PR 4005).
  - Lemma MX3: a copy plus the circuit with P ⊄ S0 forces P ∩ S0 = X, an F₇ with efx off its centre, X saturated
    and S0 − X tight (`DOORS.md` §14, PR 4029). This is structure, not a kill.
- *Left* (each with what was tried and why it stopped):
  - **The tight family (A)** at 9k + 2 ≥ 29 points, and the base cell (28,25,12). Worked on in parallel (`CASEA.md`: LOC conjecture; §3.5 proves rule R1, Lemma COUNT and parity, leaving one window of hub counts open; §3.6 extends COUNT to all shapes (GCOUNT) and gives generalised R1 and an exact swap criterion).
  - **F₇ blocker, single outside piece:** slack {3, 12} (t = 5) or {2, 11, 20} (t = 6; `DOORS.md` §6, §10). The same
    restriction holds when the sparsity circuit contains P (`DOORS.md` §7). Tried without success: gadgets with up to
    two extra points (§8), sub-webs of L (§10), point deletions with the exact τ drop (`conjb_doorlp_del.py`, 757-46 data: all
    35 F₇ and 6 Q8 cases survive). Realisation tests R-1 to R-4 found no small web that carries the needed pairs (§11, data). The
    hard-triple census (§15, data) explains why: hard triples live in one set of at most 10 points that is within
    one edge of tight. That is an observation, not a proof.
  - **Q8 blocker, single piece** carrying all 6 links, with slack 7 or 16. Same tools, same status.
  - **Two-door links:** only a single outside piece through all six doors is left, 14 cases for F₇ and 6 for Q8
    (`DOORS.md` §9, data, PR 3997).
  - **The 11-point F₇+F₇ double core** (`DOORS.md` §13, §15, §19, §20). Closed: s = 0 (sparse). What is left, stated
    exactly: sparse with outside slack s ∈ {1, 2, 3, 4} (t = 9, 8, 7, 6 links), and s = 3 with a circuit. In the
    sparse case either the outside is one or more non-block pieces with no blocks (if there is a single outside
    piece, it needs at least 39 / 30 / 21 / 12 points, Lemma SZ), or some link straddles a block and a non-block piece (Lemma BP2).
  - **Copy + circuit with P ⊄ S0** (`DOORS.md` §14, §16–§18, §20). Closed: s = 0 (Lemma B0). What is left, stated
    exactly: outside slack s ≥ 1. Either the outside is non-block pieces only (if there is a single outside piece,
    it needs at least 25 / 16 / 7 points at s = 1 / 2 / 3, Lemma SZ), or some link straddles a block and a non-block piece (Lemma BP).
  - For both items, door accounting with per-piece cost bounds (`pieces` flag, §17) still
    leaves survivors, so more accounting will not close them; the remaining question is about the shape of a large
    outside piece, the same size range as the atom case.
  - **The atom case** of `STRUCTURE.md` (29 or more points). `ATOM3.md` (757-50, data): atoms with a 3-edge cut reduce
    to "high cost needs high slack" statements of F3 type, which small pieces support but nothing proves. Under the
    strongest of these, the one profile pair left is the EDGE3 shape, and Lemma STAR3 (757-51, `ATOM3.md` §5, unaudited)
    reduces it to an EDGE3 configuration or a 14-point block with one piece blown up. STAR3+ (757-52, §6) sends every
    blow-up except those of S5 and S8 back to EDGE3, and Lemma BLOW (757-53, §7, uses F3, unaudited) kills (B1) for
    every block. So the pencil leftover is EDGE3 alone. (Correction: a lookup-order bug hid 24 more survivors, a
    "bowtie" shape at s(H) = 0, t = 2; Lemma BOW, `ATOM3B.md` §4, reduces it to EDGE3, so 3-edge cuts still leave only
    EDGE3 under the census assumption, which remains open.) §8 (757-54, unaudited) shows GAD's tripod proof does not transfer
    (the tripod web is H itself). It reduced the star case at s(H) = −1 to Conjecture B at equality, but that case is in fact vacuous (757-63, `ATOM3C.md` §4, unaudited: two x's always lie in a common minimum transversal there), with s(H) = 0 partly done in §9 (757-55, audited): the hub of degree 2 dies, and degree 0 leaves only e2 ≤ 1. Hub degree 1 is the block case; §10 (757-56) reduces it
    to HT5 (slack-1 webs with a K3 × pair of point hard triples have at most 24 points). §11 (757-57, data): HT5 webs
    also exist at 12 and 19 points, but in every one the five points lie in a 12-point tight set, so the gadget breaks
    sparsity. Sharper target HT5″: on ≥ 25 points every HT5 configuration lies in a tight set.
    §13 (757-71, unaudited, no proof of HT5″): tight sets sharing two points have a tight union, so three hard triples
    in tight sets suffice; deletion arguments alone cannot prove HT5″; Lemmas T3 and MERGE3 (blocked surgeries on
    M − {x1, x2, x3}); data: every configuration up to 19 points has two x's on a common edge.
    §13.2 corrected (757-72): deletions off the five points can help (Lemma PATCH, `tournament/`); all 1,088 HT5
    configurations at 21 points have a cheap patch.
    §13.8 (757-73, unaudited): Lemma PRIV (a patch is the complement of the private edges of part of a minimum
    transversal); every slack-1 Q8-free class we hold (1,136 up to 19 points, 25,589 at 21) has a cheap patch, two
    21-point classes only the trivial one, and those two carry no HT5 configuration. HT5″ stays open.
    §12 (757-60, data): in the slack-2 catalogue up to 17 points, the §9(b) residue triples occur only once, in a
    10-point class whose gadget extension is a block; no e2 = 0 triple exists there.
  - Withdrawn on 2026-12-02: a script bug (an overwritten variable) had made the last two items look closed. The
    in-house Auditor caught it before merge (`DOORS.md` §13).
- *Refuted (757-34d, data; the same 30 classes as MIX in `NEGATIVE.md` §5):* the idea seat's Conjecture M3, 9τ_X ≤ 3n + m + Σ_X (2d(x) − 3) for pairwise non-adjacent
  X, where τ_X is the least size of a transversal avoiding X. It holds on all 118,969 members of Q up to 12 points.
  It fails at 17 points: a slack-2 member with three pairwise non-adjacent leaves (`m3_check.py`,
  `results/m3_check_*.log`). So "slack ≥ number of non-adjacent leaves" fails at three leaves. The variant with leaf
  weight 0 (M3′) is an open conjecture. It has no violation on the near-tight file up to 19 points, nor on 135
  leaf-merged hosts (where it is tight). Evidence and consequences are in `NEGATIVE.md` §5.

A′ implies Conjecture A for (4,5)-sets, hence `c = 5/9` exactly. **This note does not prove A′.** It proves four
lemmas (paper proofs, for the Auditor) that pin down what a smallest counterexample can look like. It also explains
where Q8 enters: **Q8 is exactly what allows an exactly tight structure with a dangling edge**, and every
abstract violator of A that we know is such a structure plus one more edge.

Notation. `H` is a 3-uniform hypergraph with `n` vertices and `m` edges, `τ` its transversal number,
`W(H) = 3n + m`, and the **slack** is `s(H) = W(H) − 9τ(H)`. τ and W add up over components, so slack does too.
A **leaf** is a vertex of degree 1. `H − Y` is the induced hypergraph on `V ∖ Y`. Class **C** = linear, `e[S] ≤ |S| − 2`
for every `S` with `|S| ≥ 2`, and F₇-free in the sense of `Lab/HenningYeo/Basic.lean`: no copy of the 5-edge
configuration {012, 034, 056, 135, 246}. Sparsity does not rule that one out (5 edges on 7 points), and it has
τ = 3, so it violates A by itself. **Q8** is the 8-point, 6-edge configuration (0,3,5) (0,4,6) (1,4,5) (1,6,7)
(2,3,6) (2,5,7): two "twin" points 5 and 6 whose three edges each split the same six points into pairs (Lemma 1).
It is in class C but is not realisable in any (4,5)-set (`../census/Q8.md`). **Q** = Q8-free members of C.
Q is closed under deleting vertices, which is all the induction below uses.

## Lemma 1. Q8 is a pair of "twin" points

**Statement.** A linear 3-graph contains Q8 if and only if it has two vertices `x ≠ y` and a 6-set `W` (not
containing `x` or `y`) such that `x` has three edges whose other two points partition `W`, and so does `y`.

*Proof.* In Q8 = (0,3,5) (0,4,6) (1,4,5) (1,6,7) (2,3,6) (2,5,7), every edge contains exactly one of 5 and 6. The
pairs at 5 are 03, 14, 27, and the pairs at 6 are 04, 17, 23. Both are partitions of W = {0,1,2,3,4,7}. Conversely,
the two perfect matchings `M_x`, `M_y` of `W` share no pair: a shared pair `pq` would sit in the two edges `xpq` and
`ypq`, which breaks linearity. Two disjoint perfect matchings on 6 points form even cycles of length at least 4, so
they form one 6-cycle `w0 … w5` with `M_x = {w0w1, w2w3, w4w5}` and `M_y = {w1w2, w3w4, w5w0}`. That is Q8 (cycle
0-3-2-7-1-4). ∎

In a (4,5)-set this says: no two points can each be the "anchor" of three progressions on the same six other
points. The test in `aprime_core.py` uses this form. `structure.py` cross-checks it against a plain sub-hypergraph
search on all 9,401 near-tight classes and finds 0 mismatches.

## Lemma 0 (recalled). Deletion

Let `H` be a counterexample to A′ in Q with `n` as small as possible. So `9τ(H) ≥ W(H) + 1`, and A′ holds for every
`H − Y` with `Y ≠ ∅`. If `S ⊆ Y` and `S` meets every edge that meets `Y`, then `τ(H) ≤ |S| + τ(H − Y)`, so
`9|S| ≥ 3|Y| + e(Y) + 1`. Here `e(Y)` counts the edges that meet `Y`. This is `../proof/README.md` §2, with the same
proof, since Q is closed under deleting vertices. Consequences used below: `H` is connected, and has no isolated vertex.

## Lemma 2. No cut vertex (new)

**Statement.** A smallest counterexample `H` to A′ has no cut vertex. That is, there is no vertex `v` and split
`E = E₁ ⊔ E₂` of the edges, both nonempty, whose vertex sets `V₁, V₂` meet only in `v`.

*Proof.* `V = V₁ ∪ V₂` (no isolated vertices). `H[V₁]` has edge set exactly `E₁`, because an edge of `E₂` inside `V₁`
would lie in `V₁ ∩ V₂ = {v}`. The same holds for `H[V₂]`. Write `H_i = H[V_i]`, `n_i = |V_i|`, `m_i = |E_i|`. Then
`n = n₁ + n₂ − 1` and `m = m₁ + m₂`, so `W(H₁) + W(H₂) = W(H) + 3`. Both `H_i` are proper, so `9τ(H_i) ≤ W(H_i)`.
- If `v` lies in a minimum transversal of `H₁` and in one of `H₂`, their union is a transversal of size
  `τ(H₁) + τ(H₂) − 1`. Then `9τ(H) ≤ W(H) + 3 − 9 < W(H)`.
- Otherwise, say `v` is in no minimum transversal of `H₂`. Then `τ(H₂ − v) = τ(H₂)`: a transversal of `H₂ − v` plus
  `v` is a transversal of `H₂`, so if `τ(H₂ − v) = τ(H₂) − 1` there would be a minimum transversal containing `v`.
  A′ for the smaller `H₂ − v` gives `9τ(H₂) ≤ 3(n₂ − 1) + m₂ − d₂(v)`, where `d₂(v) ≥ 1` is the degree of `v` in `H₂`.
  The union of minimum transversals of `H₁` and `H₂` covers `H`, so `9τ(H) ≤ W(H₁) + W(H₂) − 3 − d₂(v) < W(H)`.

Both cases contradict `9τ(H) ≥ W(H) + 1`. ∎

## Lemma 3. A leaf forces an exactly tight structure with a leaf (new)

**Statement.** Let `u` be a leaf of a smallest counterexample `H` to A′, with edge `uab`. Then `d(a) = d(b) = 2`,
`9τ(H) = W(H) + 1` exactly, and `H − {u, a}` has slack exactly 0 and has `b` as a leaf. The same holds with `a` and `b`
swapped.

*Proof.* Lemma 0 with `Y = {u, a}`, `S = {a}` gives `9 ≥ 6 + d(a) + 1`, so `d(a) ≤ 2`. If `d(a) = 1`, take
`Y = {u, a, b}` and `S = {b}`: `9 ≥ 9 + d(b) + 1`, which is impossible. So `d(a) = 2`, and likewise `d(b) = 2`. Let `acd` be the
other edge at `a`. Deleting `u, a` removes exactly the edges `uab` and `acd`, so
`9τ(H − {u,a}) = W(H) − 8 − s'`, with `s'` the slack of `H − {u,a}`. Then `τ(H) ≤ τ(H − {u,a}) + 1` (add `a`), which gives
`W(H) + 1 ≤ 9τ(H) ≤ W(H) + 1 − s'`. So `s' = 0` and `9τ(H) = W(H) + 1`. By linearity `b ∉ acd`, so `b` has degree 1 in
`H − {u,a}`. ∎

So **if no Q8-free tight structure has a leaf, then a smallest counterexample to A′ has minimum degree ≥ 2.** This is
exactly where class C goes wrong (data in the next section).

## Theorem 4. A stronger target that closes the leaf case by itself

> **T.** Every `H ∈ Q` satisfies `9τ ≤ 3n + m − λ(H)`, where `λ(H) = 1` if `H` has a leaf and 0 otherwise.

T implies A′. It is the induction hypothesis that makes Lemma 3 bite.

**Statement.** A smallest counterexample `H` to T is connected and is one of these:
- **(a)** `9τ(H) ≥ W(H) + 1`, with **no leaf** and **no cut vertex**, plus everything in `../proof/README.md` §2
  (every vertex in a minimum transversal, `d ≤ 5`, …); or
- **(b)** exactly tight (`9τ = W`) with a leaf `u` in edge `uab`, and either
  - **(b1)** `d(a) = d(b) = 2`, and `H − {u,a}` and `H − {u,b}` both have slack **exactly 1**; or
  - **(b2)** `d(a) = d(b) = 3`, and `H − {u,a}` and `H − {u,b}` are both exactly tight with **no leaf**.

*Proof.* Components of `H` satisfy T, and slack and λ behave well over components, so `H` is connected. (In case (b),
the component with the leaf already has slack ≥ 1.)

(a) If `9τ ≥ W + 1`, then `H` is a smallest counterexample to A′ as well, since T for smaller hypergraphs implies A′
for them. So Lemma 2 applies, and so does Lemma 3. In Lemma 3, `H − {u,a}` has the leaf `b`, so T gives it slack ≥ 1,
not 0. So `H` has no leaf.

(b) Now `9τ(H) = W(H)` and `H` has a leaf `u` in `uab`. Tightness together with T for `H − Y` gives the analogue of
Lemma 0: `9|S| ≥ 3|Y| + e(Y) + λ(H − Y)`.
- `d(a) ≥ 2`: if `d(a) = 1`, then `Y = {u,a,b}`, `S = {b}` gives `9 ≥ 9 + d(b)`, which is impossible. The same holds for `b`.
- `Y = {u,a}`, `S = {a}` gives `9 ≥ 6 + d(a) + λ(H − {u,a})`. So `d(a) ≤ 3`, and `d(a) = 3` forces `H − {u,a}` to
  have no leaf.
- If `d(a) = 2` but `d(b) = 3`, the previous line with `a, b` swapped says `H − {u,b}` has no leaf. But `a` has
  degree 1 there, a contradiction. So `d(a) = d(b)`.
- Slack `s'` of `H − {u,a}`: `W(H) = 9τ(H) ≤ 9 + 9τ(H − {u,a}) = W(H) + 3 − d(a) − s'`, so `s' ≤ 3 − d(a)`.
  That is `s' ≤ 1` when `d(a) = 2` and `s' = 0` when `d(a) = 3`. When `d(a) = 2`, `b` is a leaf of `H − {u,a}`,
  so T gives `s' ≥ 1`. ∎

So T reduces to two jobs. **Job (a):** leafless, cut-vertex-free hypergraphs, which is the heart of A′. **Job (b):**
rule out tight structures with a leaf, peeling down to slack-1 structures (b1) or leafless tight ones (b2). Q8 has to
be used in job (b). In class C, tight structures with leaves exist, and all of them contain Q8 (data below).

## Lemma 5. A leaf can often be removed by adding one edge (new)

**Statement.** Let `H ∈ Q`, and suppose T holds for every member of Q with fewer vertices. Let `u` be a leaf with
edge `uab`, `d(a) = d(b) = 2`, other edges `acd` and `bef`, and `H'' = H − {u, a, b}`.
- (i) If `{c,d}` and `{e,f}` are disjoint and `H'' + g ∈ Q` for some `g ∈ {cde, cdf, cef, def}`, then `9τ(H) ≤ W(H) − 2`.
- (ii) If they share one point, say `e = c`, and `H'' + cdf ∈ Q`, then `9τ(H) ≤ W(H) − 2`.

*Proof.* Let `T''` be a minimum transversal of `H'' + g`. It meets `g`.
- (i) If `T''` meets `{c,d}`, then `T'' ∪ {b}` covers `acd`, `uab` and `bef`. Otherwise it meets `{e,f}`, and
  `T'' ∪ {a}` covers all three.
- (ii) If `c ∈ T''`, add `u`. If `d ∈ T''`, add `b`. If `f ∈ T''`, add `a`.

Either way `τ(H) ≤ τ(H'' + g) + 1`. Since `W(H'' + g) = W(H) − 12 + 1` and T holds for the smaller `H'' + g`, we get
`9τ(H) ≤ W(H) − 11 + 9`. ∎

So in a smallest counterexample to T, every leaf whose neighbours have degree 2 is **blocked**: each candidate edge
breaks linearity, sparsity, F₇-freeness or Q8-freeness. This is a local, checkable condition. It is also the first
place where adding an edge, and so Q8-freeness of the result, enters. `leaf_reduction.py` (log
`results/leaf_reduction.log`) runs it on all near-tight classes:
- In the 713 tight Q8 classes of C, every leaf either has the shared shape with the candidate blocked by
  **sparsity** (775 leaves), or has `d(a) = d(b) = 3` (9 leaves, case (b2)).
- Every leaf of a slack-1 Q8-free class is blocked. That is consistent: Lemma 5 would give slack ≥ 2.
- Whenever a candidate is not blocked, the reduced hypergraph has slack exactly 0 and the class has slack exactly 2.
  So Lemma 5 is sharp.

## Theorem 6. Sharper target T*: only the 14-point blocks are exactly tight (new)

Let 𝔅 be the nine isomorphism classes of the ten known 14-point record sets (`../slack/blocks.py`). Each has
n = 14, m = 12, τ = 6, so slack 0, and minimum degree 2. For `H ∈ Q`, let `nb(H)` count the components of `H` (an
isolated vertex counts as a component) that are **not** in 𝔅.

> **T\*.** Every `H ∈ Q` has slack `s(H) ≥ nb(H)`. Equivalently: every connected member of Q has slack ≥ 1,
> except the nine 14-point blocks, which have slack 0.

T\* implies T, because a component with a leaf is not a block, and T implies A′. T\* holds for all of Q up to 28
points, conditional on PR 2592 (TIGHT.md and PR 2592: the only connected Q8-free tight classes are the nine
blocks; PR 2592 passed audit with a limit: its 56 classes were checked independently, but the from-scratch rerun
stopped at the 2-hour limit, so completeness rests on the audited engine). It is the analogue of
the Heckman–Thomas correction term. Extra components that are not blocks give extra slack, and that makes the
case analysis much tighter.

**Fact P (pair property, `block_pairs.py`).** In each of the ten 14-point sets, any two points lie together in some
minimum transversal (size 6). Triples do not: about 35 triples per block are in none.

**Statement.** Let `H` be a smallest counterexample to T\*. Then `H` is connected, is not a block, has `s(H) ≤ 0`
and has no cut vertex. If `H` has a leaf `u` (edge `uab`), then all of the following hold:
1. `s(H) = 0`, `d(a) = d(b) = 2`, and the other edges `acd` at `a` and `bef` at `b` exist.
2. `K = H − {u, a}` is **connected**, has slack exactly 1, and contains `c` and `d` (it has leaf `b`).
3. `b` lies in some minimum transversal of `K`, but **no minimum transversal of `K` contains `b` and meets `{c, d}`**.
4. If `c ∉ bef`, then `d_K(c) ≤ 3`. The same holds for `d`.
5. The same statements hold with `a` and `b` swapped, and the leaf is blocked in the sense of Lemma 5.

In particular **case (b2) of Theorem 4 (`d(a) = d(b) = 3`) cannot occur**.

*Proof.* Components satisfy T\*, and slack and `nb` add up, so `H` is connected and not a block.
Deletion now reads: if `S ⊆ Y ≠ ∅` and `S` meets every edge meeting `Y`, then
`3|Y| + e(Y) + nb(H − Y) ≤ 9|S| + s(H) ≤ 9|S|` (from `W − s(H) = 9τ(H) ≤ 9|S| + 9τ(H − Y)` and T\* for `H − Y`).

*A vertex outside every minimum transversal costs slack.* If T\* holds below `K` and `v` lies in no minimum
transversal of `K`, then `τ(K − v) = τ(K)` and `s(K) ≥ 3 + d_K(v) + nb(K − v)`, which is ≥ 4 when `d_K(v) ≥ 1`
(true wherever it is used below).

*No cut vertex.* Run the proof of Lemma 2 with slacks. If `v` lies in a minimum transversal of both sides, then
`s(H) ≥ 6`. Otherwise `s(H) ≥ s(H₁) + d₂(v) + nb(H₂ − v) ≥ 1`.

*Leaf.* `d(a) = 1` is impossible (`Y = {u,a,b}`, `S = {b}`). With `Y = {u,a}`, `S = {a}`:
`d(a) + nb(H − {u,a}) ≤ 3`.
- **`d(a) = 3`.** Then `nb(H − {u,a}) = 0`, so `H − {u,a}` is a disjoint union of `k` blocks. Let `acd`, `ac'd'` be the
  other edges at `a`. Every block contains one of `b, c, d, c', d'`, because `H` is connected. If all five lie in one
  block, then `k = 1`, `n = 16` and `m = 15 > n − 2`, so `H` is not sparse. Otherwise some point of `{c,d,c',d'}`, say
  in the pair `P₁`, lies in a block other than `b`'s block. Make that block responsible for `P₁`, make `b`'s
  block responsible for `b`, and make any block meeting `P₂` responsible for `P₂`. Each block is then responsible
  for at most two points, and by Fact P it has a minimum transversal containing them. So `τ(H) ≤ 6k`, and
  `s(H) ≥ 3(14k + 2) + 12k + 3 − 54k = 9`. Contradiction.
- **`d(a) = 2`.** By the same argument for `b`, `d(b) ≠ 3`, so `d(b) = 2`. Then `b` is a leaf of `H − {u,a}`, so its
  component `K` is not a block, `nb(H − {u,a}) = 1`, `s(H) = 0`, and every other component is a block. From
  `9τ(H) ≤ 9 + 9τ(H − {u,a})` we get `s(K) ≤ 1`, so `s(K) = 1`. By the cost of missing every minimum transversal,
  `b` lies in a minimum transversal of `K`. If `c` (or `d`) lies in a block, then a minimum transversal of `K`
  through `b` plus one of that block through `c` plus any for the other blocks gives `s(H) ≥ 9`. So `c, d ∈ K`,
  and by connectivity `H − {u,a} = K`. Tightness means `τ(H) = τ(K) + 1`, which gives item 3. For item 4: a minimum
  transversal of `K − {b,c}` plus `{b, c}` would contradict item 3 if it were smaller than `τ(K) − 1`, so
  `9τ(K) − 9 ≤ W(K) − 6 − e_K({b,c})`. With `9τ(K) = W(K) − 1` this gives `e_K({b,c}) = 1 + d_K(c) ≤ 4`. ∎

So **all of job (b) is now one narrow situation.** A slack-1 structure `K` has a leaf `b` and two points `c`, `d`
(degree ≤ 3) such that `b` is in some optimal cover, but never together with `c` or `d`. Then `H` is `K` plus two
points `a`, `u` and edges `acd`, `uab`. In class C, where T\* fails, 775 of the 784 leaves of tight Q8 classes
have this outer shape: `d(a) = d(b) = 2`, `acd` and `bef` sharing a point, and the Lemma 5 edge blocked by
sparsity. So this is exactly the place where Q8-freeness has to be used.

## Theorem 7. Job (b) is exactly a statement about "forced" points (new)

A vertex of `M` is **forced** if it lies in every maximum independent set (largest Sidon subset) of `M`, that is,
in no minimum transversal. (The single-vertex fact in Theorem 6 says a forced vertex costs slack.)

**Statement.** In the leaf case of Theorem 6, let `L = H − {u, a, b}`, and let `X` be the attachment points of the gadget:
`X = {c, d, e, f}` (edges `acd`, `bef` disjoint) or `X = {c, d, f}` (edges `acd`, `bcf`). Then `s(L) = 6` exactly, and
**every point of `X` is forced in `L`**.

*Proof.* From Theorem 6, `s(K) = 1` and `τ(H) = τ(K) + 1`. `b` lies in a minimum transversal `T` of `K`, and `T − b`
covers `L = K − b`, so `τ(L) = τ(K) − 1`. Deleting `b` (degree 1 in `K`) removes one vertex and one edge, so
`W(L) = W(K) − 4` and `s(L) = s(K) + 5 = 6`. If a minimum transversal `T''` of `L` met `X`, then `τ(H) ≤ τ(L) + 1`:
- disjoint shape: add `b` if `T''` meets `{c,d}`, else add `a`;
- shared shape: add `u` if `c ∈ T''`, `b` if `d ∈ T''`, `a` if `f ∈ T''`.

But `τ(H) = τ(K) + 1 = τ(L) + 2`. So no minimum transversal of `L` meets `X`. ∎

> **Conjecture F.** If `L ∈ Q` (with T\* holding for `L` and everything smaller) has at least three forced
> vertices on which the gadget can be attached inside Q, then `s(L) ≥ 7`.

**F implies that a smallest counterexample to T\* has no leaf**, so job (b) would be done, and T\* (hence A′)
would come down to job (a). F is a statement about one hypergraph `L`, with no leaf gadget left in it.

Conversely, F is no stronger than job (b). If `L` broke F, then `H = L + gadget` would be in Q with
`τ(H) = τ(L) + 2` (adding `a` and `b` always works, and adding one point never does), so
`s(H) = s(L) + 12 − 18 ≤ 0`, while `H` has a leaf. So **F holds for every `L` with at most 25 points**, because T\* holds up
to 28 (conditional on PR 2592). What F adds is the right *shape* for an induction: a credit for forced vertices
(F+ below).

**Evidence (`forced_vertices.py`, logs `results/forced_vertices_11.log` and `results/forced_c_counts_11.log`).** The script
enumerates every connected Q8-free member of C with at most 11 points: 6,946 classes. The same code without the Q8
filter reproduces the census counts 9, 12, 70, 517, 6,516 for C. Results:
- F holds for all of them, and **sharply**. The least slack of an `L` with an attachable all-forced gadget is exactly 7,
  at 7 points (edges 012, 034, 145, 356, forced 2, 4, 6).
- The stronger per-component form **F+: `s(M) ≥ 1 + min(2k, 6)` for connected `M` with `k ≥ 1` forced vertices** also
  holds, with equality at `k = 3, 4`. An isolated vertex (k = 1, s = 3) and a 14-point block with one pendant edge that
  adds one new point (n = 15, k = 1, s = 4; a pendant edge with two new points gives s = 7) also satisfy it. F+ on each component gives F for disconnected `L`: three forced vertices spread over
  several components cost at least 3 + 5 or 3 + 3 + 3.
- In class C, F fails, and the reason is Q8. Q8 has τ = 2 with the unique minimum transversal {its two twins}, so its
  other six points are all forced, at slack 12 for 8 points. In all 775 tight Q8 leaves of the data section (with
  `d(a) = d(b) = 2`), `L` is connected, has slack 6, contains Q8, and all of the gadget's points are forced in `L`
  (`leaf_L_check.py`, `results/leaf_L_check.log`).

**Lemma 8 (F+ for one or two forced vertices, and the split cases of F).** Assume T\* holds for everything smaller
than a connected `M ∈ Q`.
- (k ≥ 1) If `v` is forced, then `s(M) ≥ 3 + d(v) + nb(M − v)`: this is the single-vertex fact. So `s(M) ≥ 3`, and
  `s(M) ≥ 4` unless `M` is a single vertex.
- (k ≥ 2) If `v ≠ w` are both forced, then `s(M) ≥ 5`. *Proof.* If `d(v) ≥ 2`, the first bullet gives ≥ 5. If
  `d(v) = 1` (edge `vxy`) and `M − v` has a component that is not a block, it gives `3 + 1 + 1`. Otherwise `M − v` is a
  union of blocks (at most two, those containing `x`, `y`), and `w` lies in one of them. By Fact P, choose in `w`'s
  block a minimum transversal containing `w` and also `x` or `y` if they are there, and a minimum transversal of
  any other block containing the remaining one of `x`, `y`. The union is a transversal of `M` of size `τ(M − v) ≤ τ(M)`
  that contains `w`, so `w` is not forced. ∎

Consequently, in Conjecture F the gadget points can only sit in one component of `L` together: if they are spread
over two or more components, those components already have slack at least 3 + 5, 3 + 3 + 3, 5 + 5 or 3 + 3 + 3 + 3.
So **F reduces to: a connected `M ∈ Q` with at least three forced vertices has `s(M) ≥ 7`** (the case `k ≥ 3` of F+).
Two easy sub-cases of that are also settled. If some forced `v` has `d(v) + nb(M − v) ≥ 4`, the first bullet gives 7.
If two forced `v, w` have `α(M − {v,w}) = α(M) − 2`, then `τ(M − {v,w}) = τ(M)` and T\* gives
`s(M) ≥ 6 + e({v,w}) ≥ 7`. What is left is the case where every forced vertex has `d(v) + nb(M − v) ≤ 3` and every
forced pair loses only 1 from α. The 7-point example (012, 034, 145, 356) shows this case is tight.

**What a proof of F needs.** F+ is the natural next strengthening of the induction, in the Heckman–Thomas spirit:
T\* plus a credit of 2 per forced vertex, capped at 6 per component. Its smallest counterexample would again be
attacked by deletion. The single-vertex case (`s ≥ 3 + d(v) + nb(M − v)`) is already proved above. The step to two
and three forced vertices is the new work.

## Lemma 9 and Theorem 10. The open case of F is slack exactly 6 (new, 757-18)

**Lemma 9 (pendant edge on two forced points).** Let `M ∈ Q` (not necessarily connected), with T\* holding for every member of Q
with at most `n(M) + 1` points. If `c ≠ d` are forced in `M` and lie in no common edge of `M`, then `s(M) ≥ 6`.

*Proof.* Let `M' = M + cdz` with a new point `z`.
- `M' ∈ Q`. It is linear because `c, d` share no edge. It is sparse because a set containing `z` gains at most one
  edge for one point. A copy of Q8 or of the F₇ configuration through `cdz` would give `z` degree at least 2 in the copy,
  since both configurations have minimum degree 2, but `z` has degree 1.
- `τ(M') = τ(M) + 1`. A transversal `T'` of `M'` of size `τ(M)` cannot contain `z` (then `T' − z` would cover `M`
  with `τ(M) − 1` points). So `T'` is a minimum transversal of `M` that meets `{c, d}`, against forcedness.
- The component of `M'` containing `z` is not a block, because `z` is a leaf and blocks have minimum degree 2. So
  `nb(M') ≥ 1`. Connectivity of `M` is not needed (this matters below, since `L = K − b` can be disconnected).

So `1 ≤ s(M') = s(M) + 4 − 9`. ∎

Check: `pendant_leafpair.py` (log `results/pendant_leafpair_11.log`) verifies `M' ∈ Q` and `s(M') = s(M) − 5` for
all 50,941 non-co-edged forced pairs in the connected classes up to 11 points (709,817 up to 12 points,
`results/pendant_leafpair_12.log`). The least `s(M)` is exactly 6, so
Lemma 9 is sharp.

**R1–R5 (from an internal review note, re-derived here).** Let `M ∈ Q` be connected with `k ≥ 3` forced vertices and
`s(M) ≤ 6`, with T\* holding for every smaller member of Q. By Lemma 8, `s(M) ≥ 5`.
- **R1.** A smaller `N ∈ Q` with `s(N) ≤ 2` has no forced vertex. A forced vertex of `N` is forced in its component,
  which then has slack ≥ 3 by Lemma 8, and the other components have slack ≥ 0.
- **R2.** For forced `v`, `τ(M − v) = τ(M)` and `s(M − v) = s(M) − 3 − d(v) ≤ 2`, so `M − v` has no forced vertex.
  Hence every other forced `w` lies in a transversal of `M − v` of size `τ(M)`. Every such transversal misses some
  link pair of `v`, or else it would be a minimum transversal of `M` through `w`. (So the "forced pair loses 2 from
  α" sub-case in Lemma 8 cannot occur.)
- **R3.** Every forced vertex has degree 1 or 2. `s(M − v) ≥ 0` gives `d(v) ≤ 3`. If `d(v) = 3`, then `s(M) = 6` and
  `M − v` is a union of blocks `B₁, …, B_k`. Let `w` be another forced vertex and `P₁, P₂, P₃` the link pairs of `v`
  (pairwise disjoint by linearity).
  *Routing.* We pick one point from each link pair and assign it, together with `w`, to blocks so that each block
  gets at most two points. Fact P then gives each block a minimum transversal containing its assigned points. The
  union is a transversal of `M` of size `6k = τ(M − v) = τ(M)`. It covers the edges at `v` and contains `w`, which is
  a contradiction.
  - *Sparsity.* No block contains two whole link pairs: `B ∪ {v}` would have 15 points and at least 12 + 2 = 14 edges.
    In particular `k ≥ 2`, since one block would contain all of them.
  - *Case 1: some pair lies inside `w`'s block `B_w`.* Assign it to `B_w`, choosing `w` itself if `w` is in that pair.
    Each other pair has a point outside `B_w`. Assign those points to their blocks: at most two per block.
  - *Case 2: no pair lies inside `B_w`.* Some pair meets `B_w`, because `M` is connected (take the pair containing
    `w`, if there is one). Assign its point in `B_w` there (`w` itself if possible), and assign the other pairs, each with a point outside `B_w`, outside it.
  - In both cases `B_w` gets at most two points, and every other block gets at most two.
- **R4.** If `s(M) = 5`, every forced vertex is a leaf. `d(v) = 2` would make `M − v` a union of blocks. With one
  block, `M` has 15 points and 14 edges, which breaks sparsity. With two or more, the routing of R3 (with two link
  pairs instead of three) gives a minimum transversal of `M` through another forced `w`.
- **R5.** A forced leaf's edge contains no other forced vertex. If `v` is a forced leaf in edge `vwz` with `w` forced,
  the transversal of R2 through `w` covers `vwz` and so covers `M`. So two forced vertices in a common edge both have
  degree 2.

**Theorem 10.** A connected `M ∈ Q` with at least three forced vertices and `s(M) ≤ 6` (with T\* below it, up to
`n(M) + 1` points) has `s(M) = 6` exactly. In particular, in the leaf case of Theorem 6 the open part of
Conjecture F is the single value `s(L) = 6`.

*Proof.* Suppose `s(M) = 5`. By R4 every forced vertex is a leaf, and by R5 no two forced vertices share an edge.
Lemma 9 then gives `s(M) ≥ 6`. ∎

In the leaf case, Lemma 9 even applies directly: `c` and `d` are forced in `L` (Theorem 7), and they share no edge of
`L` because `acd` is their common edge in `H`. So `s(L) ≥ 6` with no further work, and Theorem 7 gives `s(L) = 6`.
This is consistent (`s(H) = 0`) and is exactly the case that still has to be ruled out.

> **Conjecture LP (leaf pair property, suggested by the review note).** In a connected slack-1 member of Q with a leaf
> `b` in edge `bef`, every vertex other than `b, e, f` lies in a minimum transversal together with `b`.

LP rules out item 3 of Theorem 6 directly: in the disjoint shape `c, d ∉ bef`, and in the shared shape `d ∉ bcf`.
So **LP closes job (b)**. Passing from `K` to `L = K − b` (a minimum transversal of `K` through `b` is `b` plus a
minimum transversal of `L`), LP says that `L` has no forced vertex outside `{e, f}`. This is a statement about
*which* points of the slack-6 structure `L` may be forced. It implies, but is not the same as, the slack-6 case of
Theorem 10 that arises in job (b).

Evidence (`pendant_leafpair.py`): LP holds for all 6 leaves of slack-1 connected classes up to 11 points, all 79 up
to 12 points (`results/pendant_leafpair_12.log`), and all 136 leaves of the slack-1 Q8-free classes in the near-tight log
(up to 28 points). In the reader's 5/9 family `S_K` (11, 20, 29, 38 points), the review note reports slack 6 with exactly two
forced points, both leaves (CP-SAT, scripts in that note; not rerun here, so not counted as evidence in the ledger).

## Lemmas 11–13. The pair property, the leafless case, and merging (new, 757-19)

These came out of an on-call exchange with the internal idea seat (notes in the project's review folder). The proofs
below are re-derived here.

> **Conjecture PAIR-E.** In a slack-1 member of Q, two points that share no edge lie together in some minimum
> transversal.

PAIR-E implies LP, because a leaf `b` shares an edge only with `e` and `f`, so it closes job (b). Evidence
(`pair_e.py`, log `results/pair_e_11.log`): in all 1,136 slack-1 Q8-free classes of the near-tight log (up to 28
points), and in all connected slack-1 classes up to 11 points, **every pair of points that never shares a minimum
transversal lies inside an edge**. There are at most 3 such pairs per class. Classes with a leaf have exactly 2 or 3,
namely the pairs inside the leaf's edge.

**Lemma 11 (no leaf, no problem).** Let `M ∈ Q` have slack 1, with T\* for every smaller member of Q. If `p, q` share
no edge and lie in no common minimum transversal, then `d(p) + d(q) ≤ 3`. In particular one of them is a leaf, and
**PAIR-E holds for every slack-1 member of Q without a leaf**.

*Proof.*
- `M` has no forced vertex: a forced vertex would give its component slack ≥ 3 (Lemma 8), while the other
  components have slack ≥ 0.
- So `p` lies in a minimum transversal `T`, and `T − p` covers `M − p − q`, giving `τ(M − p − q) ≤ τ − 1`. Equality
  holds, because a transversal of `M − p − q` of size `τ − 2`, plus `p` and `q`, would be a minimum transversal
  through both points.
- Since `p` and `q` share no edge, `s(M − p − q) = 1 − 6 − d(p) − d(q) + 9 = 4 − d(p) − d(q)`, and T\* gives
  `s(M − p − q) ≥ 0`. So `d(p) + d(q) ≤ 4`.
- Suppose the sum is 4. Then `M − p − q` has slack 0. It is therefore a union of `k` blocks: there are no isolated
  points, since an isolated point has slack 3. This gives `τ(M) = 6k + 1` and `m(M) = 12k + 4`.
  - Sparsity of `M` gives `k ≥ 2`.
  - Sparsity of `B ∪ {p, q}` (16 points, at most 14 edges) shows that each block contains at most two of the four
    link pairs of `p` and `q`.
  - Route each link pair to a block it meets, at most two per block. By Hall's condition this fails only if three
    pairs lie inside one block, which was just ruled out.
  - By Fact P each block has a minimum transversal through its assigned points. The union covers `M` with `6k`
    points, which contradicts `τ(M) = 6k + 1`. ∎

**Lemma 12 (merging the leaf: what is really left).** In the remaining case of PAIR-E (and so of LP), `p` is a leaf
with edge `pab`, and `q` has degree `d ∈ {1, 2}` and no common minimum transversal with `p`. Put `L = M − p`. Then
`L` has slack 6, and `a`, `b`, `q` are forced in `L`. If `a`, `b`, `q` are pairwise non-adjacent in `L`, adding the
edge `abq` to `L` would give slack `6 + 1 − 9 = −2`. So **`L + abq` is not in Q**.

This is Theorem 10's open case again, now seen from the leaf. (The idea seat first phrased it as merging `p` and `q`
into one point; that is the same structure.) What is left of job (b) is therefore Conjecture B (the adjacent sub-case below is closed by Lemma 14):

> **Conjecture B (blocked triples).** If `L ∈ Q` has a forced, pairwise non-adjacent triple `X` and `L + X ∉ Q`, then
> `s(L) ≥ 7`. Equality holds, for example, for F₇ minus a line, i.e. the 7-point trees 012, 034, 145, 356 and 012,
> 034, 136, 145. On data B follows from F+ at `k ≥ 3`, so it holds up to 12 points.

The blockers are:
- **Sparsity.** This lifts to `a`, `b`, `q` lying in a common tight set of `L`, which is the hull case.
- **F₇ through `X`,** in pencil form or transversal form (both occur, about evenly).
- **Q8.**

In class C, where LP fails, the blocker is **sparsity in all 775 tight Q8 leaf cases** (`leaf_merge.py`, log
`results/leaf_merge.log`).

The adjacent sub-case (`d = 2`, with an edge `qac`) was listed as open here in 757-19. **It is closed by Lemma 14
below (757-21):** `q` and `a` are forced in `L` and share the edge `qac`, so `s(L) ≥ 7`, against `s(L) = 6`.

**Lemma 13 (Q8 minus an edge, plus an alternate triple, contains F₇).** The six non-twin points of Q8 form a 6-cycle
under "share an edge", and its two independent triples are `X = {0,1,2}` and `X' = {3,4,7}` (labels as above). For
every edge `g` of Q8, `Q8 − g + X` and `Q8 − g + X'` contain the F₇ configuration (`q8_f7.py`, log
`results/q8_f7.log`). The idea seat's explanation: `Q8 + X + X'` is the Möbius–Kantor configuration, i.e. AG(2,3)
minus a point, and F₇ is AG(2,3) minus two points. In the tight Q8 leaf cases of C, exchanging a Q8 edge for the
forced triple always produces F₇. So in C, Q8 and F₇ trade places, and Q8-freeness must be used together with
F₇-freeness.

**Lemma 14 (edge drop: two forced points on one edge cost 7) (new, 757-21).** Let `M ∈ Q` (not necessarily
connected), with T\* holding for every member of Q with at most `n(M) + 1` points. If `c ≠ d` are forced in `M` and
lie in a common edge `g`, then `s(M) ≥ 7`.

*Proof.* Put `M⁻ = M − g`. It is in Q, since every condition defining Q survives deleting an edge.
- `τ(M⁻) = τ(M)`. Otherwise a minimum transversal `T` of `M⁻` has `τ(M) − 1` points. It cannot meet `g`, or it
  would cover `M`. Then `T + c` is a minimum transversal of `M` through `c`, against forcedness.
- `c` and `d` are forced in `M⁻`. A minimum transversal of `M⁻` through `c` meets `g`, so it covers `M` with `τ(M)`
  points, against forcedness. The same holds for `d`.
- `c` and `d` share no edge of `M⁻`, because `g` was their only common edge (linearity).

So Lemma 9 applies to `M⁻` (same point count, so the same T\* hypothesis): `6 ≤ s(M⁻) = s(M) − 1`. ∎

**Consequences.**
- Together with Lemma 9: any two forced points give slack ≥ 6, and slack exactly 6 needs them to share no edge.
- In a connected slack-6 member of Q with at least three forced points, the forced points are pairwise
  non-adjacent. So **F3 is equivalent to Conjecture B's setting (S4) with no adjacent case left over**, and the
  adjacent sub-case of Lemma 12 is closed. R5's "two forced vertices in a common edge both have degree 2" is now
  only relevant at slack ≥ 7.

Check: `edge_drop.py` (logs `results/edge_drop_11.log` and `results/edge_drop_12.log`) verifies, for every co-edged forced pair
in the connected Q8-free classes up to 12 points, that `M − g ∈ Q`, `τ` is unchanged, both points stay forced, and the
slack drops by exactly 1. The least `s(M)` is exactly 7, so Lemma 14 is sharp; the same least value holds
over members with three or more forced points, some two co-edged.

**Conjecture B reductions (757-20).** `CONJB.md` collects the next layer, from the on-call exchange with the idea
seat. It works with F3 (a connected slack-6 member of Q has at most two forced points, adjacency allowed). It
contains a bridge lemma, the circuit lemma for the sparsity blocker with bounds C0 and C1, the exact slack formula,
and Theorems I to III. In a smallest F3 counterexample, these cut the sparsity blocker down to (A) a saturated 9k + 2
point shape or (B) three used doors. They also cut the F₇ and Q8 blockers down to at least 4 and 5 one-door links.
Case (A) is empty at 11 and 20 points (data). These are hand proofs, pending audit.

**Case (B) and the star pieces (757-22).** `CASEB.md` collects the next layer, from on-call answers 19–24 of the
idea seat. In it, (B2) dies and (B3) reduces to a tight family (B3′). In (B1) the Pasch piece dies by a sparsity
lemma SP across the hull, and the star piece by replacement with a 4-point gadget, except for the tight family (S-a)
and stars whose doors form an edge (S-b). On data up to 12 points, (B1) regimes II–IV are empty, regime (I) is
stars only, and (S-b) has no instance. At 20 points no F3 counterexample has a degree-3 point v with H+ − v in Q.
These are hand proofs (pending audit) plus data, with each part labelled in the file.

**Job (a) structure (757-23).** `JOBA.md` collects on-call answers 26–30 of the idea seat. Lemma EC: in a smallest
counterexample every edge is critical. Lemma D2: two adjacent degree-2 points can be traded for one edge, and on all
data this raises the slack by exactly 1. Theorem CUT: with F3 below, a smallest T\* counterexample has no partition
with an edge on each side and ≤ 2 crossing edges. So job (a) reduces to "atoms". Hand proofs (pending audit) plus
data; a negative result too: small local replacements never gain structurally. Audit: pass (PR 3848).

**Lemma EDGE3 and atom data (757-24).** `EDGE3.md`: in a smallest counterexample, an edge whose three points all
have degree 2 either costs one extra transversal point, in which case the rest of H is exactly a regime-(I) piece of
CASEB §8.3, or costs two, in which case the rest has slack between 11 and 14. Conditional on GAD, the first case is the
transversal of a T7 star. Plus 3-edge-cut data for atoms. This links GAD to job (a) but closes no case. The open core
of job (a) is now "an atom above 14 points has slack ≥ 1".

**Negative results (757-25).** `NEGATIVE.md` records routes for job (a) that fail, each with a witness: a slack-1
atom on 21 points (so "slack-1 atoms stop at 12 points" and "atoms gain slack with size" are false), the counting
reason case P4 is absent from small data (it needs 7m ≥ 6n), and a mixed-graph induction MIX(3, 6) that holds up to
11 points but fails at 17 points through leaf-edges. It also lists positive leftovers, labelled as data.

**12-point data.** `forced_vertices.py 12` (log `results/forced_vertices_12.log`, 55 minutes) confirms F and F+ on
all 118,969 connected Q8-free classes up to 12 points. Both are still sharp: the least slack with an attachable
all-forced gadget is 7.

## Data (`structure.py`, log `results/structure.log`)

Over all 9,401 classes in the scanned near-tight cells (A-slack 0, 1, 2; connected members of C; from
`../tight/results/near_tight_classes.log.gz`):

| Slack | Q8-free classes | … with a leaf | Q8 classes | … with a leaf |
|---|---|---|---|---|
| 0 | 9 (the 14-point record blocks) | **0** | 713 | **713** |
| 1 | 1,136 | 136, each with exactly 1 leaf | 56 | 56 |
| 2 | 7,347 | 2,756 (1 to 3 leaves) | 140 | 140 |

- **Every tight class with a leaf contains Q8, and every Q8 tight class has a leaf.** Up to the scanned sizes, "tight
  with a dangling edge" and "contains Q8" pick out the same tight classes. T holds on every scanned Q8-free class.
- **No class with slack 0 or 1 has a cut vertex** (Q8 or not). Cut vertices first appear at slack 2 ((17,14,7)).
  This is consistent with Lemma 2 and suggests a sharper "cut vertex costs ≥ 2" lemma.
- **All six A-violators of C at (25, 23, 11)** (`../cell25/`) have exactly two leaves. For each leaf `u` and each
  neighbour `a`, we have `d(a) = 2`, and `H − {u, a}` is an exactly tight (23,21,10) structure containing Q8, as
  Lemma 3 predicts. So every abstract violator of A up to 30 points is "tight-with-a-leaf (needs Q8) plus one edge
  pair".
- With TIGHT.md and PR 2592 (the only connected Q8-free tight classes up to 28 points are the nine 14-point blocks,
  which have minimum degree 2), **T holds for every member of Q with at most 28 points**, given A′ up to 30
  (conditional on PR 2592, whose independent rerun is in progress).

## Where this leaves a full proof (honest assessment)

- The shape of what is left is very close to **Heckman–Thomas's proof that triangle-free subcubic graphs have
  independence ratio ≥ 5/14**. That bound is also tight on a 14-vertex graph (the generalised Petersen graph P(7,2)).
  Their proof shows a stronger linear inequality in `n` and `m`, with correction terms for exceptional pieces, by
  a long smallest-counterexample case analysis. T is our version of "add a correction term so the induction closes".
  Expect a proof of A′ to be of that size, not a one-page argument.
- **Job (b)** is the natural next step, and the one where Q8 must be used. Under T\* it is reduced to the single
  situation at the end of Theorem 6, and Lemma 5 forces that leaf to be blocked. In (b1), `H − {u,a}` is a slack-1
  structure with a leaf. In the data, every such Q8-free structure has exactly one leaf, which suggests the next
  correction term (two leaves ⇒ slack ≥ 2). That strengthening has its own new base case, slack 1 with two leaves.
- **Job (a)** cannot be done by deletion alone (2-regular parts are never reducible, `../proof/README.md` §3). It
  needs reductions that add edges back, and adding an edge can create Q8. That is the second place Q8 enters.
- Not done here: the (30,27,13) cell (needs about 32 GB, see TIGHT.md). An abstract annealing falsifier for A′ was
  tried and dropped. Random moves are far too weak in this class: with Q8 allowed it did not even reach the known
  slack −1 violators at 25 points (best slack 7), so it was not committed.

## Files

- `aprime_core.py`: hypergraph with incremental class tests (linear, sparse by a Hall test, Q8 through Lemma 1), the
  Q8 and F₇ tests, and the independence number by SAT.
- `selftest.py` (`results/selftest.log`): the ten 14-point blocks are Q8-free members of C with slack 0. Building Q8 in
  20 random edge orders is refused at the last edge. The F₇ test finds the 5-edge configuration in 20 relabelled
  copies, which pass the sparsity test. The incremental sparsity test agrees with brute force on 300
  random 8-vertex cases.
- `structure.py` (`results/structure.log`, about 3 minutes): the data section above.
- `leaf_reduction.py` (`results/leaf_reduction.log`, about 1 minute): Lemma 5 on data.
- `block_pairs.py` (`results/block_pairs.log`, seconds): Fact P for the ten 14-point sets.
- `leaf_L_check.py` (`results/leaf_L_check.log`, about 10 minutes): the structure of `L` at the tight Q8 leaves.
- `forced_vertices.py` (`results/forced_vertices_11.log`, `results/forced_c_counts_11.log`, a few minutes each):
  enumeration of connected Q8-free members of C up to 11 points, and Conjectures F and F+ on them. Needs `networkx`.
- `pair_e.py` (`results/pair_e_11.log`, about 2 minutes): Conjecture PAIR-E on data.
- `leaf_merge.py` (`results/leaf_merge.log`, seconds): which class rule blocks `L + abq` in the tight Q8 leaf cases of C.
- `q8_f7.py` (`results/q8_f7.log`, seconds): Lemma 13.
- `CONJB.md` with `conjb_circuit775.py`, `conjb_doors.py`, `conjb_caseA.py`: the Conjecture B reductions (757-20).
- `DOORS.md` (757-34) with `conjb_doorlp.py`, `conjb_doorlp_svals.py` (`results/conjb_doorlp*.log`): the door accounting of CONJB Parts II/III solved exactly for one-door links. Q8 with t = 5 is dead, F₇ with t = 4 is dead (tripod), and only single pieces remain at t = 5, 6.
- `pendant_leafpair.py` (`results/pendant_leafpair_11.log`, about 2.5 minutes; `results/pendant_leafpair_12.log`, about an hour): Lemma 9 identity and Conjecture LP.
- `CASEB.md` and its scripts (`conjb_ext20.py`, `conjb_b1_search.py`, `conjb_b1_union.py`, `conjb_gadgets.py`, `conjb_dooredge.py`, `conjb_sb.py`, `pair_e_slack.py`, `make_classes_pkl.py`): notes 757-22, see the data section of `CASEB.md`.
- `JOBA.md` and its scripts (`joba_d2.py`, `joba_d2_shapes.py`, `joba_r3.py`, `joba_r3s.py`, `joba_q56.py`, `joba_expand.py`, `joba_nest.py`, `joba_cuts.py`, `joba_cuts2.py`, `joba_mixed.py`): notes 757-23, see the data section of `JOBA.md`.
- `EDGE3.md` and its scripts (`joba_edge3.py`, `joba_f123.py`, `joba_cuts3.py`, `joba_cuts3b.py`): notes 757-24, see the data section of `EDGE3.md`.
- `STRUCTURE.md`: notes 757-26, the assembled conditional structure theorem (no new mathematics).
- `joba_sk.py` (`results/joba_sk.log`): skeleton-lens checks S1–S2 after 757-26, unaudited data.
- `f3_hunt.py` (`results/f3_hunt_seed11..13.log`; witness rerun `results/f3_hunt_seed13_witness.log`, checked by `f3_witness_check.py`): simulated-annealing hunt for F3 counterexamples among connected members of Q up to 30 points (3 seeds, about 100,000 steps each, about 165,000 webs evaluated in all). No hit. Least slack seen with at least 3 forced points was 7 (at 7, 9 and 27 points), so F+ held on everything visited. Unaudited data, and a local search proves nothing.
- `atom3c_eq7.py` (`results/atom3c_eq7_11.log`, `results/atom3c_eq7_12.log`): every connected member of Q with slack 7 and at least 3 forced points up to 12 points (none on 12) (2 on 7 points, 12 on 9 points), plus the 27-point `f3_hunt` witness; each passes the blocked-triple, triangle-gadget and two-pendant tests (757-63, `ATOM3C.md` §5). Data, unaudited.
- `GAD.md`: notes 757-27, partial results on Conjecture GAD (shapes, the two-pair join, slack 4 killed under hypothesis J-Q). Internal audit: pass with fixes, PR 3879. Scripts `gad_s4_blocks.py` (`results/gad_s4_blocks.log`) and `gad_relax.py` (`results/gad_relax_8.log`, data for G5), `gad_f7_gadgets.py` (`results/gad_f7_gadgets_8.log`, `results/gad_f7_gadgets_9.log`, blocker data for G7), `gad_tripod_blocks.py` (`results/gad_tripod_blocks.log`, G8: the tripod shows regime (I) is the star only, notes 757-32).
- `saturated_ladder.py`, `ladder/` (`results/saturated_ladder.log`): idea-seat on-call 38 tests of reverse steps on saturated members. Up to 12 points only 42 of 92,258 saturated classes have no reverse step in Q, and the blocks all have one. But no reverse path from S_0, S_1, S_2 reaches the single edge, and the stuck rungs below S_2 sit at 19 to 21 points, with every H2 blocked by linearity. So the seed list grows with n. Unaudited data.
- `star_account.py` (`results/star_account.log`, `results/star_account_all.log`): idea-seat on-call 39 star-account tests on max-degree-3 classes. The formula s = def + max(3t3 − t2 − 5t1) holds on all 25,346. On near-tight classes (s ≤ 2, 231 classes), every maximal strongly independent I is optimal. Over all slacks, 13 classes (slack ≥ 9) have no optimal maximal I: the best maximal I falls 9 short of the optimum, and the worst maximal I falls up to 18 short. Unaudited data. Coverage gap: S_0–S_2, the 21-point atom and 7 of the 9 blocks have a point of degree 4, so they are not covered.
- `STARS.md`: notes 757-28 and 757-29 (§6, Lemma CO-SHARP), the star account identity, its two-stage form, Lemmas J-count and CO-SHARP and Conjecture CO-OPT (data to 19 points; threshold over all slacks up to 12 points). Unaudited. Scripts `co_opt.py`, `co_opt_threshold.py` (`results/co_opt.log`, `results/co_opt_threshold.log`).
- `NEGATIVE.md` and its scripts (`joba_g1.py`, `joba_g2.py`, `joba_p4.py`, `joba_h123.py`, `joba_h1b.py`, `joba_k2.py`, `joba_k2_verify21.py`, `joba_k3.py`, `joba_mix.py`, `joba_moves.py`, `joba_t1.py`, `joba_t3.py`, `joba_t4.py`, `joba_x1.py`, `joba_x2.py`): notes 757-25.
- `edge_drop.py` (`results/edge_drop_11.log`, about 1.5 minutes; `results/edge_drop_12.log`, about 3 minutes from a cached class list): Lemma 14.

Python dependencies: `python-sat`, `networkx`.
