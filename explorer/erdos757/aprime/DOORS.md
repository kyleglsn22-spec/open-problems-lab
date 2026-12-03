# The F₇ and Q8 blockers with one-door links: the door accounting solved exactly (notes 757-34)

Status: hand arguments plus an exact integer-feasibility check (`conjb_doorlp.py`, CP-SAT). Unaudited until this
PR's audit. Idea credit: the idea seat suggested trying the tripod gadget (GAD.md §G8) on these leftovers.

**Results.** These are for one-door links, in the setting of `CONJB.md` Parts II and III.
- **Q8 blocker, t = 5 links: dead.** This needs no new gadget. Theorem III had left t ≥ 5. Now t = 6 remains, and
  only with a single outside piece of slack 7 or 16.
- **F₇ blocker, t = 4 links: dead**, using the tripod. Theorem II had left t ≥ 4.
- **F₇ blocker, t = 5 and t = 6:** every split into two or more outside pieces is dead. Only a single piece carrying
  all links remains. Its slack is 3 or 12 (t = 5), or one of 0–2, 8–11, 17–20 (t = 6).
- Two-door links: §9 (757-39). The mixed obstructions (failure of (K1)) are untouched, as before.
- **Dependence on H⁺ sparse.** Only the tripod conclusions use it: F₇ with t = 4, and the F₇ split eliminations at
  t = 6. Q8 with t = 5 does not. CONJB's caveat (K1) on P does *not* imply that H⁺ is sparse. An F₇/Q8 copy together
  with the sparsity circuit, with P ⊆ S0, satisfies (K1). **Update (757-34c, §7):** that case gives the same
  survivors and slacks, so the results above no longer depend on H⁺ being sparse.

## 1. Setting and the accounting

This is `CONJB.md` Parts II and III, under (S1)–(S4), (K1) and (K2) on P.
- H⁺ = L + efx contains a copy of F₇ (or Q8) on a point set P, and **F₇ (or Q8) is the only obstruction**. In
  particular, H⁺ is sparse (this is how CONJB splits the cases; mixed obstructions are listed there separately).
- Every link edge has exactly one point in P, its door. A door carries at most one link (Lemma V). The centre of F₇
  and the twins of Q8 carry none.
- t is the number of links.
- Pieces are the components of the outside when link pairs count as edges. Piece j has k_j links, slack s_j, and
  c_j(U), the least number of extra points (over τ(R_j)) for a transversal of R_j that meets the outside pair of
  every link in U.

The exact formula (CONJB Part I, used in Parts II and III) is

    s(H⁺) = max over D'' ⊆ used doors of [ a(D'') + Σ_j ( s_j + k_j − 9·c_j(U_j) ) ],

where a(D'') = W(F) − 9·τ_F(D'') (table: `conjb_doors.py`) and U_j is the set of links of piece j whose doors are
not in D''. A counterexample has s(H⁺) = −2, so **every** D'' gives a value ≤ −2.

## 2. What is known about one piece (all proved earlier)

(c) c(∅) = 0 and c(U) ≤ c(U + i) ≤ c(U) + 1.

(V) **Leaves.** For V ≠ ∅, R_V = R + a leaf edge z_i ∪ P_i for each i ∈ V is in Q, and τ(R_V) = τ(R) + c(V).
- Proof of the τ formula: a cover uses some leaves Z ⊆ V and meets the other pairs, so the gain is
  min over Z of |Z| + c(V − Z), which is c(V) by (c).
- So s(R_V) = s + 4|V| − 9c(V) ≥ 1 by T\*: the component holding a leaf is not a block.
- The leaf z_i is forced in R_V exactly when c(V − i) = c(V).
- With f forced leaves: s(R_V) ≥ 3 if f = 1, ≥ 6 if f = 2, ≥ 7 if f ≥ 3. These come from Lemma 8, Lemmas 9/14, and
  Theorem 10 with F3 below L. Split over components, the bound is at least 9.
- |R_V| ≤ |R| + 6 < |L|, since R misses the 7 points of P. So all of these apply.

(P) **Forced pairs.** If c({i}) ≥ 1, both points of P_i are forced in R. One such pair gives s ≥ 6, and two give s ≥ 7.

(BR) **One-link pieces.** A one-link piece is a pendant edge (Lemma BR): s = 6 and c = 1.

(T) **Tripod** (GAD.md §G8, Lemmas T1–T3).
- Take links V of one piece, |V| ≥ 3, and a triple T ⊆ V. Form R_V plus the edge on the three leaves of T.
- Its τ gain is g = min over leaf sets Z with Z ∩ T ≠ ∅ of |Z| + c(V − Z). So s_j + 4|V| + 1 − 9g ≥ 0, and ≥ 1 if
  |V| > 3.
- This needs the graph to be in Q:
  - *Linear and Q8-free:* as in T2.
  - *Sparse:* this needs e[S] ≤ |S| − 3 for every S ⊆ V(R) containing the three pairs of T. If instead
    e[S] ≥ |S| − 2, then in H⁺ the set S ∪ P spans at least (|S| − 2) + 3 links + 5 edges of the copy (when T is
    three links). That is |S ∪ P| − 1 edges, which contradicts the sparsity of H⁺.
  - *F₇-free:* this holds unless T is a star whose three outer points form an edge of R (T3). Call such a triple
    *exempt*.
- Two exempt triples share at most one link. Sharing two pairs forces the same centre, and two outer triples that
  share two points cannot both be edges (linearity).

For Q8, a(D'') uses W = 30. The "+5 edges of the copy" in the sparsity step becomes "+6".

## 3. Two hand proofs

**Q8, t = 5 (dead).**
- Theorem III leaves a single piece R with five links.
- For each choice of five doors among the six non-twins, exactly one triple D₀ of them has a(D₀) = 3. Let U₀ be the
  other two links.
- The formula at D'' = D₀ gives 3 + s + 5 − 9c(U₀) ≤ −2, so 9c(U₀) ≥ s + 10.
- The leaf bound (V) on U₀ gives s + 8 − 9c(U₀) ≥ 1, so 9c(U₀) ≤ s + 7.
- These contradict each other. ∎

**F₇, t = 4 (dead).**
- By Theorem II, the doors are two full pencil pairs. Then a(D'') = −1 for |D''| ≤ 2, −10 for |D''| = 3 and −19 for
  |D''| = 4.
- *Splits.*
  - 1+1+1+1: D'' = two doors gives −1 + 7 + 7 − 2 − 2 > −2.
  - 2+1+1: D'' = the two pendant doors gives ≥ −1 + 14 + (1 + 2 − 8) > −2.
  - 3+1: D'' = the pendant door plus one other gives ≥ −1 + 7 + (1 + 3 − 8) > −2.
  - 2+2, with pieces A (links a, b) and B (links c, d):
    - D'' = {a′, c′}, with a′ ∈ {a, b} and c′ ∈ {c, d}, leaves one link of each piece open. Every such choice needs
      c_A(open) + c_B(open) ≥ 1. So one piece, say A, has both singles ≥ 1. By (P), s_A ≥ 7.
    - D'' = {c, d} gives 9c_A(ab) ≥ s_A + s_B + 5, so c_A(ab) ≥ 2. Then (V) gives s_A ≥ 11.
    - D'' = all four gives s_A + s_B ≤ 13, so s_B ≤ 2.
    - D'' = {a, b, c} gives 9c_B(d) ≥ s_A + s_B + 6, so c_B(d) ≥ 1. By (P), s_B ≥ 6, a contradiction.
- *One piece with four links.*
  - From D'' = all, s ≤ 13. From the six D'' of size 2, 9c(pair) ≥ s + 5 for every pair of links.
  - If s ≤ 4:
    - Every pair has c ≥ 1.
    - Some single has c ≥ 1? Then it is a forced pair, so s ≥ 6. So all singles are 0.
    - Leaves on three links: a triple with c = 2 gives slack s − 6 < 0. So c(triple) = 1. All three leaves are
      forced, which gives s + 3 ≥ 7 and so s = 4.
    - At most one point is forced (two forced points give s ≥ 6). Shared points of pairs are forced, so either some
      three pairs span ≥ 5 points or all four share a point y.
    - In the second case, at most one of the four outer triples is an edge (linearity). So some triple T is not
      exempt.
    - The tripod on T has gain 2 and slack 4 + 13 − 18 < 0.
  - If 5 ≤ s ≤ 13:
    - c(pair) ≥ 2, so every single is ≥ 1 and every pair point is forced.
    - Leaves on two links: s − 10 ≥ 1, so s ≥ 11.
    - Leaves on three links: c(triple) ≥ 2. Gain 3 would give s − 15 < 0, so c(triple) = 2.
    - Then all three leaves are forced, so s − 6 ≥ 7 and s = 13.
    - Some triple T is not exempt. Here every pair point is forced, so the earlier argument does not apply; argue
      directly instead. If two triples of the four pairs are both stars, they share two pairs and hence the same
      centre y. So either some triple is not a star, or all four pairs pass through y, and then at most one of the
      four outer triples is an edge (linearity).
    - The tripod on T has gain min(1 + 2, 2 + c(single), 3) = 3, since c(single) ≥ 1. Its slack is
      13 + 13 − 27 < 0. ∎

## 4. The exact check (`conjb_doorlp.py`)

For F₇ with t ≥ 4 and Q8 with t ≥ 5, the solver enumerates every set of used doors and every partition of the links
into pieces: 740 and 515 cases. It asks whether integers s_j and c_j(U) exist that satisfy (c), (V), (P), (BR) and
the counterexample inequalities for every D''.
- Run with the argument `tripod`, it adds (T). The solver may mark any family of triples exempt, subject to the
  sharing rule.
- `conjb_doorlp_svals.py` lists the feasible piece slacks of the survivors.

| case | without (T) | with (T) |
|---|---|---|
| F₇, t = 4 | one piece, s ∈ {4, 13} (three door sets) | none |
| F₇, t = 5 | one piece, s ∈ {3, 12} (all six door sets) | same |
| F₇, t = 6 | one piece, s ∈ {0–2, 8–11, 17–20}; split 2+4 with (s_A, s_B) ∈ {(7, 4), (7, 13)} | one piece only, same slacks |
| Q8, t = 5 | none | none |
| Q8, t = 6 | one piece, s ∈ {7, 16} | same |

Logs: `results/conjb_doorlp.log`, `results/conjb_doorlp_tripod.log`, `results/conjb_doorlp_svals.log` (seconds each).

## 6. The leaf-graph gadget (LG) (notes 757-34b; idea seat, on-call 41)

**Lemma LG.** Let V be links of one piece, and let G be a nonempty 3-graph on the leaves of R_V that is linear,
sparse and of maximum degree ≤ 2. Assume H⁺ is sparse and that no edge of G is an exempt triple. Then:
- R_V + E(G) is in Q;
- its τ gain is g = min over leaf transversals Z of G of |Z| + c(V − Z);
- s_j + 4|V| + e(G) − 9g ≥ 0, and ≥ 1 if some leaf is in no edge of G;
- forced leaves (a leaf in no optimal Z) add the 3 / 6 / 7 bounds.

*Proof* (the idea seat's, checked here).
- *Sparsity.* H⁺ sparse gives e[S] + k_S ≤ |S| for S ⊆ V(R) holding k_S pairs, as in (T). Add the sparsity of G.
- *Copies through a leaf.* A leaf in a copy K of F₇ or Q8 has K-degree ≥ 2 but only one pendant edge, so it lies in
  a G-edge of K.
- *Q8.* The twin on a G-edge is a leaf z whose two G-edges and pendant edge are all in K. The other twin y has three
  edges partitioning the six other points of z's edges, four of which are leaves.
  - If y is in R, a y-edge holding two of these leaves would be the pendant edge of both, which is impossible.
  - If y is a leaf, its pendant pair lies in that six-set, so P_y = P_z, which breaks linearity of L.
- *F₇* (centre 0).
  - Suppose a G-edge of K avoids 0, say it is 135. Then 012, 034 and 056 each meet two leaves or are pendant edges.
    If 0 were a leaf they would be three G-edges at 0, so 0 is in R, the pairs are 02, 04, 06, and 246 is an edge of
    R. That is an exempt triple.
  - Suppose a G-edge contains 0. Then 0 is a leaf of K-degree 3: two G-edges, say 012 and 034, plus its pendant 056.
    So 135 holds the leaves 1 and 3, hence is a G-edge, which forces 5 to be a leaf. Contradiction. ∎

`conjb_doorlp.py lg` adds (LG) for every V ⊆ links and every such G. There are 1, 4, 25 and 270 labelled graphs on
3, 4, 5 and 6 leaves. The exempt triples are chosen as in (T). The result:
- No further (door set, partition) case dies.
- Piece slacks narrow only for F₇ with t = 6: from {0–2, 8–11, 17–20} to **{1, 2, 10, 11, 19, 20}**.
- F₇ with t = 5 stays at {3, 12}, and Q8 with t = 6 at {7, 16}.

Logs: `results/conjb_doorlp_lg.log` and `results/conjb_doorlp_svals.log` (third block).

**What the survivors use** (`conjb_doorlp_witness.py`, log `results/conjb_doorlp_witness.log`). The log gives one
full feasible c-profile for every surviving case and slack: c(U) for all U, the pair-forced links, the forced leaves
of R_V for V = all links, the exempt triples, and the door sets at the bound −2. Rerunning with restrictions:
- Forbidding exempt triples kills nothing. No survivor needs a collinear star.
- Forbidding pair-forced links (c({i}) = 0 for all i) kills exactly the upper slack of each list: 12 (F₇, t = 5),
  19 and 20 (F₇, t = 6), and 16 (Q8). At t = 6 (s = 19, 20) and for Q8 (s = 16) every link must be pair-forced
  (c({i}) = 1 for all i). At t = 5, s = 12, some link must be pair-forced, but not necessarily all.
- With both restrictions, F₇ t = 5 at s = 3, F₇ t = 6 at s ∈ {1, 2, 10, 11}, and Q8 at s = 7 survive. The witness
  profiles printed for them (one per case) have c({i}) = 0 for every i. At s = 1, 2 every pair has c = 0, c reaches 1 on some triples, and c(all) = 2. At
  s = 3 (t = 5), 10, 11 and 7 (Q8), c(all) = 3 except at s = 3, where c(all) = 2.
So a sharper lemma for these cases has to use the c-profile itself (how the pairs P_i sit in R), not exemption and
not pair forcedness.

## 7. The mixed case: an F₇/Q8 copy plus the sparsity circuit, P ⊆ S0 (notes 757-34c; idea seat, on-call 43)

Status: two short lemmas (idea credit: the idea seat; the proofs below are re-derived) plus a rerun of the exact
check. Setting: §1, except that H⁺ need not be sparse. Its edges are L (sparse) plus one edge, so H⁺ has exactly one
sparsity circuit C₀, with point set S0 ⊇ P, and e[S] ≤ |S| − 1 for every S. Put S1 = S0 − P. A *circuit link* is a
link whose outside pair lies in S1. Let t_C be the number of circuit links.

**Lemma MX1.** t_C ≥ 3.

*Proof.* Every S has e[S] ≤ |S| − 1, so the edges inside S0 are exactly C₀, with |S0| − 1 edges. They are the
copy's edges (5 for F₇, 6 for Q8), the circuit links, and the edges inside S1. Links have one point in P, so no
other edge meets both P and S1. Since |S0| = |P| + |S1|, we get |P| + |S1| − 1 = (|P| − 2) + t_C + e[S1], that is
t_C = |S1| + 1 − e[S1]. (In F₇ and Q8 the copy has |P| − 2 edges.) Each circuit link has two points in S1, so
|S1| ≥ 2, and S1 is a proper subset of L, so e[S1] ≤ |S1| − 2. Hence t_C ≥ 3, with equality iff S1 is tight. ∎

**Lemma MX2.** Let V be links of one piece R, and G a linear 3-graph on the leaves of V with e_G[Z′] ≤ |Z′| − 2 for
|Z′| ≥ 2. Then R_V + E(G) is sparse unless every circuit link is in V and there is a leaf set Z′ that contains the
leaves of all circuit links and has e_G[Z′] = |Z′| − 2 ≥ 1.

*Proof.* Take S ⊆ V(R) holding k_S link pairs, and leaves Z′ with k′ ≤ k_S of their pendant edges inside S. In H⁺,
S ∪ P spans e[S] + k_S + (|P| − 2) edges, so e[S] + k_S ≤ |S| + ε, where ε = 1 only if S ∪ P ⊇ S0. That needs
S ⊇ S1, so every circuit link has its pair in S.
- If e_G[Z′] = 0, sparsity of R and k′ ≤ |Z′| give the bound, as in §6.
- Otherwise the count is e[S] + k′ + e_G[Z′] ≤ (|S| + ε − (k_S − k′)) + (|Z′| − 2). This exceeds |S| + |Z′| − 2 only
  if ε = 1, k′ = k_S and e_G[Z′] = |Z′| − 2. Then every link with pair in S, in particular every circuit link, is in
  V with its leaf in Z′. ∎

For the tripod (G one edge T), the only leaf set with e_G[Z′] = |Z′| − 2 ≥ 1 is T itself. So the tripod on T is
sparse unless t_C = 3 and T is exactly the set of circuit links. The proofs that the tripod and the LG graphs are
F₇-free and Q8-free (T2, T3, §6) never use sparsity of H⁺. Nor do (c), (V), (P) and (BR).

**The rerun** (`conjb_doorlp.py tripod mixed`, `conjb_doorlp.py lg mixed`). The solver gets one more unknown: a set of
at least 3 used links marked "circuit", allowed to spread over several pieces. A tripod or LG constraint on links V of
piece j is imposed only when MX2 certifies sparsity: not when all circuit links lie in some leaf set Z′ ⊆ V with
e_G[Z′] = |Z′| − 2 ≥ 1. The result is the same as in the sparse case:
- F₇: 740 cases, 7 survivors, all single pieces. t = 4 is dead, and so are all splits at t = 5, 6.
- Q8: 515 cases, 1 survivor.
- Piece slacks (`conjb_doorlp_svals.py`, last two blocks): F₇ t = 5 {3, 12}; F₇ t = 6 {0–2, 8–11, 17–20} with the
  tripod only, and **{1, 2, 10, 11, 19, 20}** with LG; Q8 {7, 16}.

So the mixed case adds nothing new: it has the same survivors and the same slacks as §5 and §6. Logs:
`results/conjb_doorlp_tripod_mixed.log` and `results/conjb_doorlp_lg_mixed.log`.

## 8. Gadgets with extra points (LG+U), and what the survivors need (notes 757-34d; idea seat's suggestion)

The constraints so far come from gadgets whose new points are all leaves. LG+U adds u extra new points U.
- Γ is a linear, sparse 3-graph on the leaves of V together with U, and every point of U lies in a Γ-edge.
- Gain: g = min over transversals X of Γ of |X| + c(V − (X ∩ leaves)).
- The slack bound is s + 4|V| + 3u + e(Γ) − 9g ≥ 0, or ≥ 1 if a new point has degree 1.
- Forced new points add the 3 / 6 / 7 bounds. The bound 7 is used only when R_V + Γ has fewer points than L = R + P,
  that is when |V| + u ≤ 6; Lemmas 8, 9 and 14 need only T\*.
- Sparsity of R_V + Γ follows from sparsity of Γ, as in §6 and MX2.

**F₇/Q8 safety.** `potential_copy` admits Γ only if no copy of F₇ or Q8 through a new point can exist for *any* R
and *any* choice of the pairs. In such a copy:
- edges with three new points are Γ-edges;
- an edge with one new point is that leaf's pendant edge, and its other two points form the leaf's pair;
- edges with no new point are R-edges.
- The only restrictions are that pairs of distinct leaves differ and that no R-edge contains a pair.

This rejects every Γ that needs special pair geometry to be safe. That includes the single tripod (its exempt star),
and F₇ itself or F₇ minus a line on six leaves plus one point of U. If the F₇-minus-a-line graphs were admitted, they would kill the
F₇ t = 6 slacks 1, 10 and 19. So whether those slacks die depends on the geometry of the pairs.

**Result** (`conjb_doorlp_lgu.py 1` and `2`, lazy constraints over every V ⊆ links; logs `results/conjb_doorlp_lgu_*.log`).
Every survivor stays feasible at every slack, with u = 1 and with u = 2:
- F₇ t = 5: {3, 12};
- F₇ t = 6: {1, 2, 10, 11, 19, 20} (1, 10, 19 later die by the congruence of §10);
- Q8: {7, 16}.

So gadgets whose safety does not depend on the pairs, with up to two extra points, kill nothing more. Together with
§6 (exempt triples are never needed), this says the survivors can only be attacked through the geometry of the pairs
P_i inside R, meaning which coincidences and edges among the pairs exist. More gadgets of this kind will not do it.

## 5. What is left of the F₇/Q8 blockers (one-door links)

- F₇: a single outside piece carrying all t = 5 or 6 links, with slack 3 or 12 (t = 5) or one of
  1, 2, 10, 11, 19, 20 (t = 6, after LG in §6).
- Q8: a single piece carrying all six links, with s ∈ {7, 16}.
- Gadgets with up to two extra points whose safety does not depend on the pairs kill nothing more (§8). What remains
  needs the geometry of the pairs inside R.
- These hold whether or not H⁺ is sparse. The case of an F₇/Q8 copy together with a sparsity circuit, P ⊆ S0, gives
  the same survivors and slacks (§7).
- As before: mixed obstructions and (K1)/(K2) failures. Two-door links: §9 (only a single piece through all six
  doors is left, as for one-door links).

## 9. Two-door links (notes 757-39; idea seat's pick; data with proved constraints)

Setting as in §1, but a link may now have two points in P: a two-door link {p, q, y} with y outside. Since H⁺[P] is
the copy and H⁺ is linear, {p, q} is a pair of P that no copy edge covers. The centre of F₇ and the twins of Q8 still
carry no link, and every other point of P carries at most one (Lemma V). A link is covered by D'' when one of its
doors is in D''. For a piece, c(U) now asks for a transversal of R that meets the pair of every one-door link in U and
contains the outside point y of every two-door link in U. The exact formula is unchanged.

Constraints (`conjb_doorlp2.py`):
- (c) as before.
- (V) R_V = R plus a leaf edge on the pair of each one-door link in V, plus a pendant edge y z z′ at each two-door
  link in V. Leaves and pendant edges lie in no F₇, Q8 or sparsity violation, |R_V| ≤ |R| + 6 < |L|, and
  τ(R_V) = τ(R) + c(V) (swap a pendant point for y). So s + 4|V₁| + 7|V₂| − 9c(V) ≥ 1. A link i is forced in R_V when
  c(V − i) = c(V); a forced two-door link gives two forced points z, z′ on one edge, so for f = 2 the bound 6 comes
  from Lemma 14 (adjacent forced points give 7). The 3 / 6 / 7 bounds apply as before.
- (P) as before for one-door links. For a two-door link, c({i}) ≥ 1 means y is forced in R, so s ≥ 3 (Lemma 8).
- (BR) A one-link piece carrying a two-door link is a single point (Lemma BR(b)): s = 3 and c = 1.
- (FP) s = 0 means R is a disjoint union of blocks. Any two points of a block lie in a common minimum transversal
  (README, Fact P), and different blocks are independent, so c(U) = 0 for |U| ≤ 2. This one is new; without it,
  18 more Q8 cases survive (9 of them with two pieces).

**Result (data, all constraints proved).** Over every placement with at least one two-door link (1,159 cases for
F₇, 1,865 for Q8, up to the partition into pieces), the survivors are 14 for F₇ and 6 for Q8
(`results/conjb_doorlp2.log`). Every survivor is a single outside piece that uses all six doors. So two-door links
add nothing new in kind: as with one-door links, only a single piece through every door is left. Not yet applied
here: the tripod and LG gadgets (which need the two-door analogue of their Q-membership checks) and the mixed case.

Boundary case (audit of PR 3997): the forced-point bounds need T\* up to n(R_V) + 1 points, which can equal |L| for
F₇ with L = P + R and V through all six doors. Rerun with those bounds dropped in that case, the 14 F₇ survivors are
the same, so the result does not depend on them.

## 10. Sub-webs of L, the slack congruence, and a realisation test (notes 757-41; idea seat's suggestions)

**Lemma CG (slack congruence).** For a single outside piece with t links,
    s(R) ≡ −2 − W(F) − t (mod 9),
with W(F) = 26 for F₇ and 30 for Q8.

*Proof.* Every term of the exact formula is a(D'') + s + t − 9c(U) ≡ W(F) + s + t (mod 9), and the maximum
equals s(H⁺) = −2. The solver of §4 only asked for "≤ −2" for every D''. ∎

So F₇ with t = 5 has s ≡ 3, F₇ with t = 6 has s ≡ 2, and Q8 with t = 6 has s ≡ 7 (mod 9). This removes the F₇ t = 6
slacks 1, 10 and 19. The other slacks of §6 already satisfy it. The two-door survivors of §9 satisfy it as well, so
it pins their slack mod 9 but kills none of them.

**Sub-webs of L (data, all constraints proved; `conjb_doorlp_sub.py`).** The copy F contains efx (otherwise L would
contain F), and H⁺[P] = F, so L[P] = F − efx. For every set V of links and every subfamily Γ of the edges of F − efx,
G(V, Γ) = R + (link edges of V) + Γ is a sub-web of L. It is in Q by heredity, with no gadget certificate needed, and
(S1)/(S2) apply. With g = min over door sets D ⊆ V of τ_Γ(D) + c(V − D), where τ_Γ(D) is the least set of points of
P covering Γ and containing D, we have s(G) = s + 3·n_new + |V| + |Γ| − 9g. Added constraints:
- (G0) s(G) ≥ 0, and ≥ 1 if some door of V is in no Γ-edge.
- (GF) For forced points of P in G, the 3 / 6 / 7 bounds, with 7 used only when G misses a point of P.
- (X) each point of efx is forced in L (S4).
- (EQ) some D'' attains −2.

Every position of efx and every door set was tried, on top of tripod and LG, with one piece:
- Nothing dies: F₇ 35 of 35 (efx, door set) cases survive, and Q8 6 of 6 (`results/conjb_doorlp_sub.log`, 9 min).
- Per slack (`conjb_doorlp_sub_svals.py`, `results/conjb_doorlp_sub_svals.log`), exactly the F₇ t = 6 slacks 1, 10
  and 19 die at every efx position. That is Lemma CG; the sub-web constraints add nothing beyond it.
- A sanity check confirms the constraints are wired in: demanding a gap of 2 in (X) kills the case.

**What is left of the F₇/Q8 one-door blockers:**
- F₇ t = 5, s ∈ {3, 12};
- F₇ t = 6, s ∈ {2, 11, 20};
- Q8 t = 6, s ∈ {7, 16};

always a single piece through every used door.

**Realisation test R-1 (data, necessary conditions only; `conjb_r1_realise.py`).** For F₇ with t = 6 and s ≤ 2, the
hull side alone says c(U) ≥ 1 for nine sets U: the complements of the door sets D with τ_F₇(D) = 3. These are the six
"mixed" triples {x, y, z} with x ∈ {1, 2}, y ∈ {3, 4}, z ∈ {5, 6} (not 135 or 246), and the 4-sets 1234, 1256 and
3456. In words, no minimum transversal of R meets all those pairs at once. (V) adds c({i}) = 0 for each i, and
c({i, j}) = 0 when s = 1. Pairs are pairs of points of R not inside an R-edge, and distinct links have distinct pairs.
The test was run on every Q8-free class of slack 1 or 2 in the near-tight list: 1,136 classes of slack 1 up to 19
points, and 7,347 of slack 2 up to 17 points, all connected. **No class admits such a choice of six pairs**
(`results/conjb_r1_realise.log`, 6 min). With the six triple conditions dropped, every class admits one, so the
test itself is not vacuous. Caveats:
- this is data on connected R only;
- larger R is not covered;
- a disconnected R with slack 2, such as a block plus a slack-2 web, is not covered.

At s = 2 the obstruction is that small webs have few "hard" triples of pairs (three pairs that no minimum
transversal meets together). For example, 1,213 of the 7,244 slack-2 classes on 17 points have none.

## 11. Realisation tests for every smallest survivor (notes 757-42; idea seat's R-2 to R-4; data only)

These are necessary-condition tests. The pairs P_i of the links must sit in a real web R in a way that satisfies the
hull lower bounds 9c(U_D) ≥ a(D) + s + t + 2 together with the (V)/(P) upper bounds. None of them is a proof.

**R-2, hard triples (`conjb_r2_hard.py`, `results/conjb_r2_hard_s2.log`).** At s = 2 the F₇ t = 6 profile needs six
hard triples of pairs, in a fixed pattern. A triple is hard if no minimum transversal of R meets all three pairs. The
table gives, for each Q8-free slack-2 class in the near-tight list, the largest number of hard triples among six
distinct non-co-edged pairs with single costs 0.

| points | max hard triples on six pairs (number of classes) |
|---|---|
| 8 | 6 (2) |
| 10 | 2 (9), 3 (10), 4 (30), 5 (6), 6 (13), 7 (3) |
| 15 | 2 (26), 3 (4) |
| 17 | 0 (1,213), 2 (5,871), 3 (156), 4 (4) |

So the small webs fail on the pattern and the 4-set conditions, and from 15 points on they fail on the count. Two
hard triples sharing two pairs, which the pattern needs (145 and 146), do occur. A remark on hardness at s = 2: it can
already start at pairs. With c({i}) = c({j}) = 0 and c({i, j}) = 1, neither leaf of R_{ij} is forced, so (V) allows
it.

**R-3, disconnected R (`conjb_r3_disconnected.py`, `results/conjb_r3_disconnected.log`).** Slack adds over
components, so a disconnected R of slack ≤ 2 is blocks plus one slack-1 or slack-2 component, or blocks plus two
slack-1 components. Pairs may lie inside or across components. No hits for:
- a block plus a slack-2 class of ≤ 10 points (657 unions);
- a block plus a slack-1 class of ≤ 10 points (45 unions);
- two slack-1 classes of ≤ 10 points (15 unions).

Not covered: a block plus two slack-1 classes (too slow), more than one block, and larger components.

**R-4, the other smallest survivors (`conjb_r4_realise.py`, `results/conjb_r4_realise_12.log`).** The hull and
(V)/(P) bounds are taken in general form, for every door set. The test checks c(U) ≤ j through transversals of size
τ + j. It was run on all 118,969 connected Q8-free members of C up to 12 points (`make_classes_pkl.py 12`):
- F₇ t = 5, s = 3, each of the six door sets: 4 classes, 0 hits;
- F₇ t = 6, s = 2: 73 classes, 0 hits (agrees with R-1);
- Q8 t = 6, s = 7: 132 classes, 0 hits. Here c(all) ≥ 3 is needed: a minimum transversal plus three points.

With the lower bounds dropped, every slack-7 class up to 11 points admits a choice, so the test is not vacuous. The
evidence for F₇ t = 5 and Q8 is thin, because classes of slack 3 or 7 are rare up to 12 points.

**Conjecture HT (and siblings).** Take the smallest survivor profiles: F₇ t = 6 at s = 2, F₇ t = 5 at s = 3, and Q8
at s = 7. Conjecture: no member R of Q with that slack carries pairs meeting the hull conditions. If true, each kills
its profile, but not the slacks s + 9 and s + 18. R itself has |L| − |P| ≥ 21 points (|L| ≥ 29), beyond every file
used here.

## 12. (K2) never fails, and two obstructions leave four shapes (notes 757-43)

Setting: CONJB (S1)–(S4), H⁺ = L + efx with s(H⁺) = −2 and X = {e, f, x}. Nothing here assumes (K1) or (K2).

**Lemma K2.** For no point v is H⁺ − v a disjoint union of 14-point blocks. So caveat (K2) of CONJB holds everywhere.

*Proof.* Suppose H⁺ − v is the disjoint union of b blocks B_1, …, B_b, and let d be the degree of v.
- H⁺ has 14b + 1 points and 12b + d edges, so 9τ(H⁺) = 54b + 5 + d. Then τ(H⁺) ≥ 6b and τ(H⁺) ≤ 6b + 1 force
  **d = 4** and τ(H⁺) = 6b + 1. Hence no choice of minimum transversals T_i of the blocks covers all edges at v.
- Call an edge at v *inside* B_i when its two other points lie in B_i. Sparsity of L on B_i ∪ {v} allows at most 13
  edges.
  - If v ∉ X, efx lies in one block B_0. Then B_0 − efx has 11 L-edges, so B_0 takes at most two inside edges at v,
    and every other block at most one.
  - If v ∈ X, every block lies in L, so each takes at most one inside L-edge at v, plus efx itself when e and f share
    a block.

  Either way, every block receives at most **two** inside edges of H⁺.
- Assign each edge at v to one block that contains one of its other points, with at most two edges per block. By
  Hall's theorem this is possible: a set S of edges that meets only one block consists of inside edges, so |S| ≤ 2;
  otherwise |S| ≤ d = 4 ≤ 2·(number of blocks met).
- In each block pick, for each assigned edge, its point in that block, so at most two points. By Fact P (README.md,
  checked on all ten 14-point sets by `block_pairs.py`) any two points of a block, co-edged or not, lie in a common
  minimum transversal T_i.
- The union of the T_i covers every edge at v, so τ(H⁺) = 6b. Contradiction. ∎

**Lemma XD.** Each point of X has degree at most 3 in H⁺.

*Proof.* H⁺ − x ⊆ L lies in Q for x ∈ X. Lemma V of CONJB gives deg(x) ≤ 4, and deg(x) ≤ 3 when H⁺ − x is not a
union of blocks. That holds by Lemma K2. ∎

**Two obstructions.** Every obstruction of H⁺ (an F₇ or Q8 copy, or the unique sparsity circuit) contains efx,
because L is in Q. So (K1) fails at a point v of an obstruction O exactly when a second obstruction O′ ∌ v passes
through efx. Take two distinct copies O1, O2 of F₇/Q8 through efx, and let K = O1 ∪ O2. Then K is linear, and
K − efx ⊆ L is sparse, F₇-free and Q8-free.

`conjb_mixed_cores.py` (`results/conjb_mixed_cores.log`, 45 s) enumerates every such K, mapping O2 onto O1 through
efx with its other points old or new:
- There are 35 shapes, counted by Weisfeiler–Lehman key together with the degrees of the efx points. They have 9 to
  13 points.
- In **31 of them some point of efx has K-degree 4 or 5**, which contradicts Lemma XD.
- Four shapes are left, with every efx point of K-degree 3. These are F₇+F₇ on 10 and 11 points, F₇+Q8 on 10
  points, and Q8+Q8 on 9 points (edge lists in the log; 114 labelled unions in all).
- In each of the four, the efx points carry no edge outside K. Two of them (10 points with 9 edges, 9 points with
  8 edges) contain the sparsity circuit of H⁺ as well.

**The four cores** (`conjb_mixed_four.py`, `results/conjb_mixed_four.log`, 2 min):
- **No third copy.** In none of the four can a third F₇/Q8 copy through efx with a new edge be added while keeping
  Lemma XD and K − efx in C. So the F₇/Q8 obstructions of H⁺ are exactly the copies inside K.
- **The two 10-point cores die.** F₇+F₇ (10 points) and F₇+Q8 (10 points) each contain a sparsity violation, which is
  then the unique circuit of H⁺. Every obstruction of H⁺ (each copy in K, and the circuit, since every sparsity
  violation contains the circuit) contains a point v of K-degree 4. Then H⁺ − v is in Q, and Lemma V with Lemma K2
  gives deg(v) ≤ 3, a contradiction. The script checks this on every one of the 96 labelled 10-point unions, not
  only on one representative per class: each has such a point.
- **The 9-point Q8+Q8 core dies** (`conjb_mixed_q8q8.py`, `results/conjb_mixed_q8q8.log`, 4 s). K has 8 edges on 9
  points, so it is the circuit of H⁺, and H⁺[V(K)] = K. Its three copies miss the doors 4, 8 and 2 respectively.
  - The other six points lie in every obstruction, so Lemma V with K2 gives them degree ≤ 3. That equals their
    K-degree, so they carry no outside edge.
  - For two doors a, b, every obstruction contains a or b. So H⁺ − {a, b} is in Q.
  - **Lemma V2** (the idea seat's form of Lemma V): s(H⁺ − U) = −2 − 3|U| − e(U) + 9j with j = τ(H⁺) − τ(H⁺ − U)
    ≤ |U|. Applied to U = {a, b}, it gives deg a + deg b ≤ 10, or 11 if a and b share an edge.
  - The outside is then one-door links at the doors (any number) and two-door links on the door pairs (at most one
    each), within those caps: 461 configurations.
  - The outside is treated as one possibly disconnected piece, with (c), (V) and its forced-point bounds, (P) and
    (FP), and the exact formula with a(D) = 35 − 9τ_K(D) (8, 8, −1, −10 for 0, 1, 2, 3 doors).
  - **No configuration survives**, even without the equality of Lemma CG. Relaxing the bound −2 to +6 lets 224
    survive, so the test is not vacuous.
- **One core is left:** F₇+F₇ on 11 points, with no sparsity violation inside K. Only the efx points lie in both
  copies, so the four private points of each copy may carry links. These are coupled only by the pair caps of
  Lemma V2 (when H⁺ is sparse), or by a three-point form when H⁺ also has a circuit.

So the mixed F₇/Q8 case is down to this one core, plus a single copy together with the circuit when P ⊄ S0. Neither
is done here.

## 13. The 11-point F₇+F₇ core: door accounting leaves survivors (notes 757-44, data)

Setting: §12, with K = {012, 034, 056, 135, 178, 246, 379, 5 7 10, 8 9 10} and efx = 135, so two F₇ copies with
centres 0 and 7 share only efx. By §12 the F₇/Q8 obstructions of H⁺ are exactly these two copies. H⁺ may also have
its sparsity circuit, which contains efx; both cases are tested.

**Where links can go.**
- The points 1, 3, 5 of X have K-degree 3, so by Lemma XD they carry no outside edge.
- Every pair inside P1 = {0, 2, 4, 6} or inside P2 = {7, 8, 9, 10} is covered by a K-edge. So H⁺ has no edge on V(K)
  besides K, and an outside edge meeting K is either a *one-door link* (one private point d and two outside points;
  any number per door) or a *two-door link* {v, w, y} with v ∈ P1, w ∈ P2 (at most one per cross pair).
- **Degree caps.** If H⁺ is sparse, Lemma V2 applies to every cross pair: deg v + deg w ≤ 10, or 11 with a shared
  two-door link. In either case, the deletion U = {x, d} with x ∈ X leaves a sub-web of L, which is in Q. Then j ≤ 2
  gives deg d ≤ 8, so each door carries at most 6 one-door links.

**Accounting** (`conjb_mixed_f7f7.py`, CP-SAT, links bundled per door). The outside is one possibly disconnected piece
R of slack s ≥ 0, and C[E] is the extra cost of covering the links whose doors all lie in E. Then
τ(H⁺) = τ(R) + min over door sets D of τ_K(D) + C[complement of D]. That gives the exact formula
a(D) + s + t − 9C ≤ −2 with a(D) = 42 − 9τ_K(D), and the equality (EQ). On top of it the model uses:
- monotonicity and unit steps of C;
- (V) in two forms. The real-door form, R + (links of E), has slack ≥ 0 and carries the forced-door bounds 3 / 6 / 7.
  The leaf form has slack ≥ 1, used only when it adds at most 8 points, so that it is smaller than H⁺. (The Auditor
  pointed out that with several links per door the leaf web can be larger than H⁺.)
- (FP), (P), (MT), and X forced in L;
- sub-webs R + (links of E′) + Γ for Γ ⊆ K − efx. In the sparse case it also uses the Γ that keep efx but miss a
  private edge of each copy;
- deletions of at most two points of K with the exact τ drop. In the sparse case these are all U meeting both copies;
  in the circuit case, only U containing a point of X.

**Result** (`results/conjb_mixed_f7f7.log`): **both models are feasible**, so this core is **not** excluded.
- An earlier version of the script reported "infeasible". That came from a bug: the H⁺ minimum used by the
  deletions was overwritten by a sub-web variable. The in-house Auditor caught it, and the claim was withdrawn
  before merge.
- A surviving profile is in the log.

**Still open in the mixed case:** this core, and a single copy together with the circuit when P ⊄ S0 (§14).

## 14. A single copy plus the circuit with P ⊄ S0: Lemma MX3 (notes 757-44)

Setting: CONJB, H⁺ = L + efx. The case of two copies is §12–§13 (the 11-point core is open). Here H⁺ has exactly one copy, F on P, together
with the sparsity circuit C₀ on S0, and P ⊄ S0. Both contain efx. Every S has e[S] ≤ |S| − 1, the edges inside S0
are exactly C₀ (|S0| − 1 edges), and every point of S0 has circuit-degree ≥ 2 (else deleting it leaves a smaller
violation). The copy has |P| − 2 edges.

**Lemma MX3.** P ∩ S0 = X, H⁺ has no edge inside P ∪ S0 besides F and C₀, F is an F₇ with efx a line avoiding its
centre, and each point of X has H⁺-degree exactly 3: its two F-edges (one is efx) and one circuit edge into
S1 = S0 − X.

*Proof.* Let I = P ∩ S0 ⊇ X, and let e_I be the number of F-edges inside I. The F-edges inside S0 are circuit edges,
so P ∪ S0 spans at least (|P| − 2) + (|S0| − 1) − e_I edges. That is at most |P ∪ S0| − 1 = |P| + |S0| − |I| − 1,
so e_I ≥ |I| − 2. For every copy and every position of efx, the only I with X ⊆ I ⊊ P and e_I ≥ |I| − 2 is I = X
(`conjb_mixed_copycirc.py mx3`). With e_X = 1 = |X| − 2 the count is tight, so there is no further edge in P ∪ S0.
Each x ∈ X has degree ≤ 3 by Lemma XD, and at least (copy-degree) + (circuit-degree) − 1 ≥ (copy-degree) + 1, since
efx is counted in both. So every point of efx has copy-degree 2. Every Q8 edge contains a twin of copy-degree 3, and
every F₇ line through the centre contains the centre (copy-degree 3). So F is an F₇ and efx is 135 or 246, which
are symmetric. Then each x ∈ X has degree exactly 3 and circuit-degree exactly 2. ∎

**Links.** With F = {012, 034, 056, 135, 246} and efx = 135:
- Each x ∈ X carries exactly one outside edge, its circuit edge, whose other two points lie in S1. It is a one-door
  link at x. It cannot contain a point of P − X, because P ∩ S0 = X.
- Every pair inside {0, 2, 4, 6} is covered by an F-edge, and X is saturated. So the doors 0, 2, 4, 6 carry only
  one-door links, at most 6 each by the deletion {x, d} as in §13.
- The outside R (everything except F, with S1 in it) is one possibly disconnected piece in L.

**Accounting** (`conjb_mixed_copycirc.py`, the model of §13 with K = F, all seven points as doors, and X fixed at one
link each): the exact formula a(D) + s + t − 9C ≤ −2 with a(D) = 26 − 9τ_F(D), plus sub-webs of L and deletions
through an X point. No Lemma V2 is available here, because a pair meeting both obstructions needs a point of S1.
**The model is feasible** (`results/conjb_mixed_copycirc.log`), so this case is **not** excluded either.

What §14 does give is the structure: in this case the copy is an F₇ with efx off its centre, it meets the circuit
exactly in X, and X is saturated. The circuit side S1 is tight: S0 spans efx, the three X links and e[S1] edges, so e[S1] = |S1| − 2. The
three X links are its only connection to X.

## 15. Hard triples, and the 11-point core split into blocks (notes 757-45, data)

**Hard-triple census** (idea seat's HT-1, HT-2, HT-4; `conjb_ht_census.py`, logs `results/conjb_ht_census_*.log`).
Setting: the Q8-free slack-2 classes of the near-tight list, at 15 and 17 points.
- A *pair* is two points not inside an edge that meet some minimum transversal. A triple of distinct pairs is *hard*
  when no minimum transversal meets all three. S is the set of the six (or fewer) points involved.
- **Shapes** (`shapes`). At 17 points there are 15,438 hard triples:
  - "prism" B: two disjoint edges, and every pair meets both of them. 10,202 triples.
  - "F₇ minus a line" A: an edge meeting each pair, plus a centre outside S whose lines join each point of that edge
    to a non-partner. 3,832 triples.
  - other triples with an edge meeting all three pairs: 1,320.
  - no such edge: 36.
  - |S| < 6: 48.

  At 15 points the counts are 90 / 32 / 32. No hard triple contains two pairs without a common minimum transversal.
- **Dense sets** (`dense`). Write f(Y) = e[Y] − |Y|; sparsity says f ≤ −2. Every hard triple lies in a set Y with
  **f(Y) ≥ −3 and |Y| ≤ 10**. For A and B this is usually S plus one point carrying 4 edges, i.e. (7, 4).
- **Band test** (`band`). Two hard triples sharing two pairs always lie in one common dense set: f(Y ∩ Y′) = f(Y ∪ Y′),
  equal to −3 (1,648 cases) or −2 (76). So do the longest chains found (length up to 4).
  - The idea seat's "band" argument needed the intersections at ≤ −4 and the unions to grow, so it is **dead as
    stated**.
  - What remains is an observation, not a lemma: runs of hard triples share one set of at most 10 points with f ≥ −3.
    The F₇ t = 6 pattern needs six hard triples on six pairs, which is 12 points if the pairs are disjoint. Up to 17
    points the data never shows more than four hard triples on six pairs (R-2).

**The 11-point core with blocks split off** (`conjb_mixed_f7f7.py ... blocks`, sparse case only; idea seat).
- By (S1) every non-block piece has slack ≥ 1, so the outside is (14-point blocks) + a part N of slack s.
- K is a tight set of H⁺. So for any set W of b′ blocks, the links lying inside K ∪ W number at most
  Σ(|B| − e[B]) = 2b′, where a link lies inside when all its outside points are in W. That includes one-door links
  whose two outside points sit in two different blocks.
- Links with every outside point in blocks therefore cost nothing. Assign each one to a block holding one of its
  outside points, at most 2 per block; Hall's condition is exactly the count above (as in Lemma K2). Then Fact P
  gives each block a minimum transversal through the assigned points.
- So with N empty (s = 0), every C vanishes. For s ≥ 1 the model lets C count only links meeting N. That is
  a relaxation, since a link with one outside point in a block and one in N is treated loosely; the Auditor notes a
  per-piece model must handle such links explicitly.
- Added bound, from deleting one representative point per link from N: 9c ≤ s + 6|A| − e(A), with e(A) ≥ |A|/3.
- **Result** (`results/conjb_mixed_f7f7_blocks.log`): every s = 0 profile dies. By hand: all C vanish, and
  D = ∅ gives a(∅) + t = 42 − 9τ(K) + t = 6 + t > −2, since τ(K) = 4. But the model stays feasible. The
  profile logged has s = 4. The core stays open. A per-piece model with realisation on actual slack-1/2 pieces would be
  the next step.

## 16. Copy + circuit with no slack outside: Lemma B0 (notes 757-46)

Setting: §14 (Lemma MX3). One F₇ copy F on P, efx = 135 = X, the circuit C₀ on S0 with P ∩ S0 = X, S1 = S0 − X,
and the outside R (all points but P) has slack s. This section kills **s = 0**.

**Lemma B0.** In the setting of §14, s ≥ 1.

*Proof.* Suppose s = 0. By (S1) every non-block piece has slack ≥ 1, so R is a disjoint union of 14-point blocks
(12 edges each, no edges between them).

1. *S1 lies in one block B.* The three X links x a b (x ∈ X, a, b ∈ S1) use three different pairs of S1, since two
   edges share at most one point, so |S1| ≥ 3. S1 is tight: e[S1] = |S1| − 2 (§14). L is sparse, so a part of S1 in
   one block with k ≥ 2 points spans at most k − 2 edges, and a single point spans none. If S1 met two or more blocks,
   e[S1] ≤ |S1| − 3. So S1 ⊆ B for one block B.
2. *Counting links.* Every link is a one-door link (§14). For a set W of blocks, let λ(W) be the number of links with
   both outside points in W. The set P ∪ W spans the 5 edges of F, 12|W| block edges and those λ(W) links. In H⁺ every
   set has e ≤ |S| − 1, so λ(W) ≤ (7 + 14|W| − 1) − 5 − 12|W| = 2|W| + 1. Equality needs a set with e = |S| − 1, and
   every such set contains S0: if e[T] = |T| − 1, then T contains efx (L is sparse), and supermodularity of e gives
   e[T ∩ S0] − |T ∩ S0| ≥ −1, so T ∩ S0 is a violating set inside the circuit, hence T ∩ S0 = S0. So
   λ(W) ≤ 2|W| + [B ∈ W].
3. *Hall.* Give B capacity 3 and every other block capacity 2. Assign each link to a block holding one of its outside
   points. For any set Λ of links, let W(Λ) be the blocks meeting their outside points; all of Λ lies inside
   P ∪ W(Λ), so |Λ| ≤ λ(W(Λ)) ≤ capacity of W(Λ). By Hall's theorem (with capacities) the assignment exists.
4. *The block B is full.* The three X links have both outside points in S1 ⊆ B, so they must go to B. That uses its
   capacity, so B gets exactly those three links, each a *pair demand* (the transversal must meet {a, b}).
   Every other block gets at most two demands, each a point or a pair.
5. *Every demand is met at no cost.* `conjb_block_demands.py` (log `results/conjb_block_demands.log`) checks all ten
   blocks: no set of two demands is hard (this is Fact P), and no set of three pair demands is hard (hard 3-sets
   exist only of types point-point-point, pair-point-point and pair-pair-point). So each block has a minimum
   transversal meeting its assigned demands, whatever the door set D, and C[E] = 0 for every E.
6. Take D = ∅ in the exact formula of §14: a(∅) + s + t − 9C = (26 − 27) + 0 + t = t − 1 ≥ 2 > −2, since t ≥ 3
   (the X links). This contradicts a(D) + s + t − 9C[complement of D] ≤ −2. ∎

The proof uses the same list of ten blocks as Lemma K2 and Fact P (Ma–Tang plus Salavatov's nine types).

**Check in the model** (`conjb_mixed_copycirc.py L del2 blocks0`, log `results/conjb_mixed_copycirc_blocks0.log`):
with C = 0 imposed at s = 0, the s = 0 model is infeasible, as the hand proof says. With s free the model is still
feasible, now at s = 1 (all seven doors with one link each). So the copy + circuit case is **reduced to s ≥ 1**, and
the next step there is the per-piece split of §15 (blocks plus one non-block piece N of slack s ≥ 1).

## 17. Peeling off blocks (notes 757-46)

Setting: §14 and §16 (one F₇ copy plus the circuit, P ∩ S0 = X). The outside R splits into 14-point blocks and
non-block pieces, of total slack s ≥ 1 (Lemma B0). Call a link *straddling* if one of its outside points lies in a
block and another in a non-block piece.

**Lemma BP.** If no link straddles, R has no blocks.

*Proof.* Let 𝒲 be the set of blocks, b = |𝒲|, and let l_B be the number of links meeting a block. Write H⁻ = H⁺ − 𝒲
and L⁻ = L − 𝒲 (all block points deleted).
1. τ(H⁺) = τ(H⁻) + 6b. "≥": a transversal of H⁺ has at least 6 points in each block, and its other points cover H⁻.
   "≤": take a minimum transversal T′ of H⁻. The edges it misses are block edges and links into blocks whose points
   outside the blocks are not in T′. Every link meeting a block has all its outside points in blocks (nothing
   straddles). Pre-assign the X links to B when S1 lies in a block B (their outside points are in S1). By the count of
   §16 step 2, a set Λ of the other links with blocks W(Λ) satisfies |Λ| ≤ 2|W(Λ) − {B}|: if B ∈ W(Λ), then Λ and the
   three X links lie inside P ∪ W(Λ), so |Λ| + 3 ≤ 2|W(Λ)| + 1. Hall then gives B only (some of) the X links, which
   are pair demands, and every other block at most two demands. By `conjb_block_demands.py` each block has a minimum
   transversal meeting its demands, so 6 points per block suffice.
2. Slack. s(H⁻) = s(H⁺) − 3·14b − (12b + l_B) + 9·6b = −2 − l_B. Let δ = τ(H⁻) − τ(L⁻) ∈ {0, 1}. Then
   s(L⁻) = s(H⁻) − 1 + 9δ = −3 − l_B + 9δ.
3. L⁻ is a member of Q with fewer points than H. If δ = 0 its slack is negative, against (S1). So δ = 1: no minimum
   transversal of L⁻ meets efx, i.e. e, f, x are three forced points of L⁻, and (S2) gives s(L⁻) ≥ 6. Hence
   l_B = 0: no edge joins a block to the rest of L. L is connected (it is a connected member, (S3)), so b = 0. ∎

Remarks.
- Lemma BP gives a second proof of Lemma B0: at s = 0 everything outside is blocks, so nothing can straddle, and
  R ≠ ∅ (it contains S1).
- The same argument peels any block whose links can always be absorbed. In particular every block meeting a link
  carries at least 3 links: if a block W carried one or two links, then for any minimum transversal of H⁺ − W the
  missed links give W at most two demands, which Fact P meets with 6 points, so τ(H⁺) = τ(H⁺ − W) + 6. Steps 2–3
  with the single block W then give s(L − W) = 6 − (links at W) < 6 with e, f, x forced, against (S2).
- So at s ≥ 1, either R is made of non-block pieces only (at most s of them, slack ≥ 1 each), or some link straddles.

**Data: per-piece bounds alone do not reach s ≥ 1** (`conjb_mixed_copycirc.py L del2 blocks0 pieces [s=N]`, log
`results/conjb_mixed_copycirc_pieces.log`). The `pieces` flag charges block-only links nothing and bounds the rest
by deleting one representative point per link from the non-block part N: 9c ≤ s + 6|A| − e_N(A), with
e_N(A) ≥ |A|/3 when s ≤ 2. The model stays feasible at s = 1, 2 and 3 (for example s = 1, one link per door,
c(all) = 1). These bounds do not see the shape of N. The next step is to use the shape of actual slack-1 and
slack-2 pieces, or a deletion inside N that keeps the forced triple.

## 18. Copy + circuit at s = 1, 2 with one outside piece: realisation test (notes 757-47, data)

Setting: §14, with the outside a single connected non-block piece N of slack s (by Lemma BP this is the case with
no straddling link and one piece). Every link d a b then has a, b ∈ N, so it is a pair demand on N.
`conjb_copycirc_realise.py` uses only exact facts: the H⁺ formula min_D τ_F(D) + c(E) = (28 + s + t)/9, the L
formula min_D τ_{F−efx}(D) + c(E) = (19 + s + t)/9 (s(L) = 6), the condition that 1, 3, 5 are forced in L, the leaf
form of (V), linearity (distinct pairs), and X saturated (one link at each of 1, 3, 5). Divisibility fixes the
smallest t: t = 7 at s = 1 and t = 6 at s = 2.
- **Bounds alone** (any piece): at s = 1, t = 7, 22 of the 35 ways to place the 4 extra links on doors 0, 2, 4, 6
  are impossible. At s = 2, t = 6, 3 of 20 are.
- **On actual pieces** (`results/conjb_copycirc_realise_10.log`): no realisation on any connected Q8-free slack-1
  class (6 classes) or slack-2 class (73 classes) with at most 10 points.
- Not covered: pieces with 11 or more points (the search took about 80 s per door pattern at 10 points; 12 points
  did not finish in 2 h), larger t (16 at s = 1, 15 at s = 2), several pieces, and straddling links. This is
  evidence only.

## 19. Peeling off blocks in the sparse F₇+F₇ core (notes 757-48)

Setting: §13 and §15, the 11-point core K = two F₇ copies sharing efx = 135, **sparse case** (H⁺ has no sparsity
circuit, so e[S] ≤ |S| − 2 for every S of H⁺). The outside R splits into 14-point blocks and non-block pieces.
Links are one-door links (at a door of P1 or P2) or two-door links {v, w, y} (v ∈ P1, w ∈ P2, y outside); X carries
no outside edge (Lemma XD). A link *straddles* if it has outside points in a block and in a non-block piece.

**Lemma BP2.** In the sparse F₇+F₇ core, if no link straddles, R has no blocks. Every block meeting a link carries at
least 3 links in any case.

*Proof.* This is Lemma BP (§17) with a simpler count. For a set W of blocks, K ∪ W spans 9 + 12|W| + λ(W) edges on
11 + 14|W| points, where λ(W) counts the links (of either kind) with every outside point in W; sparsity gives
λ(W) ≤ 2|W| (§15). Delete all blocks, H⁻ = H⁺ − 𝒲, L⁻ = L − 𝒲.
1. τ(H⁺) = τ(H⁻) + 6b. "≥" as in §17. "≤": for a minimum transversal T′ of H⁻, the missed links have all outside
   points in blocks (nothing straddles), Hall with capacity 2 holds by the count, and each block gets at most two
   demands (a point for a two-door link or for a one-door link split over two blocks, otherwise a point or a pair),
   which Fact P meets with 6 points.
2. s(H⁻) = −2 − l_B and s(L⁻) = −3 − l_B + 9δ with δ = τ(H⁻) − τ(L⁻) ∈ {0, 1}, exactly as in §17: the change
   in slack uses only the deleted blocks and links, −42b − (12b + l_B) + 9·6b.
3. δ = 0 contradicts (S1). δ = 1 makes e, f, x forced in L⁻, so s(L⁻) ≥ 6 by (S2), hence l_B = 0, and L is connected
   (S3), so b = 0.
For a single block W with one or two links, step 1 holds for W alone (at most two demands, Fact P), and steps 2–3
give s(L − W) = 6 − (links at W) < 6 with e, f, x forced, against (S2). ∎

Consequence: §15 already showed that s = 0 dies (all C vanish). Lemma BP2 says more: at s ≥ 1, unless some link
straddles, the outside of a sparse F₇+F₇ core is a union of non-block pieces (at most s of them). The circuit case
of the core is not covered: there the count is λ(W) ≤ 2|W| + 1, and a block could receive three demands of a hard
type.

## 20. One outside piece must be large (notes 757-49)

Idea seat (lever (b), on call 2026-12-02): count the links against the sparsity of K ∪ N. Here it is made exact
and combined with the Henning–Yeo bound.

Setting: the outside R is a single connected non-block piece N with n points, e edges and slack s ≥ 1, and t
links (no blocks). Two cases:
- **copy + circuit** (§14): P ∪ N spans 5 + e + t edges on 7 + n points, and every set of H⁺ has at most |S| − 1
  edges, so **t ≤ n − e + 1**. Divisibility (§18) gives t ≡ 8 − s (mod 9), so t ≥ 7, 6, 5, 4 for s = 1, 2, 3, 4.
- **sparse F₇+F₇ core** (§13): K ∪ N spans 9 + e + t edges on 11 + n points with at most |S| − 2, so **t ≤ n − e**.
  Divisibility (s(H⁺) = −2) gives t + s ≡ 1 (mod 9), so t ≥ 9, 8, 7, 6 for s = 1, 2, 3, 4 (t = 0 is impossible: L is connected and K ≠ L).

**Lemma SZ.** In these cases n ≥ (19k − 17s)/4, where k = t − 1 (copy + circuit) or k = t (sparse core).

*Proof.* N is a connected member of Q. If n = 3 it is one edge, with n − e = 2 < k. Otherwise N has no isolated
edge, and the Henning–Yeo Theorem 6 (`Lab/HenningYeo`, Lean) gives 17τ(N) ≤ 4n + 4e. With 9τ(N) = 3n + e − s this is
17(3n + e − s) ≤ 36n + 36e, i.e. 15n − 17s ≤ 19e. The link count gives e ≤ n − k. So 15n − 17s ≤ 19n − 19k. ∎

Smallest t:

| case | s = 1 | s = 2 | s = 3 | s = 4 |
|---|---|---|---|---|
| copy + circuit (k = t − 1) | n ≥ 25 | n ≥ 16 | n ≥ 7 | no bound |
| sparse F₇+F₇ core (k = t) | n ≥ 39 | n ≥ 30 | n ≥ 21 | n ≥ 12 |

Larger t (adding 9) raises every bound by 19·9/4 ≈ 43 points.

Consequences.
- The realisation test of §18 (pieces up to 10 points, s = 1, 2) was **vacuous by this count**: no piece that small
  can carry enough links. Its "no realisation" result is still correct, but it adds nothing beyond Lemma SZ.
- With one piece and no blocks, the s = 1 and s = 2 cases need large pieces (at least 16 to 39 points). Pieces that
  large are exactly what A′ is about, so Lemma SZ moves these cases into the same size range as the atom case.
- With blocks, by Lemma BP/BP2 some link must straddle, and the count becomes t ≤ 2b + n − e + [copy + circuit],
  with b the number of blocks. The idea seat also suggested sending straddlers to N as point demands. That bounds the
  *cost* (as the `pieces` flag of §17 does), but it does not let the blocks be deleted: after deleting a block, a
  straddler may still need a point inside it.
