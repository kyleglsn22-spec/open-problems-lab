# Erdős #757: an attempt at 6/11 through I11 on sparse graphs

**Status: parked (Dec 5, 2026). Notes only. Nothing here is claimed as proved beyond what each section says.**

## Background

Amin Ouahchi proved the 8/15 lower bound first, in a preprint dated Dec 1, 2026, with a Lean proof registered on
Palomar as PALOMAR-2026-12-05-000021. His inequality is

    15τ ≤ 3n + 4m + 2c

for linear F7-free 3-graphs, where c is the number of components. His paper also proposes
11τ ≤ 3n + 2m + c, which would give 6/11. We have not checked his Lean proof.

This folder records our attempt at 6/11 by a different target: inequality I11,

    11τ ≤ 3n + 2m,

on **class C**. C is the class of linear, F7-free 3-graphs with e(S) ≤ |S| − 2 for every vertex set S.

- I11 on C is "Conjecture I11" of `hturcotte1/Erdos-757`. In our notes it is Conjecture B.
- Our own code verifies it for n ≤ 30 (claims 757-13 and 757-14; see `../../cell25/README.md`).
- Every (4,5)-set hypergraph lies in C, so I11 for all n gives a Sidon subset of size at least (6N + 4)/11.

Parts of this work came from an outside AI review (credit: external AI review (Gemini)). We checked every point
marked as checked below.

## 1. Data on Ouahchi's 6/11 proposal (general class, with the c term)

Script: `scripts/cells11.sh`.

- It holds on every connected linear F7-free 3-graph with at most 12 vertices.
- Connected members with slack 3n + 2m + c − 11τ at most 1 are:
  - the single edge (slack 1);
  - F7 minus a line, (7,6,3), slack 1;
  - X9₁ and X9₂ (slack 0);
  - five (10,7,4) graphs and 49 (11,11,5) graphs (slack 1);
  - two (12,15,6) graphs (slack 1).
- The 13-vertex circulant {i, i+1, i+3} mod 13 is tight. It is 3-regular.

In the general class the 3-regular case alone would need τ ≤ (5n + 1)/11. That is beyond the published 8n/17
(Henning–Yeo) and Ouahchi's 7n/15.

## 2. Ouahchi's method at the 6/11 weights

**With the c term**, φ = 3n + 2m + c − 11τ, on the general class:
- Lemma 1 gives (a) φ ≥ 4, (b) φ ≥ 6, (c) φ ≥ 1.
- The vertex-deletion count only bounds degrees by 6.
- The gadget swap of a light component C gives φ(H′) ≤ φ(H) − φ(C) + 1, which fails when C is tight.
- In the weight family A = 3, B = 2C, the single edge and the five (10,7,4) graphs pin the optimum at 8/15.

**Without the c term, on class C** (checked by hand), φ = 3n + 2m − 11τ:
- Deleting a degree-d vertex that lies in a τ-set gives Σφ(C_j) = φ(H) + 8 − 3i − 2d. So a minimal counterexample
  has Δ ≤ 3 and φ(H) ∈ {−2, −1}.
- Gadget swaps are exact.
- Adding an edge with one new vertex keeps C.
- Lemma 1 becomes (a) φ ≥ 5, (b) φ ≥ 6, (c) φ ≥ 1.
- The analogue of Lemma 3 gives φ(H) ≥ φ(C) + φ(H₂) + 2.
- At a degree-3 vertex no vertex becomes isolated, and Σφ ∈ {0, 1}.
- Gemini also gives a proof that Lemma 4(b) keeps sparsity. It reads correctly but is not audited.

## 3. The one-piece case (k = 1)

At a degree-3 vertex u with edges e_r = {u, a_r, b_r}, suppose K = H − u is connected. Then:
- φ(K) ∈ {0, 1} and τ(K) = τ(H) − 1.
- Hull bounds: e_K(S) ≤ |S| − 3 when S contains two of the pairs P_r = {a_r, b_r}, and e_K(S) ≤ |S| − 4 when it
  contains all three.
- No τ-set of K meets all three pairs.
- Every two pairs are met by a common τ-set. This follows from edge-criticality, since τ(H − e_k) = τ(K).

Ouahchi's c term is exactly what rules this case out in his setting. Without it:

- **Barrier (Gemini; checked).** Take a potential An + Bm + Cc − Pτ under which deleting a non-separating degree-3
  vertex loses (A + 3B ≥ P), and which is valid on the hypertree family (3k, (3k − 1)/2, k). Its bound is at most
  8/15. So no local weighting kills k = 1 above 8/15.
- **The deficiency strengthening is false.** We tried φ ≥ α(n − m − 2) for connected members of C. The five (10,7,4)
  graphs have φ = 0 and n − m = 3, so it fails for every α > 0.
- **Infinitely many tight graphs (Gemini; checked for r ≤ 3).** The chain M_r has (n, m, τ) = (3 + 11r, 1 + 11r,
  1 + 5r) and is built from Q8 copies, a 6-cycle, crossing edges and a tripod.
  - `scripts/mr.py` checks r = 1, 2, 3: linear, F7-free, sparse (exact min-cut test) and I11-tight.
  - M_2 and M_3 violate 9τ ≤ 3n + m. This is expected: Conjecture A needs Q8-freeness.
- **No exchange shortcut** (`scripts/mrk1.py`). Take a degree-3 vertex of M_1 or M_2 whose removal leaves one piece.
  There the triple is blocked and pairwise met, the hull bounds hold, and φ(K) = 2. So no Helly or exchange property
  that uses only C and the hull bounds can work. A proof must use φ(K) ≤ 1.
- **Data** (`scripts/cellsK.sh`, `scripts/pairs.py`, `scripts/chain.py`; lists in `data/`):
  - Cells with φ ∈ {0, 1}, Δ ≤ 3 and n − m ≥ 4 up to 20 points are empty, except (15,11,6) and (17,13,7).
    (20,14,8) and (21,13,8) were not finished.
  - (15,11,6) has 46 blocked, pairwise-met triples satisfying the two-pair hull bounds. Every one makes H non-sparse
    and not F7-free.
  - (17,13,7) has none.
  - Growing the (15,11,6) graphs by the chain step gives 24 graphs at (26,22,11), and none of them has such a triple.
  - Independently, I11 holds for n ≤ 30, so no k = 1 configuration exists with n(K) ≤ 29.

## 4. What is left

1. **The k = 1 case.** The only remaining route we see is a Henning–Yeo style classification of all members of C with
   φ ≤ 1, as an exceptional family inside the induction. The idea seat suggests a narrower conjecture: when
   φ(K) ≤ 1, a blocked triple forces a set S ⊇ P_1 ∪ P_2 ∪ P_3 with e(S) = |S| − 3. Both are open.
2. **The k = 2 case.** Ouahchi's exclusion of his Types I and II uses the property (⋆), "every degree-3 vertex
   separates", at other vertices. That property fails here. His Cases 7.1 and 8.B can also leave C.

## Files

- `scripts/hg.py`: τ, linearity and F7 tests.
- `scripts/tf.c`: τ filter for nauty bipartite output.
- `scripts/sp.py`: exact sparsity test by min cut.
- `scripts/cells11.sh` and `scripts/post11.py`: near-tight lists for the c-term inequality.
- `scripts/gen.sh` and `scripts/ratio.py`: the deficiency-strengthening test.
- `scripts/mr.py`: the M_r chain.
- `scripts/mrk1.py`: k = 1 configurations in M_r.
- `scripts/cellsK.sh`, `scripts/pairs.py`, `scripts/pairslib.py`, `scripts/whylib.py`, `scripts/chain.py`: the
  k = 1 data.
- `data/K_15_11.txt` and `data/K_17_13.txt`: Δ ≤ 3 candidates for those cells, before the sparsity filter.
