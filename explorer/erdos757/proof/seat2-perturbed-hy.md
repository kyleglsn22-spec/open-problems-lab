# Erdős #757: can the Henning–Yeo proof be pushed past 9/17? (proof note, burst seat 2, 2026-11-29)

Status: **notes only, no new bound.** This records a Lean-assisted test of the most direct route to a lower bound
above 9/17 (task T5 of `../IDEAS.md`), what survives, and an obstruction that any repair has to get around.
Paper arguments here have not been audited.

Notation as in `../IDEAS.md`: a (4,5)-set gives a linear, F₇-free 3-uniform hypergraph `H` (points, three-term
progressions) with `n` vertices, `m` edges, `h` isolated edges, and `τ` = transversal number. Henning–Yeo
Theorem 6 (`Lab/HenningYeo/Theorem6.lean`): `17τ ≤ 4n + 4m + h`. With `m ≤ n − 2` this gives 9/17.

## 1. The route: perturb the weight

Any valid inequality `17000·τ ≤ A·n + B·m + C·h` with `A + B < 8000` (and `h` handled per component) gives
`c ≥ 1 − (A + B)/17000 > 9/17` for (4,5)-sets, because every component of a real set has `m ≤ n − 2`.
Write `A = 4000 + α`, `B = 4000 − β`. Beating 9/17 needs **α < β**. Three constraints are forced:

* `C = 17000 − 3A − B` (an isolated edge `E₃` stays tight);
* `10A + 7B ≥ 68000`, i.e. `10α ≥ 7β` (the tight graphs `H₁₀`, `H₁₀'` are real 10-point sets: the census seat
  realised all 30 members of the family, so they must keep slack ≥ 0);
* the strict part (graphs with a degree-1 vertex and no exceptional vertex) needs slack
  `S = 17000 − A − 3B = 1000 + 3β − α`, because Claim 6 deletes a vertex of degree 3 and needs exactly that much.

## 2. The Lean experiment

`perturbed-hy/mkcopy.sh A B C S` copies `Lab/HenningYeo` to a scratch `Lab/HYd`, replaces the weight
`4n + 4m + h` by `A n + B m + C h`, `17` by `17000`, and the strict inequality by `+ S ≤`. `perturbed-hy/fixes.py`
applies two edits that are valid for every weight (after Claim 4 the minimal counterexample is not Good, so
Claims 5 and 7.6 only need *good* deletions; the original used *favorable* ones because they had room).
`perturbed-hy/sorryloop.py` then builds `Lab.HYd.Theorem6` and replaces each failing `omega` by `sorry`, logging it.
So every step not listed below is re-checked by Lean with the new weight. (Lab/HYd is scratch, not committed.)

| Weight (A, B, C, S) | Failing steps |
| --- | --- |
| (4007, 3990, 989, 1023), direction (7, −10) | 9 steps: Claims 4.1, 4.3, 4.6 (twice), 5, 7.x, 7.6, 11.1, 13 (`perturbed-hy/failures-4007-3990.txt`) |
| **(4009, 3990, 983, 1021)**, direction (9, −10), with `fixes.py` | **4 steps**: Claim 4.6 `Hr` and `Hs`, Claim 11.1, Claim 13 (`perturbed-hy/failures-4009-3990.txt`) |

The second weight would give `c ≥ 9001/17000`. A brute-force check of the perturbed statement (both parts) on
small connected linear F₇-free 3-graphs (`perturbed-hy/strict_check.py`, a symmetry-reduced enumeration up to
9 vertices, not certified complete) found no counterexample.

What each remaining failure is:

1. **Claim 4.6, `Hs`** (end of Claim 4): only loose counting. Lean bounds `h(Hs) ≤ 4c − 11`; the paper's
   `h(Hs) ≤ 2(c − 3)` makes the arithmetic pass for every `c ≥ 3` (needs the paper's argument formalised).
2. **Claims 11.1 and 13** fail only in the sub-case where the deletion leaves exactly one isolated edge. Both are
   in the 3-regular part of the proof. Real sets never contain a 3-regular sub-hypergraph (every `k` points carry
   at most `k − 2` progressions), so one can run the induction in the class
   *K = linear, F₇-free, no 3-regular sub-hypergraph*: Claim 10 (the minimal counterexample is 3-regular) is then
   already a contradiction, and Claims 11–15 are not needed. Closure of K under the edge additions: Claim 7.6
   (`Hf + S₀`, `Hf + S₀'`) is automatic, because the vertices of `S₀` have degree 1 in `Hf`, so degree 2 after
   the addition. In Claim 4, if `H₃ = (H − {v₁, v₂}) + S₀` contains a 3-regular sub-hypergraph `Q` (which must
   use `S₀`), delete a vertex `s₀ ∈ S₀`: its degree in `H₃` is ≥ 3, the non-`Q` edges at `s₀` create at most
   `deg − 3` isolated edges, and the drop `4A + 5B ≥ 2·17000 + S` passes (`35986 ≥ 35021`).
3. **Claim 4.6, `Hr`** (deg `r` = 3, `h(Hr)` = 1): a real obstruction, see §3.

## 3. The obstruction: an H₁₀ hanging off the leaf

In the failing case of Claim 4.6 one line of the F₇ copy has all three vertices of degree 2. In the sub-case
where `S₀` is that line and `|S| = 3`, the edges around the leaf `x` form exactly an `H₁₀` (with `x₁ = x`,
`x₂ = v₁`, `x₃ = v₂`) attached to the rest of `H` only through the three vertices `b₁, b₂, b₃` of its line `M'`,
each of which has degree ≥ 3 in `H` (otherwise the rest has a leaf and the strict part applies). Call this a
**pendant H₁₀**. Its seven inner vertices `x, v₁, v₂, a₁, a₂, a₃, r` need exactly 3 transversal vertices and no
choice of 3 helps outside, so

  `τ(H) = 3 + τ(H')`, with `H'` = `H` minus the 7 inner vertices (`H'` still contains the edge `M'`).

This is exact, so no better deletion exists. The strict slack of `H` is the slack of `H'` plus
`7A + 6B − 51000` (old weight: `52 − 51 = 1`, exactly tight).

**Incompatibility.** Take any vertex-degree weight `W = Σ_v ω(deg v) + C·h` with
`ω(d) = 4 + 4d/3 + γ_d` (old units, `γ` small; the linear `(α, β)` weights are the case `γ_d = α − βd/3`), a
strict tier `s` for leaf graphs and, if wanted, a tier `t` for all non-exceptional graphs. Write
`Δ₂ = γ₂ − γ₁`, `Δ₃ = γ₃ − γ₂`. Then

* Claim 6 with `H − x` connected and all six neighbours of `x` of degree 2 needs `s ≥ t + 1 − γ₃ − 6Δ₂`;
  with only `y` of degree 2 it needs `s ≥ t + 1 − γ₃ − Δ₂ − 5Δ₃`;
* the pendant `H₁₀` with `H'` leafless needs `s ≤ t + 1 + γ₁ + 4γ₂ + 2γ₃ + 3Δ₃`;
* `H₁₀` itself needs `γ₁ + 7γ₂ + 2γ₃ ≥ 0`.

Derivations (old units: Good is `17τ ≤ W`, the strict tier is `17τ + s ≤ W`, the tier `t` is `17τ + t ≤ W`;
`ω(d) − ω(d−1) = 4/3 + Δ_d`). Each is the slack bookkeeping of one configuration, in the sub-case where no
isolated edge is created:

* (I) `H` has tier `t` and `x` of degree 3; `H − x` has the leaf `y`, so it has the strict tier, and
  `τ(H) ≤ 1 + τ(H − x)`. The weight drop is `ω(3) + 6(ω(2) − ω(1)) = 8 + γ₃ + 8 + 6Δ₂`. The deletion works iff
  `17 + t ≤ drop + s`, i.e. `s ≥ t + 1 − γ₃ − 6Δ₂`.
* (II) Same, with `y` of degree 2 and the other five neighbours of degree 3: drop
  `ω(3) + (ω(2) − ω(1)) + 5(ω(3) − ω(2)) = 16 + γ₃ + Δ₂ + 5Δ₃`, so `s ≥ t + 1 − γ₃ − Δ₂ − 5Δ₃`.
* (III) `H` = `H'` plus a pendant `H₁₀`, with `H'` leafless (so it only has tier `t`, and may be tight there) and
  `b₁, b₂, b₃` of degree 3 in `H`. `H` has the leaf `x`, so it needs `s`. Since `τ(H) = 3 + τ(H')` exactly, this
  holds for all such `H'` iff `W(H) − W(H') ≥ 51 + s − t`. The inner degrees are 1, 2, 2, 2, 2, 3, 3 (sum 15, six
  edges removed) and each `b_i` drops from 3 to 2, so `W(H) − W(H') = 7·4 + (4/3)·15 + γ₁ + 4γ₂ + 2γ₃ + 3(4/3 + Δ₃)
  = 52 + γ₁ + 4γ₂ + 2γ₃ + 3Δ₃`, which gives the stated bound.
* (IV) `H₁₀` has degrees 1, seven 2's, two 3's, so `W(H₁₀) = 68 + γ₁ + 7γ₂ + 2γ₃ ≥ 17·4`.

These are paper computations matching the Lean steps they model (Claim 6 is `claim6` in `Lab/HenningYeo/Claim5.lean`; the pendant is the
`Hr` failure at `Claim46.lean:318` of the scratch copy); they have not been separately formalised.

The first and third give `5γ₁ − 7γ₂ − 6γ₃ ≤ 0`, the second and third give `3γ₂ ≤ 11γ₃`, and with the `H₁₀`
condition these force `γ₃ ≥ 0`. For the linear `(α, β)` weights `γ₃ = α − β`, and beating 9/17 needs `α < β`, i.e. `γ₃ < 0`.
The tier `t` cancels, so adding tiers does not help.

So: **no linear `(α, β)` reweighting of the Henning–Yeo argument, and no vertex-degree reweighting with
`γ₃ < 0`, can beat 9/17 as long as Claim 6 is the only tool in its case.** (Whether every degree weight that beats
9/17 must have `γ₃ < 0` is not shown here.) A proof above 9/17 needs a new argument in Claim 6's situation (`x` of degree 3 next to a
vertex of degree 2, `H − x` connected) that exploits extra structure when the leaf side is small and tight, or a
potential that sees more than degrees (for example, counts of pendant `H₁₀`'s). This is a statement about the
proof method, not a counterexample: in every combined configuration I tried, a different deletion was better
(for example, an `H₁₀` whose leaf is joined to a degree-3 vertex `z` has the deletion `{r, x, a₁}` with
`(Δn, Δm) = (7, 7)`, slack 5 in old units). Every other tight spot met in this pass was short by the same
18/17000 and had such a better deletion; the pendant is the one place where `τ` is exact.

## 4. What this suggests next

* The extremal structures for Henning–Yeo are built from `E₃` and `H₁₀`, both realisable. Any improvement must
  come from the way `H₁₀`'s are glued, which is exactly where Claim 6 is weak. A Claim 6 replacement that, when
  `H − x` is connected, looks one step further (does `H − x` contain a pendant `H₁₀` at a neighbour of `x`?) is
  the concrete thing to try.
* Outside work (seat 5's literature pass) reports Conjecture B checked by computer on the abstract sparse class
  for `n ≤ 27`. A proof of B would also have to get past this obstruction, since B is tight on `H₁₀`.

## 5. A first repair attempt: take pendant leaves out of the strict tier (partial)

Idea: since the pendant `H₁₀` is exactly tight, do not ask for strict slack on graphs whose only leaves sit in a
pendant `H₁₀` (treat them like exceptional vertices). The cost moves to Claim 6: when deleting `x` leaves a leaf `y`
that is the leaf of a pendant `H₁₀` in `H − x`, the strict tier is no longer available and another deletion is needed.

* If the pendant is attached through a line `f` and two vertices `r, c` cover the gadget minus `f` and the leaf
  edge, then `X = {r, c, y}` gives `(Δn, Δm) = (7, 7)`, drop `55993 ≥ 51000 + S`. The case where the pendant
  hangs off the deleted line is handled by a 4-set, `(Δn, Δm) = (10, 8)`, drop 72010.
* `perturbed-hy/h10check.py`: over the 30 gadgets and every possible attaching line (120 pairs), the 2-cover exists
  in 96 cases. The other **24 all have `f` a centre line** of the F₇ copy (a line through the vertex of degree 3).
* `perturbed-hy/center_attach.py`: for those 24, the best deletion inside the gadget plus `x`
  (any `X` of up to 5 vertices) has drop `−18`, the same 18/17000 shortfall as before (old weights: exactly 0).

So the repair fails exactly for `H₁₀`'s that hang off a centre line. Whether such a configuration really occurs in
a minimal counterexample, and whether the global inequality fails there, is open: small gluings tried by hand
(two gadgets sharing the centre line, with and without extra edges at the leaves) have large slack (≥ 30012).
The census seat realised all 24 in their smallest form (gadget, leaf edge `{7, x, w}`, two more edges at `x`, one
outside edge at each vertex of `f`, all outside points new: 22 points, 13 progressions; `census/glue_h10.py`), so
they cannot be excluded on realisability grounds. Any fix has to look outside the gadget, which is the case for a potential that counts pendant `H₁₀`'s.

## 6. Counting pendant H₁₀'s in the potential (relocates the deficit)

Add `+δ·p(H)` to the weight, `p` = number of pendant `H₁₀`'s. For real sets this costs nothing: removing the 7 inner
points of every pendant leaves a real set, so `m − 6p ≤ n − 7p − 2`, i.e. `m ≤ n − 2 − p`, and
`A n + B m + δ p ≤ (A + B) n − (B − δ) p`. A pendant needs `δ ≥ 9β − 8α = 68000 − 8A − 9B` (with `A = 4000 + α`, `B = 4000 − β` as in §1; = 18 at (4009, 3990)), since its
strict slack is `8α − 9β`.
But in Claim 6's centre-line case, deleting `x` creates a pendant in `H − x`, so `H − x` gets the extra `δ` and the
deletion needs `δ` more slack; deleting `x` with the 7 inner vertices (8 vertices, 9 edges) gives `8A + 9B − 68000
= −18` again. The deficit moves; it does not go away. A random search (`cex_search.py`: centre-line pendant, `x` of
degree 3, 2 to 7 random extra edges, sparse) found no counterexample to the perturbed inequality (least slack 4011).

## 7. A proof plan for 9001/17000 (not proved; case analysis by script, generic positions only)

In the Lean proof the strict part of a *smaller* graph is used in one place only, `claim6` (`Claim5.lean`), and
the strict part of `H` itself is what Claim 4 establishes. So the repair of §5 is one definition change plus one
new lemma:

* **(P1)** Extend `HasExc` (`Framework.lean`) by a third case: the leaf lies in a *pendant gadget*, a copy of
  `H₁₀`/`H₁₀'` whose inner vertices only meet edges of the copy and which meets the rest only in one line `f`.
  Then a graph whose leaves are all pendant leaves needs only Good, and the Claim 4.6 `Hr` failure (§3) is no longer
  an obligation. A pendant itself is removed by a Good reduction: `7A + 6B = 52003 ≥ 3·17000`.
* **(P2)** New lemma: in a minimal counterexample, if `deg x = 3`, `deg y = 2`, `x, y` adjacent, then `y` is not a
  pendant leaf of `H − x`. With it, `claim6` keeps its present conclusion, so its five uses (Claims 7.1, 7.3, 10)
  are untouched. Case analysis (minimal counterexample: no leaves, Δ ≤ 3, `h(H − x) = 0`):
  * pendant attached through a non-centre line: `{r, c, y}`, drop `55993 − 51000 = 4993`;
  * centre line, and `w` (third vertex of the edge `xy`) has degree 3 and each other edge at `x` has a vertex of
    degree 3: delete a 3-cover of the gadget plus those three neighbours, drop `1949`
    (`perturbed-hy/center_nonlocal.py`, all 32 degree patterns);
  * otherwise some other neighbour `z` of `x` has degree 2, and by `claim6` applied to `(x, z)` it is the leaf of
    an `H₁₀` component of `H − x` (drop ≥ 4010) or of another pendant (non-centre: 4993; centre: delete `x` and
    both inner 3-covers, `(Δn, Δm) = (15, 15)`, drop `985`) (`combo.py`, `combo2.py`).
  So every case has a Good deletion with margin ≥ 985/17000.
  * Wider check (`p2_general_f.py`): every gadget and attaching line (120 pairs), `w` either new or a degree-2
    inner vertex, the other two edges at `x` meeting up to two more degree-2 inner vertices, outside vertices of
    degree 3, and deletions that may also use the vertices of the attaching line: 6192 configurations, least drop
    **2970** (the earlier −18 came from never deleting attachment vertices; the plain centre-line case gives 6979 by
    deleting `x`, one inner vertex and the line). Without attachment vertices (`p2_general.py`) the worst case is −18,
    with `x` meeting two inner vertices.
  * Identifications (`p2_ident.py`, random, 4 × 400 configurations): outside vertices of `x`'s edges and of the
    attaching line share outside edges at random (linear, Δ ≤ 3, all of them degree 3). Least drop 6960. Since every
    margin is at least 2970 and a created isolated edge costs 983, up to three created isolated edges are absorbed.
* **(P3)** §2 items 1–2: the paper's `h(Hs) ≤ 2(c − 3)` and the class `K` (no 3-regular sub-hypergraph) for
  Claims 11–15.

Gaps before this is a proof: the scripts put every outside vertex in general position (fresh outside edges, no
identifications between the structures, no isolated edge created in `H − X`), and Claim 4 must be re-checked with
the new `HasExc` (it must now also exclude pendant leaves in `H − {v₁, v₂}` and `Hr`, `Hs`). The natural next step
is the Lean experiment: change `HasExc` in the scratch copy, state (P2) with `sorry`, and let `sorryloop.py` list
what else breaks.

**(P2) conservative check** (`p2_cert.py 2,3 <l>`, one run per removed line `l`). The local structure is the gadget,
its attaching line, and the three edges at `x`. The vertices `w, p, s` range over a new vertex, a degree-2 inner vertex, or
a vertex of the attaching line with room. New vertices have degree 2 or 3. Everything outside is arbitrary, counted as in
§8 (`drop_lb`). Result: 168,192 configurations, every one with a deletion of drop at least **1004** above
`17000·|X|`; P2 only needs ≥ 0, since `H` is a leafless minimal counterexample. With the other vertices of `x`'s edges also allowed
inside the gadget (`p2_cert_x.py 2,3 <l> x`): 420,960 more configurations, least drop again **1004**. Here the outside
isolated-edge bound uses `⌊N/3⌋`, which is sound because `H` is leafless (Claim 4 comes before Claim 6).

## 8. Claim 4.6 `Hr` under the new `HasExc`: the case split

Setting (`FCfg`): leaf `x`, edge `{x, v₁, v₂}`, `v₁ ∈ e₁`, `v₂ ∈ e₂`, `S = (e₁ ∪ e₂) ∖ {v₁, v₂}`, `S₀ ⊆ S` a line `ln g l`
of an F₇ copy `R` in `H₃ = (H − {v₁, v₂}) + S₀`, centre `r = g 0` (lines `012, 034, 056` through it, non-centre
lines `135, 246`). The step deletes `r` from `H₃` (`k = 2`). If `r ∉ S₀` the drop is `4A + 5B − C·h(H₃ − r) =
35986 − 983h`, against `2·17000 + S = 35021`, so it fails only when `h(H₃ − r) ≥ 1`; the count is the same if
`r ∈ S₀`. Facts: `deg_{H₃} r = 3` forces `r`'s edges to be the three centre lines; an edge isolated in `H₃ − r` must be
a non-centre line `M` whose three vertices have degree 2 in `H₃` (a vertex off `R` cannot lose an edge, and
`h(H − {v₁, v₂}) = 0` by Claim 4.2). Either `S₀` is a centre line, or `S₀ ∈ {M, M'}` (`M'` = the other non-centre line).

* **`S₀` a centre line** (`hr_case3.py`): if the structure is closed it is an `H₁₀` and Claim 4.5 applies; otherwise
  the conservative drop is at least **2025** under `⌊N/3⌋` (**1042** under the sound `⌊N/2⌋` rule below) above `17000·|X|`, so ≥ S.

* **Both non-centre lines isolated** (`h = 2`): every vertex of `R` other than `r` has degree 2 in `H₃`, so `R` with
  `x, v₁, v₂, e₁, e₂` is closed, `H` is that 10-vertex graph, and Claim 4.5 (`H` is `H₁₀`/`H₁₀'`) applies.
* **`S₀ = M`, `|S| = 3`**: the vertices `x, v₁, v₂, r` and those of `M` meet only the edges `{x, v₁, v₂}, e₁, e₂` and
  the centre lines, which with `M'` form a gadget (F₇ minus the line `M`, plus leaf edge and `e₁, e₂` through `M`).
  So `H` has a **pendant gadget** attached through `M'` with inner leaf `x`: `HasExc E` holds, Strict is not
  needed, and Good follows from the same deletion (`35003 ≥ 34000`), or directly from P0.
* **`S₀ = M`, `|S| = 4`** (`S = M ∪ {z}`): `X = {r, v₁, z}` or `{r, v₁, 6}`-type deletions; conservative drop
  (any outside, `hr_case2.py` with `p2_cert.drop_lb`) at least **7036** (`⌊N/3⌋`; 6053 under `⌊N/2⌋`) above `17000·|X|`, so ≥ S.
  The full list of configurations of (c)–(e), including `z` a vertex of `R`, with a deletion set for each, is
  `perturbed-hy/hr_table.txt` (`hr_table.py`): 480 lines; every non-closed one has drop ≥ 1042 under `⌊N/2⌋`, and every closed one
  (32) is a 10-vertex, 7-edge graph with `τ = 3`, slack 17020.
* **`S₀ = M'`**: `M` is an edge of `H` whose vertices have degree 2 in `H₃`. If `|S| = 3` the structure is closed,
  so again Claim 4.5. If `|S| = 4` and `z ∈ M`, it is closed: a 10-vertex, 7-edge graph with `τ = 3`, slack 17020
  ≥ S (`hr_case.py`). Otherwise the conservative drop is at least **1042** (under `⌊N/2⌋`) above `17000·|X|`.

So in the new setting Claim 4.6 `Hr` needs one structure lemma (the `|S| = 3`, `S₀ = M` case is a pendant) and
three explicit deletions. `p2_cert.py` is the conservative counter used here: outside the listed edges anything is
allowed (identifications included); outside edges at a deleted vertex are counted at least `⌈Σ/c⌉` times (`c` = the
largest set of deleted boundary vertices that are pairwise non-adjacent); isolated edges created outside are at most
`⌊N/2⌋`, where `N` bounds the vertices that can lose an incidence: by Claim 2 (no edge has two vertices of degree 1 in a
minimal counterexample), a new isolated edge has at least two vertices that lost an incidence. Under this rule the `Hr` table
(`hr_table.txt`) has least margin **1042** ≥ 1021. (Inside Claim 4, `H` may have other leaves, so `⌊N/3⌋` would not
be sound there; the Lean seat caught this.)

Files: `perturbed-hy/` (scripts, failure lists). Reproduce: from the repository root,
`explorer/erdos757/proof/perturbed-hy/mkcopy.sh 4009 3990 983 1021 && python3 explorer/erdos757/proof/perturbed-hy/fixes.py && python3 explorer/erdos757/proof/perturbed-hy/sorryloop.py Lab.HYd.Theorem6`
(about 15 minutes with the Mathlib cache; delete `Lab/HYd` afterwards).
