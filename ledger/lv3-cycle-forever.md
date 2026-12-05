---
problem: Which 3-species Lotka–Volterra webs can cycle forever with every species persisting?
parent: ledger/lv3-which-webs-cycle.md
result_id: LV3-V1, LV3-V2, LV3-V3 (role table)
lean_statement: none
status: internal audit PASS after V2 wording fix (PR 801 review)
numerics: explorer/lv3-limit-cycles/viable.py, sim_viable.py, roles.py
---

# The smallest webs that cycle forever

## In one paragraph (ecology)

LV3-B2 sorted the 30 kinds of 3-species web (all species self-limited) into 12 that can never oscillate and 18 that
can. Oscillating is not the same as *lasting*: a cycle can swing so wide that a species is lost, or exist only when
some species could also explode in number. Here we ask for the version seen in nature: **a stable cycle that the
community returns to after a disturbance, with no species able to go extinct and none able to blow up**
(mathematically: an orbitally stable limit cycle in the open orthant, plus *permanence*).

- **LV3-V1. 15 of the 18 oscillating webs can cycle forever with everyone persisting.** Among them are the two
  smallest possible webs: three species and only two links, **a predator eating one of two competitors**, and **a
  competitor that also eats a third species**. Each of the 15 has a proof.
- **LV3-V2. The other 3 cannot do it in the way nature usually does it.** They are the webs where two mutualists
  are joined to a third species only through predation (`path_M_eats`, `path_M_eaten`, `tri12`). In these, the
  equilibrium can only lose stability when the mutualism is so strong that the two mutualists, on their own, would
  grow without bound (May's "orgy of mutual benefit"). For the two two-link ones we prove that they **never** have a
  cycle together with bounded populations (dissipativity). For `tri12` we prove it for cycles born at a Hopf point.
- **LV3-V3. A "role table" for restoration.** For each kind of remaining pair (no link, competitors, mutualists,
  predator and prey) and each way a newcomer could link to the two of them, the table says whether the 3-species web
  can cycle forever, can only cycle with runaway mutualism, or can never cycle.

Two species can never have a limit cycle at all (Dulac; classical), and LV3-B2 shows every 3-species web with at most
one link, or two predation links only, never cycles. So **three species with two links is the minimum**, and the two
competition webs reach it.

## Setting

`x_i' = -x_i Σ_j A_ij (x_j - 1)`, i = 1, 2, 3, with all `A_ii > 0`. The coexistence equilibrium is `(1,1,1)` and the
growth rates are `r = A·1`. The Jacobian there is `-A`, with characteristic polynomial `λ³ + Tλ² + Sλ + D`
(`T` trace, `S` sum of 2×2 principal minors, `D = det A`). A Hopf point is `D = ST`, `S > 0`. The third eigenvalue
there is `-T = -Σ A_ii p_i < 0`, so a supercritical (`L1 < 0`) Hopf bifurcation gives an **orbitally stable** cycle.

**Permanence** (Hofbauer 1981; Jansen 1987; Hofbauer–Sigmund 1998, §13.6): a dissipative Lotka–Volterra system is
permanent if some `p ≫ 0` has `p · (r − A x̂) > 0` at every equilibrium `x̂` on the boundary of the orthant.
Ecologically, `(r − A x̂)_i` is species i's invasion growth rate when the community sits at `x̂`; the condition says a
fixed weighted average of invasion rates is positive at every "something is missing" state.

**Dissipativity.** If `sym(diag(d) A)` is strictly copositive for some `d ≫ 0`, then
`d/dt Σ d_i x_i ≤ c|x| − ε|x|²`, so every orbit enters a fixed compact set. Strict copositivity of a symmetric 3×3
matrix is decided exactly by the Chang–Sederberg (1994) / Hadeler criterion.

## LV3-V1: 15 webs that can cycle forever

**Theorem LV3-V1.** For each pattern P in {`path_C_eats`, `path_C_eaten`, `tri00`, `tri02`–`tri08`, `tri10`,
`tri11`, `tri13`, `tri14`, `tri15`}, there is an open set of parameters with sign pattern P where the system is
permanent and has an orbitally stable limit cycle in the open orthant.

**Proof.** `certs/viable/<P>_viable.json` gives a point with one free entry. For each:

1. `cert.py --rad 25 --prec 300` certifies (Krawczyk, ball arithmetic) a transversal Hopf point in a box of radius
   1e-25 in that entry: `D − ST` has a simple zero, `S > 0`, signs match P, and `L1 < 0` on the whole box.
2. `viable.py check` re-computes, in ball arithmetic with that entry widened to ±1e-15, every boundary equilibrium
   (every face whose components are certified ≥ 0), and verifies `p · (r − A x̂) > 0` for an explicit rational
   `p ≫ 0`, and strict copositivity of `sym(diag(d) A)` for an explicit rational `d ≫ 0`.

The inequalities in step 2 are strict and continuous in the parameters (the face matrices are certified
nonsingular, and every nonzero boundary-equilibrium component has a certified sign), so they hold on a neighbourhood
U of the Hopf point. By the Hopf theorem (supercritical, third eigenvalue `−T < 0`), parameters in U just on the
unstable side of `D = ST` have an orbitally stable small cycle around `(1,1,1)`, and by step 2 the system is
permanent there. ∎

| Pattern | Web (ecology) | L1 at Hopf point |
| --- | --- | --- |
| `path_C_eaten` | 1, 2 compete; 3 eats 2 | −4.7293 |
| `path_C_eats` | 1, 2 compete; 2 eats 3 | −3.1653 |
| `tri00` | three competitors | −4.1193 |
| `tri02` | 1 eats 2; 1, 3 compete; 2, 3 compete | −0.15033 |
| `tri03` | 1, 2 mutualists; 1, 3 mutualists; 2, 3 compete | −2.9226 |
| `tri04` | 1, 2 mutualists; 3 eats 1; 2, 3 compete | −107.60 |
| `tri05` | 1, 2 mutualists; 1 eats 3; 2, 3 compete | −1.2992 |
| `tri06` | 1 eats 2; 1, 3 compete; 3 eats 2 | −0.15835 |
| `tri07` | 1 eats 2; 1, 3 compete; 2 eats 3 | −3.4967 |
| `tri08` | 1 eats 2; 1 eats 3; 2, 3 compete | −18.898 |
| `tri10` | 1, 2 mutualists; 1, 3 mutualists; 2 eats 3 | −1.2746 |
| `tri11` | 1, 2 mutualists; 1 eats 3; 2 eats 3 | −66.180 |
| `tri13` | 1 eats 2; 1 eats 3; 2, 3 mutualists | −1.1985 |
| `tri14` | omnivory: 1 eats 2 and 3; 2 eats 3 | −1.9805 |
| `tri15` | predation loop: 1 eats 2, 2 eats 3, 3 eats 1 | −0.031267 |

Full outputs: `explorer/lv3-limit-cycles/logs/viable/<P>_cert_and_perm.txt` (each shows `"certified": true` and
`"ok": true`, the boundary equilibria, `p` and `d`).

**Numerical picture (not a proof).** `sim_viable.py` moves the Hopf entry 5% to the unstable side and simulates
from 6 random starts (densities 0.2 to 5 times equilibrium). For the predator-on-a-competitor web
`path_C_eaten`, the matrix is

    A = [[1, 2.308, 0], [0.4000, 0.1718, 2.837], [0, −0.6694, 0.1602]]   (A_01 then ×1.05)

with growth rates 3.42, 3.41, −0.51 (the predator cannot live without its prey). All 6 starts settle on the same
cycle, period 5.49, with each species swinging between about 0.63–1.39, 0.78–1.28 and 0.87–1.15 of its equilibrium
density: nobody comes near zero. `path_C_eats` behaves the same way (period 5.50). Logs:
`logs/viable/path_C_eaten_sim.json`, `logs/viable/path_C_eats_sim.json`.

## LV3-V2: the three mutualist-predation webs

Write the mutualist pair as species 1, 2 with `A_11 = a`, `A_12 = −b`, `A_21 = −c`, `A_22 = e` (all letters > 0),
and let `m = ae − bc`. `m > 0` means the mutualism is "bounded": the pair alone has bounded populations.

**Lemma (identities, checked symbolically).**
- `path_M_eats` (`A = [[a,−b,0],[−c,e,−f],[0,g,h]]`) and `path_M_eaten` (`A = [[a,−b,0],[−c,e,f],[0,−g,h]]`):
  `ST − D = m(a+e) + h(a+e)(a+e+h) + fg(e+h)`.
- `tri12` (`A = [[a,−b,−p],[−c,e,q],[u,−v,h]]`, 1 eats 3, 3 eats 2):
  `ST − D = m(a+e) + h(a+e)(a+e+h) + pu(a+h) + qv(e+h) + bqu + pcv`.

So if `m ≥ 0` then `ST − D > 0`: **no Hopf point exists unless m < 0.**

**Lemma (runaway mutualism).** If `m < 0`, the face `x_3 = 0` (an invariant set) contains orbits that leave every
bounded set: pick `a/b < α < (a+c)/(b+e) < β < c/e`. For `x_1` large the band `α x_1 ≤ x_2 ≤ β x_1` is forward
invariant (on its edges `d/dt log(x_2/x_1)` points inward) and inside it both per-capita rates exceed
`(min(bα − a, c − eβ)) x_1 + const > 0`. By continuity of the flow, interior orbits starting near such an orbit also
reach any given size. Hence the system is **not dissipative**: no compact set absorbs every orbit.

*Remark (permanence).* Non-dissipativity alone does not rule out permanence in the Hofbauer–Sigmund sense, since
large transients are allowed. For `path_M_eats` we do get non-permanence: species 3 is only eaten, so
`x_3(t) ≤ max(x_3(0), r_3/h)`, and species 3 only raises the rate of species 2. The extra term `f x_3` in
`d/dt log(x_2/x_1)` is bounded, so the band (times any bounded `x_3`) is still forward invariant for large `x_1`, and
interior orbits starting in it grow without bound. For `path_M_eaten` and `tri12`, where a predator eats a
mutualist, we have not shown that interior orbits escape (internal audit, PR 801).

**Theorem LV3-V2.** (Read "bounded" as dissipative, the property LV3-V1 proves alongside permanence.)
(a) In `path_M_eats` and `path_M_eaten`, no parameters give a nonconstant periodic orbit in the open orthant together
with dissipativity. In `path_M_eats`, none give one together with permanence either (remark above).
(b) In `tri12`, no parameters give a Hopf-born cycle together with dissipativity.

**Proof.** (b) is the two lemmas. For (a) we also rule out cycles not born at a Hopf point. If `m < 0`, the second
lemma applies. If `m ≥ 0`, take `d_1 = c`, `d_2 = b`, and choose `d_3` so the predation pair cancels
(`d_2 A_23 = −d_3 A_32`). Then `sym(diag(d) A)` is positive semidefinite: its mutualist block
`[[ca, −bc],[−bc, be]]` has determinant `bc·m ≥ 0`, and species 3 adds only `d_3 h > 0` on the diagonal. Volterra's
function `V = Σ d_i (x_i − log x_i)` has `V' = −(x−1)ᵀ sym(diag(d)A) (x−1) ≤ 0`. On a periodic orbit V returns to its
start, so `V' ≡ 0` there, which forces `x_3 ≡ 1`; then `x_3' = 0` gives `x_2 ≡ 1` (since `A_31 = 0`, `A_32 ≠ 0`),
and the kernel of the mutualist block (when `m = 0`: `(b, a)` up to scale, both nonzero; when `m > 0` the block is definite) gives `x_1 ≡ 1`. So the orbit is the
equilibrium. ∎

**What stays open.** Whether `tri12` with `m ≥ 0` can have a permanent cycle that is *not* born at a Hopf point
(for instance through a global bifurcation). Searches found none: `viable.py search tri12` found 32 Hopf points in 400 tries, none permanent (as the lemmas
predict, all need `m < 0`); a random sample of 100,132 bounded-mutualism `tri12` matrices had none with
`S > 0` and `D > ST`.

## LV3-V3: the role table (restoration angle)

Suppose a community has lost a species and two remain, A and B. Which kinds of newcomer N could restore a
community that cycles forever? `roles.py` lists all 25 ways N can link to A and B (none, competes, mutualist, eats,
is eaten by, for each), for each kind of remaining pair. Full output: `logs/viable/roles.txt`. Summary:

| Remaining pair | Can cycle forever | Only with runaway mutualism | Never cycles |
| --- | --- | --- | --- |
| no link between A and B | 4 | 4 | 17 |
| competitors | 18 | 0 | 7 |
| mutualists | 12 | 6 | 7 |
| A eats B | 16 | 4 | 5 |

Some readings:
- **Two competitors**: any newcomer with a predator–prey link to either of them can produce a lasting cycle, and so
  can one that competes with both or helps both. A newcomer with no predation link that ignores one of them, or
  competes with one and helps the other, can never.
- **A predator and its prey**: a newcomer that interacts with only one of them by predation (extending the food
  chain, or adding a second prey or second predator on one side) can never produce cycles (Volterra). A newcomer
  that competes with either one can.
- **Two species that do not interact**: the newcomer must compete with one and have a predator–prey link with the
  other. If instead it is a mutualist of one, cycles need runaway mutualism.

Footnote: for the RUNAWAY entries that come from `tri12`, only Hopf-born cycles are covered by LV3-V2(b)
("What stays open" above). The other RUNAWAY entries come from the two path webs and are fully proved.

This table is about *possibility* (some strengths work). Which strengths work, and how wide the window is, is the
natural next question.

## How wide is the window? (numerical survey, not a proof)

The role table says which newcomer roles *can* restore a community that cycles forever. `window.py` asks how
often they do, when the strengths are not tuned. For each web it draws 20,000 random communities: every
interaction strength and self-limitation ~ 10^U(−1, 1) (a factor of 10 either way), and a random coexistence
equilibrium x*_i ~ 10^U(−0.5, 0.5), with growth rates set so x* exists. Each community is classed as not
permanent (Hofbauer test fails), steady (stable equilibrium), cycle (simulated attractor is a periodic orbit,
period up to 4), or complex (not periodic in the test window). A cycle is called **robust** if no species
drops below 5% of its equilibrium density along it.

| Web | Cycles forever | Robust | Permanent at all | Median lowest density on the cycle |
| --- | --- | --- | --- | --- |
| `tri07` (1 eats 2; 1,3 compete; 2 eats 3) | 6.59% | 1.37% | 74.8% | 0.00041 |
| `tri14` (1 eats 2; 1 eats 3; 2 eats 3) | 2.48% | 0.58% | 88.6% | 0.00097 |
| `tri15` (1 eats 2; 3 eats 1; 2 eats 3) | 1.66% | 0.27% | 84.6% | 3.7e-05 |
| `tri04` (1,2 mutualists; 3 eats 1; 2,3 compete) | 1.38% | 0.19% | 31.7% | 2.9e-06 |
| `path_C_eats` (1,2 compete; 2 eats 3) | 1.10% | 0.25% | 61.8% | 0.0013 |
| `tri11` (1,2 mutualists; 1 eats 3; 2 eats 3) | 1.04% | 0.29% | 50.4% | 0.0052 |
| `tri02` (1 eats 2; 1,3 compete; 2,3 compete) | 1.00% | 0.17% | 35.05% | 0.00025 |
| `tri13` (1 eats 2; 1 eats 3; 2,3 mutualists) | 0.91% | 0.21% | 50.4% | 6.5e-05 |
| `path_C_eaten` (1,2 compete; 3 eats 2) | 0.89% | 0.34% | 61.2% | 0.019 |
| `tri05` (1,2 mutualists; 1 eats 3; 2,3 compete) | 0.80% | 0.32% | 32.2% | 0.016 |
| `tri03` (1,2 mutualists; 1,3 mutualists; 2,3 compete) | 0.48% | 0.09% | 19.8% | 2.9e-05 |
| `tri00` (1,2 compete; 1,3 compete; 2,3 compete) | 0.19% | 0.03% | 20.8% | 1.4e-07 |
| `tri10` (1,2 mutualists; 1,3 mutualists; 2 eats 3) | 0.16% | 0.03% | 25.5% | 0.00011 |
| `tri06` (1 eats 2; 1,3 compete; 3 eats 2) | 0.15% | 0.05% | 48.5% | 0.0095 |
| `tri08` (1 eats 2; 1 eats 3; 2,3 compete) | 0.13% | 0.11% | 48.5% | 0.15 |
| `path_M_eaten` (1,2 mutualists; 3 eats 2) | 0.00% | 0.00% | 49.8% | — |
| `path_M_eats` (1,2 mutualists; 2 eats 3) | 0.00% | 0.00% | 49.8% | — |
| `tri12` (1,2 mutualists; 1 eats 3; 3 eats 2) | 0.00% | 0.00% | 41.6% | — |

Logs: `explorer/lv3-limit-cycles/logs/window/<web>_s1.json` (seed 1, n = 20,000 each; standard error of a 1%
fraction is about 0.07 percentage points).

**What it says (ecology).**
- **Untuned, lasting cycles are uncommon.** Even the best web cycles forever in about 1 random community in 15;
  the minimal two-link webs in about 1 in 100. Started near the equilibrium, most webs that can cycle settle to
  a steady state instead.
- **The easiest roles are "middle links".** The widest window by far (6.6%) is `tri07`: a three-level chain whose top
  and bottom species also compete. Omnivory (`tri14`, 2.5%) and the predation loop (`tri15`, 1.7%) come next. So in
  the role table, a newcomer that slots *between* the two survivors (eats one, is eaten by or competes with the
  other) is the most forgiving stand-in.
- **Most cycles flirt with extinction.** Robust windows are 3 to 10 times smaller than the raw ones; in most webs the typical
  cycle takes the rarest species down to 0.1% or less of its average. Mathematically everyone persists, but in a real
  population that is a near-extinction every cycle. The exception is one predator on two competing prey (`tri08`):
  it rarely cycles (0.13%), but when it does, the cycles are gentle (median low point 15% of average).
- **Sanity check.** The three mutualist-predation webs show 0 cycles in 60,000 samples, as LV3-V2 predicts.

**Caveats.** Absolute percentages depend on the sampling ranges (here: strengths within a factor of 10, which is a
choice). The ranking between webs is the more meaningful output. Two biases, both toward *undercounting* cycles
(internal audit, PR 836): (i) `steady` only means the equilibrium is locally stable; a stable equilibrium can sit
inside a stable large cycle (bistability, which the project's higher-order weak foci produce), and such runs are
not simulated, so the 'cycle' fraction is a lower bound for "can cycle forever from some starting densities";
(ii) `complex` can hide slowly converging cycles (tri05: 159 complex beside 160 cycles; tri07: 424 complex), so
those windows may be underestimates. The permanence test is sufficient, not
necessary, so "not permanent" is slightly overcounted. Replicates with other seeds are queued as helper chunks.

### Window per replacement role

Rows marked RUNAWAY can never cycle with bounded populations (LV3-V2); NEVER rows are omitted.

| Remaining pair | Newcomer N | Web | Can cycle forever? | Window (cycle) | Robust window (min density >= 5%) |
| --- | --- | --- | --- | --- | --- |
| no link | N competes A; N eats B | `path_C_eats` | FOREVER | 1.10% | 0.25% |
| no link | N eats A; N competes B | `path_C_eats` | FOREVER | 1.10% | 0.25% |
| no link | N competes A; N is eaten by B | `path_C_eaten` | FOREVER | 0.89% | 0.34% |
| no link | N is eaten by A; N competes B | `path_C_eaten` | FOREVER | 0.89% | 0.34% |
| no link | N eats A; N mutualist B | `path_M_eats` | RUNAWAY | 0.00% | 0.00% |
| no link | N is eaten by A; N mutualist B | `path_M_eaten` | RUNAWAY | 0.00% | 0.00% |
| no link | N mutualist A; N eats B | `path_M_eats` | RUNAWAY | 0.00% | 0.00% |
| no link | N mutualist A; N is eaten by B | `path_M_eaten` | RUNAWAY | 0.00% | 0.00% |
| competitors | N eats A; N is eaten by B | `tri07` | FOREVER | 6.59% | 1.37% |
| competitors | N is eaten by A; N eats B | `tri07` | FOREVER | 6.59% | 1.37% |
| competitors | N is eaten by A; N mutualist B | `tri04` | FOREVER | 1.38% | 0.19% |
| competitors | N mutualist A; N is eaten by B | `tri04` | FOREVER | 1.38% | 0.19% |
| competitors | N is eaten by A; N none B | `path_C_eats` | FOREVER | 1.10% | 0.25% |
| competitors | N none A; N is eaten by B | `path_C_eats` | FOREVER | 1.10% | 0.25% |
| competitors | N competes A; N eats B | `tri02` | FOREVER | 1.00% | 0.17% |
| competitors | N competes A; N is eaten by B | `tri02` | FOREVER | 1.00% | 0.17% |
| competitors | N eats A; N competes B | `tri02` | FOREVER | 1.00% | 0.17% |
| competitors | N is eaten by A; N competes B | `tri02` | FOREVER | 1.00% | 0.17% |
| competitors | N eats A; N none B | `path_C_eaten` | FOREVER | 0.89% | 0.34% |
| competitors | N none A; N eats B | `path_C_eaten` | FOREVER | 0.89% | 0.34% |
| competitors | N eats A; N mutualist B | `tri05` | FOREVER | 0.80% | 0.32% |
| competitors | N mutualist A; N eats B | `tri05` | FOREVER | 0.80% | 0.32% |
| competitors | N mutualist A; N mutualist B | `tri03` | FOREVER | 0.48% | 0.09% |
| competitors | N competes A; N competes B | `tri00` | FOREVER | 0.19% | 0.03% |
| competitors | N is eaten by A; N is eaten by B | `tri06` | FOREVER | 0.15% | 0.05% |
| competitors | N eats A; N eats B | `tri08` | FOREVER | 0.13% | 0.11% |
| mutualists | N competes A; N eats B | `tri04` | FOREVER | 1.38% | 0.19% |
| mutualists | N eats A; N competes B | `tri04` | FOREVER | 1.38% | 0.19% |
| mutualists | N is eaten by A; N is eaten by B | `tri11` | FOREVER | 1.04% | 0.29% |
| mutualists | N eats A; N eats B | `tri13` | FOREVER | 0.91% | 0.21% |
| mutualists | N competes A; N is eaten by B | `tri05` | FOREVER | 0.80% | 0.32% |
| mutualists | N is eaten by A; N competes B | `tri05` | FOREVER | 0.80% | 0.32% |
| mutualists | N competes A; N mutualist B | `tri03` | FOREVER | 0.48% | 0.09% |
| mutualists | N mutualist A; N competes B | `tri03` | FOREVER | 0.48% | 0.09% |
| mutualists | N eats A; N mutualist B | `tri10` | FOREVER | 0.16% | 0.03% |
| mutualists | N is eaten by A; N mutualist B | `tri10` | FOREVER | 0.16% | 0.03% |
| mutualists | N mutualist A; N eats B | `tri10` | FOREVER | 0.16% | 0.03% |
| mutualists | N mutualist A; N is eaten by B | `tri10` | FOREVER | 0.16% | 0.03% |
| mutualists | N eats A; N is eaten by B | `tri12` | RUNAWAY | 0.00% | 0.00% |
| mutualists | N eats A; N none B | `path_M_eaten` | RUNAWAY | 0.00% | 0.00% |
| mutualists | N is eaten by A; N eats B | `tri12` | RUNAWAY | 0.00% | 0.00% |
| mutualists | N is eaten by A; N none B | `path_M_eats` | RUNAWAY | 0.00% | 0.00% |
| mutualists | N none A; N eats B | `path_M_eaten` | RUNAWAY | 0.00% | 0.00% |
| mutualists | N none A; N is eaten by B | `path_M_eats` | RUNAWAY | 0.00% | 0.00% |
| A eats B | N competes A; N is eaten by B | `tri07` | FOREVER | 6.59% | 1.37% |
| A eats B | N eats A; N competes B | `tri07` | FOREVER | 6.59% | 1.37% |
| A eats B | N eats A; N eats B | `tri14` | FOREVER | 2.48% | 0.58% |
| A eats B | N is eaten by A; N eats B | `tri14` | FOREVER | 2.48% | 0.58% |
| A eats B | N is eaten by A; N is eaten by B | `tri14` | FOREVER | 2.48% | 0.58% |
| A eats B | N eats A; N is eaten by B | `tri15` | FOREVER | 1.66% | 0.27% |
| A eats B | N competes A; N mutualist B | `tri04` | FOREVER | 1.38% | 0.19% |
| A eats B | N competes A; N none B | `path_C_eats` | FOREVER | 1.10% | 0.25% |
| A eats B | N mutualist A; N eats B | `tri11` | FOREVER | 1.04% | 0.29% |
| A eats B | N competes A; N competes B | `tri02` | FOREVER | 1.00% | 0.17% |
| A eats B | N is eaten by A; N mutualist B | `tri13` | FOREVER | 0.91% | 0.21% |
| A eats B | N none A; N competes B | `path_C_eaten` | FOREVER | 0.89% | 0.34% |
| A eats B | N mutualist A; N competes B | `tri05` | FOREVER | 0.80% | 0.32% |
| A eats B | N mutualist A; N mutualist B | `tri10` | FOREVER | 0.16% | 0.03% |
| A eats B | N competes A; N eats B | `tri06` | FOREVER | 0.15% | 0.05% |
| A eats B | N is eaten by A; N competes B | `tri08` | FOREVER | 0.13% | 0.11% |
| A eats B | N eats A; N mutualist B | `tri12` | RUNAWAY | 0.00% | 0.00% |
| A eats B | N mutualist A; N is eaten by B | `tri12` | RUNAWAY | 0.00% | 0.00% |
| A eats B | N mutualist A; N none B | `path_M_eats` | RUNAWAY | 0.00% | 0.00% |
| A eats B | N none A; N mutualist B | `path_M_eaten` | RUNAWAY | 0.00% | 0.00% |

## Where this sits

- Permanence criteria and Hopf bifurcation in 3-species LV systems are classical (Hofbauer–Sigmund 1998, Ch. 13). The
  competitive row (`tri00`) is classical: Zeeman 1993 already has permanent Hopf cycles for three competitors. The pattern-by-pattern table for
  all 30 webs, and LV3-V2, we have not seen stated. **Novelty: not established.**
- LV3-V1 is an existence statement near a Hopf point (small cycles). The simulations show larger cycles that stay
  well away from extinction, but that part is numerical.

## References

- J. Hofbauer, *General cooperation theorem for hypercycles*, Monatsh. Math. 91 (1981).
- W. Jansen, *A permanence theorem for replicator and Lotka–Volterra systems*, J. Math. Biol. 25 (1987).
- J. Hofbauer, K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge (1998).
- K.-P. Hadeler, *On copositive matrices*, Linear Algebra Appl. 49 (1983); G. Chang, T. Sederberg, *Nonnegative
  quadratic Bézier triangular patches*, CAGD 11 (1994).
- R. M. May, *Theoretical Ecology* (1981), on unbounded mutualism.
- M. L. Zeeman, *Hopf bifurcations in competitive three-dimensional Lotka–Volterra systems*, Dyn. Stab. Syst. 8 (1993).
- LV3-B2: `ledger/lv3-which-webs-cycle.md`.
