# Reintroduction window: how long can a species be gone before bringing it back fails?

Real reintroductions (grey wolves after about 70 years away, beavers, sea otters) depend on whether the species'
niche still exists when it returns. Plain Lotka–Volterra models have no memory of how long a species was absent.
Here the returning species **maintains its own habitat** (browse pressure, dams, kelp, burrows), and that habitat
**decays slowly while the species is gone**. This is a fast–slow system: populations move fast, habitat moves
slowly, at relative rate `eps`.

See [`ledger/reintroduction-window.md`](../../ledger/reintroduction-window.md) for results and status.

## The models

**One species** (`scalar.py`):

    x' = x (a + b h - c x)              density x; per-capita growth rises with habitat quality h
    h' = eps (x/(x + kappa) - h)         habitat is kept up by the species and decays without it

with `a < 0`: without habitat the species cannot grow.

**Three-species food webs** (`lv3reintro.py`, compiled integrator in `fastode.py`): any of the lab's 20 web
patterns (`tri00`..`tri15` and the four two-link webs, see `../lv3-limit-cycles/patterns.py`), prior state
moved to (1, 1, 1), and species `k` (the one removed) keeps up a habitat `h` that feeds back on its own growth
rate, `r_k(h) = r_k + beta (h - h*)`. The prior state is unchanged by the habitat term and is required to be
stable including the habitat (4-by-4 Jacobian).

**Protocol.** Start at the prior state. Remove species `k`. Let the remaining two species run for an absence time
`T` while the habitat decays as `h* exp(-eps T)`. Release `x0` individuals. Classify the long-run outcome:

| Code | Meaning |
| --- | --- |
| `R` | Return: the community comes back to its prior state |
| `A` | Alternative: the species re-establishes but the community ends somewhere else |
| `F` | Failure: the species dies out again |

Densities are integrated as logarithms, so very rare populations are tracked accurately. A population below
`1e-12` of its prior level counts as gone for good (absorbing). Every reported hit is re-run at tighter tolerances and again with a
stricter quasi-extinction floor of `1e-6`, and must show the same pattern both times.

## The window formula (one species, and 3-species webs whose residents have settled)

Let `lambda(h)` be the growth rate of a rare returning population at habitat level `h`, and let `h_s` be the
**rebuild threshold**: the habitat level of the saddle equilibrium where the species is present but too sparse to
stop its habitat from decaying (`x_s` is its density there). A release after absence `T` succeeds when

    integral from h_s to h_T of lambda(h)/h dh  >=  eps * ln(x_s / x0),      h_T = h* exp(-eps T)

For slow habitat change this is approximately

    T*  =  (1/eps) ln(h*/h_s)  -  ln(x_s/x0) / lambda(h_s)

In words: **the deadline is the time for the habitat to fall to the rebuild threshold, minus the time the released
group needs to grow from its release size to take-off size.** Consequences:

- The relevant habitat threshold is the rebuild threshold `h_s`, not the lower break-even level at which a rare
  individual just replaces itself. Planning by break-even overestimates the window.
- The release size enters only through its logarithm: ten times more animals buys a fixed, modest amount of time.
- A release big enough to rebuild the habitat by itself (`x0` above `x_s`) has no deadline in this model.
- A release that is too small can fail even with no delay at all, because the habitat decays during establishment.

The underlying mathematics is the classical slow passage through a bifurcation (delayed loss of stability,
entry–exit function); the formula is its application to this reintroduction setting. Status: derived and checked
against simulation, **not yet a proved theorem** (see the ledger).

## Hits: second windows

A **second window** is a web where releasing after absence `T1` works, a later release `T2` fails, and an even
later release `T3` works again. This can happen when the remaining species boom and bust after the removal: a
release that lands in a bad phase of that cycle stalls while the habitat keeps decaying.

## Files

| File | What it does |
| --- | --- |
| `scalar.py` | One-species model, simulated critical absence time vs the formula |
| `fastode.py` | Compiled (numba) Dormand–Prince integrator for the 3-species + habitat model |
| `lv3reintro.py` | Random webs for a pattern, scan of 120 absence times per web, outcome sequence, hit verification. Resumable `--log` |
| `window_formula.py` | The formula for 3-species webs and its comparison with simulated windows |
| `summarize.py` | Outcome-sequence shapes, hit list |
| `run_chunk.sh` | One helper chunk (one pattern, one mode, all three removed species, one core) |
| `survey.sh` | Maintainer survey of all patterns |

## Reproduce

    pip install numpy scipy numba
    python3 lv3reintro.py selftest      # SELFTEST PASS lv3reintro v7 ... known second window -> RFR
    python3 scalar.py                   # simulated vs predicted critical absence times
    bash run_chunk.sh path_C_eats weak 101 600
