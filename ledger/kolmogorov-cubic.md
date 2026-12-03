---
problem: Small limit cycles in planar cubic Kolmogorov systems, M_K(3)
source: Lloyd–Pearson–Sáez–Szántó, Comput. Math. Appl. 44 (2002) 445-455; Carvalho–da Cruz–Gouveia arXiv 2304.05111
lean_statement: none yet
status: active
---

# Small limit cycles in planar cubic Kolmogorov systems

## Statement
For `x' = x P(x,y)`, `y' = y Q(x,y)` with `P`, `Q` of degree 2, what is the largest number `M_K(3)` of
small-amplitude limit cycles that can bifurcate from one positive equilibrium?

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| `M_K(3) >= 6` (weak focus of order 6 in a specific family) | Lloyd et al. 2002 | No (paywalled) |
| `M_K(3) >= 6` (second example, from a centre), `M_K(4) >= 13`, `M_K(5) >= 22` | arXiv 2304.05111 | Read abstract and intro |

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| KC-1 | `M_K(3) >= 7`: weak focus of order 7 at `(1,1)` with independent `L_1..L_6` (two certified points) | Christopher Gilson + Claude | audited (PR 4231) | explorer/kolmogorov-cubic/ (cert.py, certs/) |

## Log
- 2026-12-03: internal audit PASS (strict). Open before outreach: read Lloyd et al. 2002 and confirm its order-6 family is a proper subfamily.
- 2026-12-03: focus-quantity code checked against an exact real-coordinate recursion; continuation search found
  order-7 points (seeds 1, 18, 34, 79 of 100); points A and B certified by Krawczyk (radius 1e-30). Order 8: two
  attempts, both fell onto the centre set.

## Dead ends
- Plain least-norm Newton for `L_1..L_k = 0`, `k >= 4`: usually converges to the codimension-4 centre set.
