# Erdős #757: the reweighted Henning–Yeo proof at weights (32, 8, 7, 1, 3), giving 17/32 (claim 757-74)

**Result.** `32 τ ≤ 8 n + 7 m + h` for every linear 3-uniform F₇-free hypergraph with no nonempty 3-regular
sub-hypergraph (class K), hence every (4,5)-set has a Sidon subset of at least 17/32 = 0.53125 of its size
(`Lab/HenningYeoW/Theorem6.lean`: `theorem6K`; `Lab/Erdos757/LowerBoundW.lean`: `lb_le_sSup`). The previous
bound was 9001/17000 ≈ 0.52947 (claim 757-6, `Lab/HenningYeoK/`).

**Credit.** The suggestion to re-solve for the weights, and the tuple (32, 8, 7, 1, 3), came from an external AI
review of this repository (Gemini). The proof is the lab's existing Lean proof of 757-6 with new constants; nothing
in the argument changed. We checked the suggestion, wrote `reweight.py`, and ran Lean.

## Why a bigger step was possible

757-6 moved the Henning–Yeo weights (4000, 4000, 1000) one step in the direction (+9, −10), to
(4009, 3990, 983) out of 17000. That step was chosen while the pendant-gadget obstruction of
`../../seat2-perturbed-hy.md` §3 was still open, and nobody went back to ask how far the weights can move once
it was closed (lemmas P0–P2 and the Claim 4.6 tables). With `P τ ≤ A n + B m + C h`, `C = P − 3A − B` (an
isolated edge is tight) and strict slack `S = P − A − 3B` (Claim 6), the bound for (4,5)-sets is `1 − (A + B)/P`.
At (32, 8, 7): `C = 1`, `S = 3`, bound `1 − 15/32`.

Tight spots at the new weights, found by hand (not a proof that the weights are best possible for the method):
- The 8-vertex leaf graph of `../../seat2-perturbed-hy.md` (edges {x,v,v₂}, {v,a,b}, {v,c,d}, {a,c,v₂},
  {b,d,q}; τ = 3) has weight 8·8 + 7·5 = 99 = 32·3 + 3, so the strict statement is exactly tight on it. In general
  it needs `9A + 8B ≥ 4P`.
- The Claim 4 step that deletes a vertex of `S₀` needs `4A + 5B ≥ 2P + S`, i.e. `5A + 8B ≥ 3P`; here 67 = 67.
- `H₁₀` has weight 129 against 32·4 = 128.

The next corner of this pair of constraints with `C ≥ 0` is (15, 4, 3, 0, 2), which would give 8/15. It fails
the second constraint (31 < 32), so it is **not** a change of constants. See "8/15" below.

## What was run

`reweight.py P A B DIR NS [FINAL]` (docstring there):
1. copies `Lab/HenningYeoK` to `Lab/DIR`, renames the namespace, and replaces the five weight constants and the ten
   derived constants that occur in statements (the table and bitmask files hold no weights);
2. regenerates the witness tables `HrB3/HrB4.lean` (Claim 4.6 `Hr`, 1,176 configurations) and `P2D0..11.lean`
   (pendant lemma P2, 12 gadget classes) with the generators of `../lean-seat/`, patched to the new constants.
   A witness is searched afresh for every configuration, and the script stops if one has none;
3. writes `Lab/Erdos757/FINAL.lean` from `LowerBoundK.lean`.

Every other step of the proof is an `omega` call that Lean re-decides with the new constants.
`python3 reweight.py 32 8 7 HenningYeoW HYW LowerBoundW` produced the committed files exactly (three comments that
quote old numbers are rewritten by the script). The build needed no edit: no step failed.

Checks before the Lean run (cheap, and not needed for the proof):
- No counterexample to `32 τ ≤ 8n + 7m` among the 9,401 classes of the near-tight catalogue
  (`../../../tight/results/near_tight_classes.log.gz`); least slack 1, on the three 10-point gadget classes. The only
  classes with a leaf and slack below 3 are those three, which are exceptional.
- The table generators find a witness for all 1,176 `Hr` configurations (least doubled margin 2) and all 12 P2
  classes, also at (15, 4, 3, 0, 2).

## 8/15

The same external review proposed (15, 4, 3, 0, 2) as a second step, giving 8/15 ≈ 0.5333. We ran the same
procedure (`reweight.py 15 4 3 HYh HYh`, then `../sorryloop.py` pointed at the scratch copy, not committed).
Both table families regenerate, and exactly **three** `omega` steps fail, all in Claim 4:

| File (scratch copy of `Lab/HenningYeoK`) | Step |
| --- | --- |
| `Claim44.lean:258` | Claim 4.4, the transversal `T + s + v` of `H` built from one of `H − {v₁, v₂}` |
| `Claim46.lean:811` | Claim 4.6, the main deletion of the centre `r` from `H₃` (needs `4A + 5B ≥ 2P + S`: 31 against 32) |
| `Claim46.lean:946` | Claim 4.6 `Hs`, the deletion of a vertex of degree 3 on `S₀` |

So 8/15 is not a change of constants: the generic case of Claim 4.6 is short by 1/15, not only its edge cases.
It would need a new argument for those three steps (the review suggests using sparsity there; untested).
Everything else in the proof, including the pendant lemmas and both tables, already passes at 8/15. Any weight
strictly between the two that helps the bound also violates `5A + 8B ≥ 3P`, so there is nothing to gain by
interpolating without a new argument.
