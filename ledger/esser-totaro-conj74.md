# ET-1: Esser–Totaro Conjecture 7.4 fails in dimension 159

**Status:** Lean-checked (`Lab/EsserTotaro/Main.lean`), standard axioms only.

## Statement

L. Esser and B. Totaro, *Log canonical pairs with conjecturally minimal volume*, Manuscripta
Math. 175 (2024) 865–895, arXiv:2308.08034 (checked against v4, 22 May 2026), §7:

* For `n = 2r + 1`, Esser's exponents are `b_i = s_i` (Sylvester numbers) for `i ≤ r` and
  `b_{r+i} = 1 + (b_{r+1−i} − 1)² B_{r+1,r,r+2,r−1,…,r−1+i,r+2−i}` for `1 ≤ i ≤ r+1` (§3), where
  `B_{i₁⋯i_k} = b_{i₁}⋯b_{i_k} − b_{i₁}⋯b_{i_{k−1}} + ⋯ + (−1)^k`.
* `b'_{2r+1} = ½(1 + b₁⋯b_{2r} + (s₁ − 1) B_{r+1,r,…,2r,1})`, `E_{2r+1} = ½(b₁⋯b_{2r} + 1)` (7.1),
  `m'_{2r+1} = b₀ b'_{2r+1} B_{1,2r,…,r,r+1} − b₀ + 1` (7.2).
* **Conjecture 7.4.** For each `n ≥ 2`, `m'_n` and `E_n` are relatively prime. (Verified there
  for `n ≤ 30`. By their Proposition 7.3 it is equivalent to the Esser–Totaro–Wang klt
  Calabi–Yau variety of dimension `n` having index `m'_n`, i.e. to ETW's Conjecture 7.10.)

## Counterexample (not ours)

Jihao Liu, *On a conjecture of Esser, Totaro, and Wang* (note dated 21 May 2026,
<https://jihaoliu.org/notes/ET74.pdf>; Appendix B gives Python code): for `n = 159` (`r = 79`), `53 ∣ E₁₅₉` and `53 ∣ m'₁₅₉`.
The note states that the result was found by generative AI (ChatGPT) and re-verified by the
Rethlas system; Liu's Construction A.1 matches ET24's definitions above.
According to Liu's notes page, Louis Esser verified the counterexample and Totaro called it
"essentially a counterexample". (Liu's prose for Proposition B.1 swaps the labels G and T; the code,
and our values, have t₁ ≡ 34 and g₁ ≡ 46 mod 53.)

## What Lean checks

* `sylv`, `altB` (the paper's alternating sum, verbatim), the index lists, `bList`/`b` (ET24's
  inductive definition), `P`, `t1`, `g1`, all over an arbitrary commutative ring; `bprime`, `E`,
  `mprime` over `ℤ` with exact halving; `Conjecture74Odd` (the odd-`n` half of Conjecture 7.4).
* `dim3`: for `n = 3`, `b = (2, 3, 5, …)`, `b' = 19`, `E = 8`, `m' = 493`, matching ET24's
  example `V' ⊂ P⁴(18,12,5,1,1)` with a `μ₄₉₃` action.
* `map_*`: every polynomial quantity commutes with ring homomorphisms, so the huge integers
  never need to be computed; the kernel evaluates them in `ZMod 2` and `ZMod 53` instead.
* `two_dvd_P_add_one`, `two_dvd_bprime_num`: both halvings are exact at `r = 79`.
* `fiftythree_dvd_E`, `fiftythree_dvd_mprime`, `not_coprime_159`, `not_conjecture74Odd`.

Not checked: Proposition 7.3 (the link to the Calabi–Yau index) and the geometry; only the
number-theoretic Conjecture 7.4 is refuted here.

Independent check: `explorer/esser-totaro/check.py` (computes mod 106; also checks `n = 3`
exactly and `gcd = 1` for odd `n ≤ 9`).

## Novelty

First formal check we know of. The counterexample is Liu's (AI-assisted).
