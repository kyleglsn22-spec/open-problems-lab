# Gap 2 for list total colouring (round 2, 2026-11-29)

Noel (arXiv 2609.38417) disproved the List Total Colouring Conjecture with a gap of 1 and asked whether
`χ''_ℓ(G) ≤ χ''(G) + 1` always holds. A gap of 3 would disprove the List Edge Colouring Conjecture. This folder
is our second attempt at a gap of 2. **No gap-2 example was found.** The first attempt is described in
`ledger/list-total-colouring.md` under "Dead ends".

## What a gap-2 example must look like
These conditions follow from Noel's remark that `χ''_ℓ ≤ χ'_ℓ + 2`, assuming the List Edge Colouring Conjecture holds:
- the graph is class 2 (`χ' = Δ + 1`);
- it is Type 1 (`χ'' = Δ + 1`);
- it has lists of size `Δ + 2` with no total colouring;
- `Δ ≥ 4`, because cubic graphs are totally 5-choosable.

**New observation: our LTC-2 graphs with even `Δ` meet the first two conditions.** The graph is `Δ + 1` copies of
`K_{Δ−1,Δ}`, with one cross edge between every two copies. It is `Δ`-regular on `(Δ + 1)(2Δ − 1)` vertices. For
even `Δ` that number is odd, so the graph is overfull and therefore class 2. Its `χ''` is `Δ + 1` (Lean, PR 21).
For `Δ = 4` it has 35 vertices and 70 edges, and our Lean-checked bad lists have size 5. A SAT check confirms it
has no 4-edge-colouring. So `G_4` is a legitimate gap-2 candidate: we would need bad lists of size 6.

## Tools
- `blocks.py` is the block abstraction. Each copy of `K_{Δ−1,Δ}` is a block. A terminal `t` has state
  `(c(t), U_t)`, where `U_t` is the set of colours on `t` and its block edges. A cross edge `t t'` with list `L`
  is colourable iff `c(t) ≠ c(t')` and `L \ (U_t ∪ U_t')` is nonempty. This is exact.
- `assembly2.py` fixes the block lists and searches for cross-edge lists that make the whole graph uncolourable
  (CEGAR). Its inner check is a SAT call on the whole graph. Each colouring it finds teaches the outer solver
  "some cross edge has its list inside `U_t ∪ U_t'`".
  - Validation: `noel_assembly_check.py` takes Noel's uniform block lists and finds bad cross lists in 0.1 s.
    An independent whole-graph SAT check confirms them, and replacing the cross lists by the full palette makes
    the graph colourable again. `noel_check.py` re-derives Noel's final step from enumerated block states.
- `hunt.py` (self-test: `python3 hunt.py selftest`, about 6 s) is the list-growing search. It starts from the LTC-2
  bad lists of size 5 on `G_4`. It adds one colour at a time to a block element's list, or one slot to a cross
  edge's list, and keeps the move only if some choice of cross lists keeps the assignment bad. The score is the
  deficit: the number of missing slots over all 105 elements. The log is resumable.
  `verify_log.py` rebuilds the last logged state and re-checks it with a fresh SAT call.
- `cegar2.py` and `symcegar.py` search the whole graph exhaustively over single-omission lists (palette `Δ + 3`).
  `symcegar.py` imposes a cyclic symmetry.

## Results
1. **The list-growing search always stops at deficit 82 of 105.** Two runs (palette 6 and palette 7, logs in
   `logs/`) stopped after 23 accepted moves. Each time, exactly one block and its 4 cross edges reached size 6.
   The other four blocks and the six cross edges among them stayed at size 5. `verify_log.py` confirms that both
   final states are bad (`colourable: False`, 82 lists of size 5, 23 of size 6).
   - The floor has a reason. The four untouched blocks are a complete pattern of rigid blocks, which is exactly
     Noel's argument (four `K_{2,3}`'s in his case). One block can be fully loosened because the other four
     already force the contradiction. From that state, no single added colour keeps the assignment bad.
   - Conclusion: forcing by rigid blocks with uniform block lists cannot be pushed to gap 2 on this graph. This
     matches the round-1 argument that a block rigid at `Δ + 2` colours would have to be Type 2. (This is the
     greedy search's verdict, not a proof that no assignment with smaller deficit exists.)
2. **The whole-graph exhaustive searches are too weak to be useful.**
   - `cegar2.py` proves that `K_5` has no bad single-omission lists of size 6 from 7 colours (15 s). This agrees
     with round 1.
   - It does not finish on the complement of `C_3 ∪ C_4` (7 vertices) within 100 s.
   - It cannot rediscover Noel's own 20-vertex example (palette 5) within 100 s, nor with the cyclic symmetry
     imposed (`symcegar.py`, more than 8,000 iterations).
   - So cutting these searches into helper chunks would waste helpers' time. No helper issues were created for
     this round.
3. **Two forcing ideas fail for simple reasons:**
   - Pendant gadgets. A pendant edge at a vertex of degree `≤ Δ` meets at most `Δ` other elements, so with lists
     of size `≥ Δ + 1` it can always be coloured last. No gadget can force its colour.
   - Overfull counting. Make the edge sub-problem fail by Hall counting on an odd subgraph after the vertices are
     coloured. This needs almost every edge's remaining list to lie inside one common `Δ`-set. That pins the
     vertex colours exactly, which lists of size `Δ + 2` cannot do.

## What would be needed
A forcing gadget that works at list size `Δ + 2` without uniform block lists: a small graph with lists of size
`Δ + 2` whose colourings restrict some terminal state. In terms of the tools above, this is a block whose
realizable state set `block_states(...)` is small enough that `assembly2.py` returns `bad` for a complete
pattern. This is an idea-seat question (a new construction), not a search that helpers can run.
