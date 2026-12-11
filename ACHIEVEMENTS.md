# Achievements

A plain log of what we have done. One line per win: what we did, when, and where the proof is.
The detailed math lives in [ledger/](ledger/). Times are when the work was merged into the
main branch, in US Eastern time.

When you add an entry here, also add one to [results/results.toml](results/results.toml) and run
`python3 scripts/make_results.py`; that regenerates the one-page summary [RESULTS.md](RESULTS.md).

Words we use:
- **Lean-checked**: a computer proof checker (Lean) verified every step. No human trust needed for the logic.
- **Internal audit**: our own Auditor, who did not write the work, checked it. Outside review is still welcome.
- **Appears to be first**: we searched and found nobody who did this before, but we can't be certain.

## Log

- **2026-11-25, 8:34 AM ET.** We proved, with a computer-checked Lean proof, that the answer to
  Erdős problem #757 is at most 7/12 (the known bound was "less than 3/5"). This appears to be the
  first complete computer-checked proof of any bound for #757; the math itself uses an example from
  published work. Proof: PR #4, [UpperBound.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Erdos757/UpperBound.lean).

- **2026-11-25, 10:00 AM ET.** Our in-house Auditor checked the 7/12 proof above and the degree-4
  sensitivity result below, and signed off on both (internal audit). Proof: PR #6,
  [audits.md](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/audits.md).

- **2026-11-25, 10:01 AM ET.** We found a short, independent proof of a 2026 result by Koshta on
  "degree vs sensitivity" (Tao's problem C37) for degree 4, checked with exact arithmetic.
  **Not a first:** Pinho published a proof in October 2026, before us. Proof: PR #5,
  [explorer/c37/](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/c37/).

- **2026-11-25, 10:31 AM ET.** We proved, with a computer-checked Lean proof, that the answer to
  Erdős problem #757 is at most 4/7. At the time we started this was the best published bound
  (a better 5/9 was later found posted online, not by us). This appears to be the first
  computer-checked proof of this bound; the example set comes from Ma and Tang's paper. Our Auditor
  signed off before merge (PR #8). Proof: PR #7,
  [FourSevenths.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Erdos757/FourSevenths.lean).

- **2026-11-25, afternoon ET.** We proved in Lean that the answer to Erdős problem #757 is at
  least 9/17 ≈ 0.529 (the best known lower bound, from Ma and Tang), **conditional on one published
  theorem** (Henning–Yeo 2021, a 24-page hypergraph result that we state as an explicit assumption
  rather than prove). Every other step is computer-checked, including a fact Ma and Tang only cite
  from a 1995 paper. We have not checked whether anyone did this before. Our Auditor signed off
  (internal audit). Proof: PR #12,
  [LowerBound.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Erdos757/LowerBound.lean).

- **2026-11-25, 2:10 PM ET.** For the online 5/9 construction, we proved that its largest Sidon
  subset is at most 7 + 5K for every size K. That is the counting half of the 5/9 claim. The other
  half (the copies never interact) is still unchecked by us. We also showed by computer search that
  small building blocks of this kind (12 to 14 points) cannot beat 5/9. Internal audit: pass.
  Proof and code: PR #13,
  [explorer/erdos757/gadgets/](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos757/gadgets/).

- **2026-11-25, 4:05 PM ET.** We checked the online 5/9 construction for every size, so the answer to
  Erdős problem #757 is at most 5/9 ≈ 0.556 (previously that rested only on AI referees). The proof
  is an exact computer check that runs in about a second. Not yet in Lean. Internal audit: pass.
  The construction itself is a reader's, not ours. Proof: PR #15,
  [five_ninths_all_k.py](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos757/gadgets/five_ninths_all_k.py).
- **2026-11-25, 6:00 PM ET.** We proved in Lean that the answer to Erdős problem #757 is at most
  5/9 ≈ 0.556, for every size of the reader's construction. As far as we know this is the first
  machine-checked proof of the best known upper bound. Standard axioms only, kernel re-check passed.
  Internal audit: pass. The construction itself is a reader's, not ours. Proof:
  PR #17,
  [FiveNinths.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Erdos757/FiveNinths.lean).
- **2026-11-26, early morning ET.** New problem (Erdős #1186): colour 0..p−1 in two colours with as few
  one-colour 4-step progressions as possible. We found colourings (they use the remainder
  of x mod 44 as well as its position; correction 2026-11-26: these turn out to be a special case of
  Marquardt's position-only colourings after a change of variables, so not a new kind) with share 479/4356 ≈ 0.10996 for every large prime, below the
  best published bound 17/150 ≈ 0.11333 (Lu–Peng 2012). **Not a record:** an unrefereed online project
  (Marquardt, Nov 2026) already reached ≈ 0.10964 with a finer colouring of the same kind. Exact computer check plus a short proof;
  internal audit: pass. Proof: PR #21,
  [explorer/erdos1186/](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos1186/).
- **2026-11-25, late night ET.** We proved in Lean that no Boolean function of degree at most 4 has
  sensitivity 10 (Koshta's 2026 result on Tao's problem C37), using our short two-block argument
  instead of Koshta's 479-leaf computer search. About 230 lines, standard axioms only, kernel
  re-check passed. Stated in the normalized coefficient form. Internal audit: pass. We have not seen
  a Lean proof of this result before, but we can't be certain. The open degree-5 case
  (14 inputs) is paused: our searches narrowed it but could not settle it. Proof:
  PR #23,
  [Degree4.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/C37/Degree4.lean).
- **2026-11-26, early morning ET.** New problem (Tao's constant C44: how many inputs can a
  degree-d yes/no function really use?). We **Lean-checked** the 2018 Chiarelli–Hatami–Saks
  construction for every degree, which proves the known lower bound C44 ≥ 3/2. We found no earlier
  formal proof of it. Our computer searches (solver verdicts, not proofs) found that no "block
  composition" of known extremal pieces with up to 9 blocks (488 shapes, degrees 5 and 6) beats
  the 2018 record, so beating it needs a genuinely new building block. Not a new bound. Internal
  audit: pass. Proof: [Lab/C44/LowerBound.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/C44/LowerBound.lean),
  search: [explorer/c44/](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/c44/).
- **2026-11-26, morning ET.** We machine-checked in Lean Gao, Geroldinger, Wang and Zeng's disproof of the 1969
  van Emde Boas–Kruyswijk conjecture on the Davenport constant: there are 76 elements of the group (Z/6)^15 with no nonempty
  group of them summing to zero, one more than the conjecture allows. The counterexample is from a
  preprint by Gao, Geroldinger, Wang and Zeng posted 18–24 Nov 2026 (not ours, and not yet refereed);
  as far as we can find, ours is the first machine-checked proof of it. Standard axioms only, kernel
  re-check passed. Internal audit: pass. Proof: PR #28,
  [VanEmdeBoasKruyswijk.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Davenport/VanEmdeBoasKruyswijk.lean).
- **2026-11-26, morning ET.** We extended the Lean check of Gao, Geroldinger, Wang and Zeng's
  disproof to their whole family of examples: for every n = 6, 10, 14, … (n ≡ 2 mod 4) and every
  number of coordinates r ≥ 5n/2, Lean confirms a list of r(n−1)+1 elements of (Z/n)^r with no
  nonempty part summing to zero. So the 1969 conjecture fails for all these cases, not just one.
  The construction is theirs, and this appears to be the first machine-checked proof of it.
  Internal audit: pass. Proof: PR #31,
  [GeneralFamily.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Davenport/GeneralFamily.lean).
- **2026-11-26, about 9 AM ET.** We finished the Lean check of Gao, Geroldinger, Wang and Zeng's
  Theorem 1.1 in full, including its sharper "floor" term: for every n = 6, 10, 14, … and every
  number of coordinates r, Lean confirms a list of r(n−1) + ⌊(r−1)/(5k−1)⌋ elements of (Z/n)^r
  (k = n/2) with no nonempty part summing to zero. So the 1969 conjecture is beaten by one more
  element for every extra 5k−1 coordinates (for n = 6: by 2 from 29 coordinates, by 3 from 43).
  The construction and the "replacement" trick are theirs; this appears to be the first
  machine-checked proof of the full theorem. Internal audit: pass. Proof:
  PR #35,
  [FloorTerm.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Davenport/FloorTerm.lean).
- **2026-11-26, about 9:30 AM ET.** The Erdős #757 lower bound 9/17 ≈ 0.529 is now **Lean-checked with no
  assumptions**. We formalized the 24-page Henning–Yeo (2021) hypergraph transversal theorem that the
  earlier proof had to assume (about 7,700 lines of Lean). Along the way we found and fixed two small
  issues in the published proof (see the plan notes). So both best known bounds for #757,
  9/17 ≤ c ≤ 5/9, are now machine-checked. As far as we know this is the first formal proof of the
  Henning–Yeo bound (their Theorem 7, and the inequality of their Theorem 6; the strict case of
  Theorem 6 is proved only in a corrected, weaker form, see the plan notes). Standard axioms only, kernel re-check passed. Internal audit: pass with notes.
  Proof: PR #27,
  [Unconditional.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Erdos757/Unconditional.lean),
  [Lab/HenningYeo/](https://github.com/kyleglsn22-spec/open-problems-lab/tree/main/Lab/HenningYeo).

- **2026-11-26, 3:15 PM ET.** We gave a computer-checked Lean proof that the **List Total
  Colouring Conjecture** (Borodin–Kostochka–Woodall, Juvan–Mohar–Škrekovski, Hilton–Johnson, late
  1990s) is false. The counterexample is Noel's (arXiv 2609.38417, September 2026, found with an AI
  model): a 20-vertex graph that can be totally coloured with 4 colours, but has lists of 4 allowed
  colours per vertex and edge from which no total colouring exists. This appears to be the first formal
  proof of this disproof. Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Counterexample.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/ListTotal/Counterexample.lean).

- **2026-11-26, 5:28 PM ET.** We found a smaller counterexample to the non-abelian
  Gyarmati–Matolcsi–Ruzsa sumset inequality (a 2010 question, disproved in October 2026), and proved it
  with a computer-checked Lean proof. The smallest published four-set counterexample lives in a group of
  order 518,400; ours lives in a group of order 131,072 (almost four times smaller), and the same group also
  gives the smallest known five-set counterexample. (Smaller groups were already known for six or more sets.)
  It is a new way of building Elsholtz's "sparse template" (his Proposition 6.8), not a new mechanism. The
  published paper says no minimality is claimed and leaves open whether this template can beat 518,400. This appears to be
  the first improvement and the first formal proof of the disproof. Standard axioms only, kernel re-check passed.
  Internal audit: pass. Proof: [Counterexample.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/GMR/Counterexample.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/gmr-non-abelian.md).

- **2026-11-26, 8:36 PM ET.** We gave a computer-checked Lean proof that the **claw-free
  Schur-positivity conjecture is false** (Stanley 1998, credited to Gasharov; disproved in July 2026 by
  Prajapati and, independently, Matherne–Morales). The counterexample is a 12-vertex graph built from a
  square with two triangles and two whiskers; its "chromatic symmetric function" has a negative Schur
  coefficient (−64). Lean confirms the graph is claw-free and that no non-negative Schur expansion exists.
  This appears to be the first formal proof of this disproof. According to the paper's computer census (not
  re-checked by us), 12 vertices is the minimum. Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Counterexample.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/ClawFree/Counterexample.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/claw-free-schur.md).
- **2026-11-26, about 9 PM ET.** We gave a computer-checked Lean proof that the **Partial List
  Colouring Conjecture is false** (Albertson, Grossman and Haas, 2000; disproved in September 2026 by
  Noel, with a counterexample found by an AI model). The conjecture says: if a graph needs k colours for
  list colouring, then from any lists of ℓ < k colours you can still properly colour at least an ℓ/k share
  of its vertices. Noel's 14-vertex graph (four triangles plus two hub vertices) needs 3 colours, yet from
  his lists of 2 colours at most 9 of the 14 vertices can be coloured, short of the promised 28/3 ≈ 9.33.
  Lean checks both halves, including that every assignment of 3-colour lists works. This appears to be the
  first formal proof of this disproof. Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Counterexample.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/PartialList/Counterexample.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/partial-list-colouring.md).
- **2026-11-26, about 10 PM ET.** We answered a question raised in Noel's Partial List Colouring paper (to
  our knowledge no answer has been published): he asked for **connected** counterexamples that miss the conjecture's promise by a **large** amount (his
  own example misses by only a third of a vertex). We chain copies of his graph together, joining each copy
  to the next by a single edge at a carefully chosen vertex. With t copies (14t vertices) the graph is
  connected and still needs 3 colours, yet at most 9t vertices can be coloured from the 2-colour lists,
  against the promised 28t/3. So the shortfall grows in step with the size of the graph (n/42), and a
  known theorem (Chappell) shows a shortfall of that order is the most possible. The key new step is
  checking that each copy stays colourable when one vertex loses a colour; other joining points fail.
  Lean checks the whole infinite family. Standard axioms only, kernel re-check passed.
  Internal audit: pass.
  Proof: [Connected.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/PartialList/Connected.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/partial-list-colouring.md).
- **2026-11-26, about 11:30 PM ET (2026-11-27 UTC).** We Lean-checked the **second of the two smallest
  counterexamples** to the claw-free Schur-positivity conjecture. A computer census (Prajapati 2026) found exactly
  two bad graphs on 12 vertices; we had already checked the first (coefficient −64). This one has 21 edges and
  coefficient −40, and Wang, Zhang and Zhao showed it is also the smallest counterexample when graphs are ordered
  by edge count first (both published computer results, not re-checked by us). With this, both counterexamples
  from that census are machine-verified. Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Counterexample.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/ClawFree2/Counterexample.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/claw-free-schur.md).
- **2026-11-26, about 11 PM ET.** We showed the **Partial List Colouring Conjecture fails far more
  widely than was known**. Noel's counterexample covered one case only (graphs needing 3 colours, lists
  of 2 colours). We generalised his construction to every case of the form "graphs needing k colours,
  lists of k − 1 colours", for every k ≥ 3: for example, a 111-vertex graph needing 4 colours where lists
  of 3 colours let at most 83 vertices be coloured, short of the promised 83.25. Lean checks the whole
  infinite family at once. To our knowledge no case other than Noel's had been settled. Standard axioms
  only, kernel re-check passed. Internal audit: pass.
  Proof: [General.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/PartialList/General.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/partial-list-colouring.md).
- **2026-11-27, about 12:30–1 AM ET.** We Lean-checked the disproof of the **gap-one conjecture for equitable
  colouring of block graphs** (Dybizbański, Furmańczyk and Mkrtchyan, 2024; checked by them by computer for all
  block graphs up to 19 vertices). An equitable colouring is a proper colouring where all colour groups have almost
  the same size. The conjecture said a simple lower bound L(G) is always within one of the true minimum number of
  colours. Lauri (arXiv:2608.14517, Aug 2026) found tree-like graphs where it is off by more; we checked the
  smallest graph in his family: 32 vertices, L = 7, but 9 colours are needed. Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Counterexample.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/BlockEquitable/Counterexample.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/block-equitable.md).
- **2026-11-27, about 1 AM ET.** We showed the **List Total Colouring Conjecture fails at every size, not just
  for cubic graphs**. Noel's counterexample has maximum degree 3. We generalised it to every maximum degree
  d ≥ 3: glue d + 1 copies of a complete bipartite block together with single edges, and give each piece a
  carefully chosen list of d + 1 colours. The graph can be totally coloured with d + 1 colours, but not from
  those lists. So for every k ≥ 4 there is a graph whose total colouring number is k that is not totally
  k-choosable. Lean checks the whole infinite family. We found no published version of this (web search,
  27 Nov), but Noel mentions private discussions about extensions, so others may have it too.
  Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [General.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/ListTotal/General.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/list-total-colouring.md).
- **2026-11-27, about 2:30 AM ET.** We Lean-checked Lauri's **whole family** of block-graph counterexamples, not
  just the smallest one. For every d ≥ 2 and k ≥ 4d − 1 there is a tree-like graph where the formula L(G) says k
  colours but k + d are needed, so the formula can be off by any amount. Lean checks all of these graphs at once.
  Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Family.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/BlockEquitable/Family.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/block-equitable.md).
- **2026-11-27, about 3:30 AM ET.** We Lean-checked the disproof of the **leaf conjecture for local antimagic
  colouring of trees**. Number the edges 1, 2, 3, … and give each vertex the sum of its edge numbers; the
  conjecture said that, with a clever numbering, a tree never needs more than "number of leaves + 2" different
  sums while neighbours always differ. Brondani and França (arXiv:2610.22783, Oct 2026) built caterpillar trees
  where every numbering gives all vertices different sums, so the excess can be any size. Lean checks the whole
  infinite family. Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Family.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/LocalAntimagic/Family.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/local-antimagic.md).
- **2026-11-27, about 4:15 AM ET.** We also Lean-checked the **smallest counterexample** in the same paper: a
  43-vertex tree with 40 leaves that needs 43 different sums, three more than the number of leaves. Three
  internal vertices is the fewest any counterexample can have. Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [T3.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/LocalAntimagic/T3.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/local-antimagic.md).
- **2026-11-27, about 5:20 AM ET.** We Lean-checked the disproof of the **Chung–Graham–Spiro gap-set
  conjecture**. Split the whole numbers from 2 up into two lists ("down" and "up") by a Fibonacci rule; the
  conjecture said the two lists always have the same spacing patterns. Aliabadi (arXiv:2609.04473, Sept 2026)
  showed that five consecutive "up" numbers can span exactly 9 but five consecutive "down" numbers never can.
  Our Lean proof is fully self-contained: it re-proves the older results the paper cites, and replaces two of
  them with a new five-shift argument. Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/FibWalk/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/fib-walk-gaps.md).
- **2026-11-27, about 6:00 AM ET.** We Lean-checked the disproof of the **bipanchromatic colouring conjecture**
  of Lalou, Mbarek, Skender and Togni. Colour the points of a hypergraph so that every group sees every colour; the
  conjecture predicted the best you can do when no colour may be used only once. Novaković and Jojić
  (arXiv:2610.27133) showed that "sunflower" hypergraphs beat the prediction by an unlimited amount; the smallest
  has just 6 points. Lean checks the whole family. Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Sunflower.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Bipanchromatic/Sunflower.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/bipanchromatic.md).
- **2026-11-27, about 7:00 AM ET.** We Lean-checked the disproof of the **Bencs–Csikvári spanning-forest
  conjecture**. A spanning forest of a network is a choice of links with no closed loop; the conjecture said that
  if every point has at least 3 links, the number of spanning forests is at most the product of the link counts.
  Wu, Lu and Dong (arXiv:2611.18076, Nov 2026) showed that "complete bipartite" networks (two groups, every point
  linked to every point of the other group) break it once one group is much bigger. Lean checks a concrete
  example with 3 + 38 points and the whole infinite family. Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Counterexample.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/SpanningForests/Counterexample.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/spanning-forests.md).
- **2026-11-27, about 8:05 AM ET.** We Lean-checked the disproof of the **Chen–van der Holst–Luo–Ma conjecture
  on colouring the links of "covers" of networks**. A 3-fold cover stacks three copies of a network and rewires
  each link between the copies; the conjecture gave an exact formula for the fewest link colours some such cover
  needs. Wang (arXiv:2611.13394, Nov 2026) built a network from the famous Petersen graph where the formula says
  9 but every cyclic cover needs 10. Lean checks this for the 30-point example. Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Petersen.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/OddFoldCovers/Petersen.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/odd-fold-covers.md).
- **2026-11-27, about 7:00 PM ET.** We Lean-checked the disproof of the **Albertson–Berman conjecture** (1979),
  which says every planar network on `n` points keeps a cycle-free part on at least half its points. Cames van
  Batenburg, Goedgebeur and Jooken (arXiv:2608.23260) found a 29-point planar network where every cycle-free part
  has at most 14 points. Lean checks both halves: an exact straight-line drawing with no crossings, and the
  14-point bound. Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Counterexample.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/AlbertsonBerman/Counterexample.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/albertson-berman.md).
- **2026-11-27, about 8:00 PM ET.** We Lean-checked the disproof of **Goemans's unsplittable-flow conjecture**
  (2000). Picture shipping goods from one warehouse to several stores: the conjecture said any plan that splits
  shipments over several routes can be replaced by a plan using one route per store, without overloading any road
  by more than the largest order and without costing more. Ge, Xie, Li and Li (arXiv:2611.23244, example credited
  to Rybin) give a 7-point network where the split plan costs 58 but every allowed single-route plan costs at least
  60. Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Unsplittable.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Goemans/Unsplittable.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/goemans-unsplittable.md).
- **2026-11-27, about 9:00 PM ET.** We Lean-checked Srivastava's counterexample (arXiv:2608.15281) to the **first
  version of Mizzi's cycle conjecture on unstable graphs** (arXiv:2603.27559 v1/v2). That version said every
  "unstable" network (one whose doubled copy has unexpected symmetries) must contain loops of lengths `k` and `2k`
  for some odd `k`. A 10-point network has loops of lengths 5, 5 and 6 only. Mizzi has since narrowed the
  conjecture to networks with no symmetries at all; this example does not touch the narrowed version.
  Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Mizzi.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Unstable/Mizzi.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/unstable-graphs.md).
- **2026-11-27, about 9:30 PM ET.** We Lean-checked the disproof of the **Bougard–Joret conjecture** (J. Graph
  Theory, 2008) on the fewest links a robust network can have. A network is "4-connected" if it stays in one piece
  after removing any 3 points. The conjecture predicted the fewest links for such networks with a given number of
  points and a given largest set of mutually unlinked points; Das and Gupta (arXiv:2608.18828) showed the first part
  fails for 7 points, where the prediction is 14 links but every such network needs 15. Lean checks that 15 is
  needed. Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Basic.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/BougardJoret/Basic.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/bougard-joret.md).
- **2026-11-27, about 11:10 PM ET.** We Lean-checked the disproof of the **Hinrichs–Vybíral conjecture** (2011) on
  "positive definite" functions, which measure similarity between points in space and are used in numerical
  integration. The conjecture claimed every such function (nonnegative, bounded, equal to 1 at the origin) satisfies
  a certain lower bound for any set of points and weights. Vybíral (arXiv:2609.21733) found a function on
  7-dimensional space built from cosines where 8 points break the bound (4.4 versus the promised 4.5). Lean checks
  that this function has every required property and that the bound fails. Standard axioms only, kernel re-check
  passed. Internal audit: pass.
  Proof: [Basic.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/HinrichsVybiral/Basic.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/hinrichs-vybiral.md).
- **2026-11-28, about 1:15 AM ET.** We found and Lean-proved a **new fact about slow Fibonacci walks**: the 7-step
  gap sets of "down" and "up" integers differ. Chung, Graham and Spiro (2019) split the whole numbers into two
  families and asked whether the two families have the same spacing patterns. Published work answered this only for
  patterns of up to 4 steps (no at 4 steps, yes at 3). We show the answer is also no at 7 steps: eight consecutive
  down-integers can span exactly 17 (9 to 26), but eight consecutive up-integers never can. As far as we know this is
  the first case beyond 4 steps, and computer checks suggest many more. Standard axioms only, kernel re-check
  passed. Internal audit: pass.
  Proof: [Seven/Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/FibWalk/Seven/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/fib-walk-gaps.md).
- **2026-11-28, about 1:15 AM ET.** We Lean-checked **Mao and Zhao's theorem** (arXiv:2608.19886) that the 3-step
  gap sets of down- and up-integers are equal, both {3, 4, 5, 6, 7, 8, 10, 11, 13}, with our own proof. Standard
  axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Three/Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/FibWalk/Three/Main.lean).
- **2026-11-28, about 3:10 AM ET.** We Lean-checked **Wang's disproof of the Henning–Yeo conjecture**
  (arXiv:2608.19455). In 2012 Henning and Yeo predicted an upper limit on how many vertices of a network you need
  to "tell every link apart" (an identifying vertex cover), in terms of the number of vertices, links and the
  largest degree. Wang found a family of small networks that need more vertices than the limit allows (7 versus a
  limit of about 6.94 for the smallest, 8-vertex example). Lean checks the whole family, so the prediction fails for every largest degree from 4 up.
  Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Counterexample.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/IdentifyingCover/Counterexample.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/identifying-vertex-cover.md).
- **2026-11-28, about 4:00 AM ET.** We Lean-checked a **disproof of a computer-generated graph conjecture**
  (TxGraffiti, 2023): that in every connected network, the fewest links you can pick so that no two touch and
  no further link can be added (a minimum maximal matching) is at most the "harmonic index", a degree-weighted
  link count. Gupta (arXiv:2606.15761), after Bıyıkoğlu, showed that k triangles sharing one corner break it for
  every k ≥ 4: 4 links are needed but the index is only 3.6 for k = 4. Lean checks both exact formulas for every k.
  Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Harmonic.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Saturation/Harmonic.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/saturation-harmonic.md).
- **2026-11-28, about 5:30 AM ET.** We Lean-checked **Yavari's disproof of Teschner's bondage-number conjecture**
  (arXiv:2609.04257). The "bondage number" of a network is how many links you must cut before you need more
  "guard" vertices to watch every vertex (each guard watches itself and its neighbours). Teschner conjectured in
  1995 that this is at most 1.5 times the largest number of links at any vertex. Yavari's network has 18 vertices,
  3 links at each, and needs 6 guards. Lean checks that cutting any 4 links still leaves 6 guards enough, while
  cutting a certain 5 forces a 7th guard. So 5 cuts are needed, more than the 4.5 the conjecture allows.
  Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Bondage/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/bondage-number.md).
- **2026-11-28, about 6:30 AM ET.** We proved, with computer-checked Lean proofs, that the down- and up-integer
  spacing patterns also **differ at 8 steps and at 9 steps**. Nine consecutive up-integers can span exactly 17 (25 to
  42), and ten can span 25 (30 to 55), but down-integers never can. As far as we know these are new; published work
  stops at 4 steps and our 7-step result came earlier today. We also attacked the open question of whether this
  happens for infinitely many step counts. We did not prove it, but computer checks show a difference for every step
  count from 15 to 300, and we found where the differences come from (notes in explorer/fib-walk/valleys.md).
  Standard axioms only, kernel re-check passed. Internal audit: pass with notes (notes applied).
  Proof: [UpOnly/L8Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/FibWalk/UpOnly/L8Main.lean),
  [UpOnly/L9Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/FibWalk/UpOnly/L9Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/fib-walk-gaps.md).
- **2026-11-28, about 7:00 AM ET.** We Lean-checked **Ferudun's counterexamples to the all-n codegree conjecture
  for tight Hamiltonian cycles** (Zenodo 10.5281/zenodo.23006717). A "hypergraph" has edges that join k vertices at
  once. Rödl, Ruciński and Szemerédi (2011) conjectured that if every group of k − 1 vertices sits inside at least
  about (n − k + 3)/2 edges, then all n vertices can be arranged in a circle so that every k neighbours in a row form
  an edge. Ferudun found that this fails for small n: a 7-vertex example for k = 3 built from the
  "hemi-icosahedron", plus 8- and 9-vertex versions for k = 4 and 5. Lean checks all three. (The conjecture for
  large n is untouched.) Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/TightHamilton/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/tight-hamilton-codegree.md).
- **2026-11-28, about 8:15 AM ET.** We Lean-checked **Kwon, Park and Sano's disproof of Goddard and Henning's
  Conjecture 32** (arXiv:2611.00572). Take a map where every region is a triangle and colour its corners with
  four colours so that neighbours always differ. Goddard and Henning (2018) conjectured that you can always do this
  so that, grouping the colours into two pairs, every corner has a neighbour coloured from each pair. Kwon, Park and Sano found a
  36-corner map where this is impossible. Lean checks that the map really is a flat triangle map: it has an
  exact drawing and the right number of edges. It also checks that no such colouring exists. (Lean checks the 36-corner example; the paper's
  bigger examples for every size from 36 up are not formalized.) Standard axioms only, kernel re-check passed.
  Internal audit: pass.
  Proof: [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/TotalDomination/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/goddard-henning-total-domination.md).
- **2026-11-28, about 9:45 AM ET.** We Lean-checked **Hu's disproof of the Chow–Rimanić "lonely runner"
  conjecture for function fields** (arXiv:2608.18818). The classic lonely runner puzzle asks whether runners at
  different speeds on a circular track always leave each runner, at some moment, far from all the others. Chow and
  Rimanić (2019) studied a version where the speeds are polynomials over a finite field. In one case, their
  conjecture says you need at least 15 speeds before "at every moment, some runner is very close to the start"
  can happen at a certain closeness level. Hu found just 13 speeds (polynomials with 0/1 coefficients) that already
  do it. Lean checks all 128 cases that matter. Standard axioms only, kernel re-check passed. Internal audit: pass.
  Proof: [FunctionField.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/LonelyRunner/FunctionField.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lonely-runner-function-field.md).
- **2026-11-28, about 8:30 AM ET.** We Lean-checked **Del Pia's disproof of the Gerards–Schrijver conjecture**
  (arXiv:2611.28580), a 2007 conjecture in integer programming. It predicted exactly which "nicely behaved" matrices
  let one round of rounding cuts (the Chvátal closure) reach all whole-number solutions; Del Pia's 5 × 6 matrix
  breaks it. Lean checks that the matrix is of the right type and that the rounding cuts fall short for it. The step
  the paper does with linear-programming duality (not available in Lean's library) we did with a new shortcut that
  needs only a 9-case integer check. The paper also names **two more counterexample matrices without proofs**; we
  found data for them and proved them in Lean too, the first proofs we know of. Not in Lean: that the matrices avoid
  the conjecture's two forbidden patterns (computer-checked by us instead).
  Standard axioms only, kernel re-check passed. Internal audit: pass with notes (notes applied).
  Proof: [A6.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/EdmondsJohnson/A6.lean),
  [A6plus.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/EdmondsJohnson/A6plus.lean),
  [A7.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/EdmondsJohnson/A7.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/edmonds-johnson.md).
- **2026-11-28, about 10 AM ET.** We Lean-checked the disproof of **Sra's "quantum coupon collector" conjecture**
  (posed on MathOverflow in 2017; counterexample in arXiv:2608.29595, "GPT, the Counterexample Machine"). The
  classic coupon-collector formula gives the expected time to collect all coupons as an alternating sum of
  fractions, and it is always positive. Sra asked whether the same alternating sum stays positive when the numbers
  are replaced by positive definite matrices. It does not: six explicit 3 × 3 matrices give a sum that is negative
  in one direction. Lean checks all 63 matrix inverses involved with exact fractions. Standard axioms only, kernel
  re-check passed. Internal audit: pass with notes (notes applied).
  Proof: [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/QuantumCoupon/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/quantum-coupon-collector.md).
- **2026-11-28, about 12:30 PM ET.** We Lean-checked **Colbrook's negative answer to Problem 4.6(b) of the 2026
  Simons workshop report** (arXiv:2607.19282). The problem asks about the Nyström method, a standard way to
  approximate a big matrix by keeping only some of its columns. The hope was that each extra column helps less
  than the one before ("diminishing returns"), which would make simple greedy column choice provably good, for a
  natural class of matrices (symmetric diagonally dominant ones). Colbrook showed it fails, with a 3 × 3 example,
  and also a 4 × 4 one for the stricter reading where some column is already chosen. Lean checks both, computing
  every error exactly. Standard axioms only, kernel re-check passed. Internal audit: pass with notes (notes
  applied). Proof: [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Nystrom/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/nystrom-diminishing-returns.md).
- **2026-11-28, about 2:00 PM ET.** We Lean-checked **Knor, Sedlar and Škrekovski's disproof of the Erveš–Tepeh
  conjecture** (arXiv:2608.17851). The conjecture links two ways of measuring a network where every point has
  exactly three links: the smallest "well-covered" set of points (each point outside it touches the set, each
  point inside it touches two others in it) and the biggest set of points that forms separate loops. It said
  the first is never bigger than the second once the loops cover a bit over half the points. The 20-point
  network `H(1)` breaks it: loops reach 12 points, but every well-covered set needs 13. Lean checks all
  2^20 point sets, and also that the network is connected, so even the connected-only reading fails. Standard
  axioms only, kernel re-check passed. Internal audit: pass with notes (notes applied). Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/OneTwoDomination/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/erves-tepeh-one-two-domination.md).

- **2026-11-28, 3:09 PM ET.** We found an explicit counterexample to the Non-Cancelling Intersections
  conjecture with 505,523 elements. Wilhelm's August 2026 refutation only shows that some lattice with about 10¹⁵
  elements works, and asks how small one can be. Ours is about 2 billion times smaller, and the proof is a short
  counting argument with an explicit choice of marked points. The same idea gives 309,743 elements for the
  "left-linear" version. This appears to be the first explicit counterexample. Paper proof plus exact computer
  arithmetic, not Lean. Internal audit: pass with notes (notes applied).
  Proof: [explorer/nci/](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/nci/README.md),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/nci.md).
- **2026-11-28, about 3:15 PM ET.** We Lean-checked **Koide's counterexample to Karp's 2012 real-rootedness
  conjecture** (Conjecture 6 of arXiv:1203.1482; counterexample: figshare 10.6084/m9.figshare.34592265; first
  disproved by Kielhorn in August 2026 with a bigger example). Karp built polynomials from determinants of
  "rising factorial" series and conjectured that, for the nicest possible inputs, all their roots are real
  negative numbers. Koide's input, the coefficients of (1+z)^6 (1+18z)^3, gives a polynomial with two complex
  roots. Lean verifies the whole polynomial identity exactly and writes down a complex root explicitly.
  Standard axioms only, kernel re-check passed. Internal audit: pass with notes (notes applied). Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Karp/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/karp-rising-factorial.md).
- **2026-11-28, about 3:45 PM ET.** We Lean-checked **Pang's counterexample to Lin's multivariable matrix Young
  conjecture** (arXiv:2607.11866; conjecture: Lin 2024, Conjecture 5.1). Young's inequality is a basic
  estimate for products of numbers; Ando proved a version for two matrices, and Lin conjectured one for any
  number of matrices. Pang's example uses four simple 2 × 2 matrices (projections onto lines at 0°, 30°, 60°
  and 90°): their product is "bigger" (3√3/8 ≈ 0.65) than the conjectured bound allows (at most 0.6). Lean
  checks it with Mathlib's matrix square roots and real matrix powers. Standard axioms only, kernel re-check
  passed. Internal audit: pass with notes (notes applied). Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/MatrixYoung/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/matrix-young-lin.md).
- **2026-11-28, about 5:30 PM ET.** We Lean-checked **Chalmers' real counterexample to the Drury permanent
  conjecture** (Electron. J. Linear Algebra 42 (2026) 730–734; conjecture: Drury, published by Zhang 2016). The
  permanent is the "determinant without minus signs". Drury conjectured an inequality between the permanent of a
  positive semidefinite matrix and the permanents of its smaller pieces; Hutchinson broke it with complex numbers
  in 2017 and asked whether it holds for real matrices, which would have settled the real case of the Chollet
  conjecture. Chalmers' 8 × 8 integer matrix says no. Lean computes all the permanents involved exactly (via a
  row-expansion formula we proved, since Mathlib had none) and confirms the violation. Standard axioms only,
  kernel re-check passed. Internal audit: pass with notes (notes applied). Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/DruryPermanent/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/drury-permanent.md).
- **2026-11-28, about 6:00 PM ET.** We Lean-checked **the counterexample to Mariet and Sra's 2015 step-size
  conjecture for learning determinantal point processes** (conjecture: arXiv:1508.00792, §2; counterexample:
  Count ex Machina, arXiv:2608.29595, Theorem A.10). DPPs are probability models for picking diverse subsets;
  Mariet and Sra proved their learning update always improves the fit with step size 1 and conjectured the same
  for every larger step that keeps the matrix valid (positive definite). A 2 × 2 example with step 5 makes the fit
  worse; Lean verifies every step exactly. Caveat: under a stricter reading of "valid step" (the paper's simpler
  sufficient bound) the conjecture is still open. Standard axioms only, kernel re-check passed. Internal audit:
  pass with notes (notes applied). Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/DppStep/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/dpp-feasible-step.md).


- **2026-11-28, evening ET.** The explicit 505,523-element counterexample to the Non-Cancelling
  Intersections conjecture (3:09 PM entry) is now fully Lean-checked: the lattice itself, its Möbius values, Wilhelm's
  signed-count and blocking-gadget lemmas, the reduction to the marked plane, and our counting argument. The Lean
  theorem says the conjecture (every finite lattice has a winning da-tree) is false. This appears to be the first
  formal proof that the conjecture fails (in Wilhelm's lattice form; the link to the original set-family
  form is checked by hand and by computer, not in Lean). Internal audit: see the ledger.
  Proof: [Lattice.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/NCI/Lattice.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/nci.md).

- **2026-11-28, about 8:15 PM ET.** We Lean-checked **the counterexample to TxGraffiti–Davila Conjecture 9 on
  zero forcing and domination** (conjecture: Davila, arXiv:2406.19231v2, §4; counterexample: Demonstrandum,
  artifacts repository, 2026). Zero forcing is a "spreading" game: start with some blue vertices; a blue vertex
  with exactly one non-blue neighbour turns that neighbour blue. The conjecture said that for connected cubic
  diamond-free graphs, the fewest starting vertices needed is at most the domination number plus 2. A 14-vertex
  graph (two `K₃,₃`'s with a subdivided edge each, joined by a bridge) needs 7 but has domination number 4. Lean
  proves this, using "forts" (vertex sets the spreading can never enter unless one starts there). Standard axioms
  only, kernel re-check passed. This appears to be the first formal proof. Internal audit: pass with notes (notes
  applied). Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/ZeroForcing/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/davila-conj9-zero-forcing.md).

- **2026-11-28, about 8:45 PM ET.** We Lean-checked **the counterexample to Koch and Narayan's 2025 edge bound
  for bipartite graphs with a unique minimum dominating set** (conjecture: arXiv:2511.01719v1, Conjecture 1;
  counterexample: Demonstrandum, artifacts repository, 2026). A dominating set is a set of vertices that touches
  every other vertex; the conjecture gave a formula for the most edges such a graph can have when the smallest
  dominating set is unique. A 13-vertex bipartite graph has a unique smallest dominating set of size 4 and 22
  edges, one more than the formula's 21. Lean proves this under both readings of a likely typo in the formula.
  Standard axioms only, kernel re-check passed. This appears to be the first formal proof. Internal audit: pass
  with notes (notes applied). Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/KochNarayan/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/koch-narayan-unique-domination.md).

- **2026-11-28, about 9:15 PM ET.** We Lean-checked **the counterexample to Solubilizer Conjecture A.1**, an
  AI-generated group theory conjecture (arXiv:2412.16177v1, NeurIPS 2024 MATH-AI workshop; counterexample:
  Demonstrandum, artifacts repository, 2026). It fails already in the 60-element group A₅. Honest weight: this
  follows quickly from known results about simple groups, so the new part is only the machine-checked proof.
  Standard axioms only, kernel re-check passed. Internal audit: pass with notes (notes applied). Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Solubilizer/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/solubilizer.md).
- **2026-11-28, evening ET.** We shrank our counterexample to the Non-Cancelling Intersections conjecture from
  505,523 to **238,331 elements**, fully Lean-checked (in Wilhelm's lattice form, as before). The new lattice, a variant of Wilhelm's, is built on a finite projective plane with
  3,783 points instead of a flat grid, and the proof uses a sharper count that looks at two pieces of the tree at
  once. The published bound (Wilhelm, 2026) was about 10¹⁵ elements with no explicit example. This appears to be the
  smallest known explicit counterexample. Internal audit: pass with notes (notes applied).
  Proof: [PG/Lattice.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/NCI/PG/Lattice.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/nci.md).

- **2026-11-28, about 10:30 PM ET.** We Lean-checked **the counterexample to Noga Alon's 2008 graph
  coupon-collector conjecture** (conjecture: Alon, Discrete Math. 308 (2008), §6 Remark 3; counterexample: Deng
  and Wang, arXiv:2611.11345, eq. (21)). In this game, each step picks a random vertex, which then "collects" one
  of its uncollected neighbours at random; the question is how long collecting everything takes on average. Alon
  guessed that, among graphs where every vertex has the same number of neighbours, groups of triangles take the
  longest. Lean computes both averages exactly: three triangles take 11167019/705600 ≈ 15.83 steps, but a 4-cycle
  plus a 5-cycle takes ≈ 16.12. Standard axioms only, kernel re-check passed. This appears to be the first formal
  proof. Internal audit: pass with notes (notes applied). Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/AlonCoupon/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/alon-coupon-collector.md).
- **HC-5: the Hessian conjecture fails in five variables, checked in Lean** (2026-11-29). The Hessian conjecture
  says that if a polynomial's "curvature determinant" (its Hessian determinant) is a nonzero constant, then its
  gradient never sends two different points to the same place. Meng and Yang (arXiv:2607.22198, July 2026) found a
  five-variable polynomial of degree 14 whose Hessian determinant is exactly 128, yet whose gradient sends
  (1, −3/2, 0, 0, 0) and (−1, 3/2, 0, 0, 0) to the same point. Their proof was by hand plus Python scripts; Lean now
  checks the whole thing. Standard axioms only, kernel re-check passed. This appears to be the first formal proof.
  Internal audit: pass with notes (notes applied). Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Hessian/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/hessian-conjecture.md).

- **2026-11-29, about 4 AM ET.** We proved, with a computer-checked Lean proof, that four colours can
  force five single-colour paths on every complete graph with 64 or more vertices. This disproves
  Gyárfás's 1989 path-partition conjecture for four colours. Liu and Wu disproved it this month starting
  at 118 vertices; we got down to 64 using their building block with new sizes. Internal audit passed.
  This appears to be first. Proof: PR #161,
  [FourColour.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/PathPartition/FourColour.lean).
- **GMM-1: the Gravier–Maffray–Mohar clique-partition conjecture (2003) is false, checked in Lean** (2026-11-29). The
  conjecture predicted the best way to hand out colour lists on a graph so that colourings use as few different sets
  of colours as possible: split the graph into groups of mutually linked points and give each group its own colours.
  A 2026 paper (arXiv:2611.07924) found a 20-point graph (five groups of four, arranged in a ring) where overlapping
  lists do better: at most 47,129,212,243,960 colour sets, against at least 76,882,596,160,500 for every group split.
  Lean checks both bounds. Standard axioms only. This appears to be the first formal proof. Internal audit: pass with
  notes (notes applied). Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/CliquePartition/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/clique-partition.md).

- **2026-11-29, about 8 AM ET.** We proved, with a computer-checked Lean proof, that four colours can
  force eight single-colour paths on the complete bipartite graph K_{n,n} for every n of 48 or more. This
  disproves Pokrovskiy's bound of 2r − 1 = 7 paths for four colours from n = 48 on. Liu and Wu showed it this
  month from n = 60; we split each of their 5-vertex blocks into 3 + 1 vertices with swapped colours, so 4
  vertices per block are enough. Internal audit passed. This appears to be first. Proof: PR #251,
  [Bipartite.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/PathPartition/Bipartite.lean).
- **LOV-1: Lovász's 1975 hypergraph matching conjecture is false for r = 3, checked in Lean** (2026-11-29). Lovász
  guessed that in every "3-partite" hypergraph (a structure where each link joins three points, one from each of three
  groups) you can always delete 2 points and lower the maximum number of non-overlapping links. Abiad, Garbe, Povill
  and Spiegel (2025) showed a 33-point example built from the generalized Petersen graph GP(11, 2) where no choice of
  2 points works; Lean now checks it completely. Standard axioms only, kernel re-check passed. This appears to be the
  first formal proof. Internal audit: pass with notes (notes applied). Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/LovaszRyser/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lovasz-matching.md).

- **2026-11-29, about 8 AM ET.** We proved in Lean the exact values f(20) = 12 and f(22) = 13 for Erdős
  problem #757: every 20-point (4,5)-set has a Sidon subset of 12 points (22 points: 13), and these numbers
  cannot be improved. These two values were already found by others with computer searches (hturcotte1/Erdos-757,
  Salavatov); our proof is a short different argument from the Henning–Yeo theorem, and it is the first Lean
  proof we know of. Internal audit passed. Proof: PR #276,
  [ExactValues.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Erdos757/ExactValues.lean).

- **FH-1: the Fasi–Higham positivity conjecture is false, checked in Lean** (2026-11-29, about 10 AM ET). Fasi and
  Higham (2019) guessed that a certain power series used to compute the matrix exponential (the reciprocal of a Padé
  denominator) always has positive coefficients when its degree m is odd. Scardino (arXiv:2610.39051, October 2026)
  found exact negative coefficients; Lean now checks all three of his, plus a fourth one we found with a smaller
  parameter (k = 42 instead of 45 for m = 9). The practically important "diagonal" case k = m is still open. Standard
  axioms only. This appears to be the first formal proof. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/FasiHigham/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/fasi-higham-pade.md).
- **CV-1: a 1980 question of Calvert and Vamanamurthy answered "no" for quartics in three variables, checked in Lean**
  (2026-11-29, about 10 AM ET). They asked whether a polynomial whose only flat point is a local low point must have its
  lowest value there. Aduén (arXiv:2611.02068, November 2026) gave p = y² + (1 + y)z² + (z − x(1 + y))²: its only
  critical point is the origin, a local minimum with value 0, yet p(3, −2, −3) = −5. Lean checks all of it. Standard
  axioms only. This appears to be the first formal proof. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/CalvertVamanamurthy/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/calvert-vamanamurthy.md).
- **VN-1: Volčič's rank Nullstellensatz conjecture is false, checked in Lean** (2026-11-29, about 10 AM ET). Volčič
  (2025) guessed that a noncommutative polynomial g lies in the ideal generated by f exactly when, for matrices of every
  size, the rank of g is at most a constant times the rank of f. Yan and Yang (arXiv:2610.01804, October 2026) showed
  that f = xy − 1 and g = yx − 1 always have equal rank but g is not in the ideal of f (shift operators on an infinite
  sequence space satisfy xy = 1 but not yx = 1). Lean checks both parts. Standard axioms only. This appears to be the
  first formal proof. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Volcic/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/volcic-rank-nullstellensatz.md).
- **MC-1: Mouchet's eight-point "angular energy" conjecture is false, checked in Lean** (2026-11-29, about 10:30 AM
  ET). Mouchet (2006) predicted the largest possible sum of the cosines of all triangle angles formed by 8 points in
  space: an exact number C₀ ≈ 79.5010779, reached by a square antiprism. Zhao (arXiv:2610.03207, October 2026) found
  a better antiprism. Our Lean proof uses our own configuration with exact fraction coordinates (two squares, one
  turned by an angle from the Pythagorean triple 4059, 4060, 5741), which beats C₀ by about 0.000002, slightly more than
  the paper's example. Standard axioms only. This appears to be the first formal proof. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Mouchet/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/mouchet-eight-point.md).
- **BS-1: a Berndt–Straub conjecture about roots of "Ramanujan polynomials" is false, checked in Lean** (2026-11-29,
  about 10:30 AM ET). Berndt and Straub conjectured that certain polynomials built from Bernoulli numbers twisted by a
  real Dirichlet character always have their nonzero roots on the unit circle. Pathak (arXiv:2610.18065, October 2026)
  showed that for the quadratic character mod 163, S₆ = (21322561 x⁴ + 64310700 x² + 21322561)/12 has a root of size
  about 1.62. Lean computes the twisted Bernoulli numbers from scratch and checks the root. Standard axioms only. This
  appears to be the first formal proof. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/BerndtStraub/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/berndt-straub-zeros.md).
- **BK-1: Becker's conjecture on products of sums of cubes fails as stated, checked in Lean** (2026-11-29, about
  10:30 AM ET). The conjecture (as recorded by Shapiro) says that writing (x₁³ + x₂³ + x₃³)(y₁³ + y₂³ + y₃³) as a sum of
  cubes of rational functions needs at least 3 × 3 = 9 cubes. Huang, Liu, Lu and Tang (arXiv:2611.11750, November 2026)
  noticed that 4 cubes are enough, from (P − 1)³ + (P + 1)³ − 2P³ = 6P. Lean checks the identity. Elementary; the
  "real numbers" spirit of the question is untouched (see ledger). Standard axioms only. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Becker/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/becker-diagonal-compositions.md).
- **LW-1: Lin–Wimmer's rank conjecture for Roth's similarity theorem is false, checked in Lean** (2026-11-29, about
  10:50 AM ET). Lin and Wimmer (2011) guessed that two ways of measuring how far the matrix equation AX − XB = C is
  from being solvable always give the same number. Shi, Zhang and Zhang (arXiv:2609.07113, September 2026) found 3 × 3
  matrices where one measure is 2 and the other is 1. Lean checks both halves over the rationals. Standard axioms
  only. This appears to be the first formal proof. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/LinWimmer/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lin-wimmer-rank.md).
- **LV3: three, and five, nested boom-bust cycles in small food webs, computer-certified** (2026-11-29, about 11 AM
  ET). We study how many limit cycles (self-sustained population oscillations) a 3-species Lotka–Volterra community
  can have around one coexistence point, separately for each ecological interaction pattern. In an omnivory web
  (consumer eats resource, omnivore eats both), we certify a weak focus of order 3, which means 3 small nested cycles;
  the best published count for omnivory we found is 2. In a web where one species has two mutualist partners that
  compete with each other, we certify order 5, which means 5 cycles. Ball-arithmetic certificates (Krawczyk test).
  Not Lean. We also independently re-certified the four weak-focus certificates of the 8-cycle competitive preprint
  arXiv:2611.29524. Internal audit: pass. Proof:
  [certificates and code](https://github.com/kyleglsn22-spec/open-problems-lab/tree/main/explorer/lv3-limit-cycles),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **DC-1: Deaconescu's "half the elements" conjecture is false, checked in Lean** (2026-11-29, about 11:15 AM ET).
  Deaconescu (Kourovka Notebook 21.43) guessed that a finite group in which at least half of the elements share the
  same order must be soluble (built from abelian layers). McCulloch and Lee (arXiv:2602.19340, 2026) showed this fails
  for order 6. Our Lean proof uses the explicit group S₅ × C₆³: 13482 of its 25920 elements have order exactly 6, yet
  it contains the non-soluble group S₅. Standard axioms only. This appears to be the first formal proof. Internal
  audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Deaconescu/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/deaconescu-same-order.md).
- **LV3-5: seven nested boom-bust cycles in a plant–two-mutualists web, computer-certified** (2026-11-29, about
  11:10 AM ET). In the 3-species Lotka–Volterra web where a plant depends on two mutualist partners that compete with
  each other, we certify a weak focus of order 7, so 7 small limit cycles around one coexistence point. The best known
  for three competitors is 8 (arXiv:2611.29524). A helper search independently found another order-7 point.
  Ball-arithmetic certificate, not Lean. Internal audit: pass, including an independent simulation of the flow. Proof:
  [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/tri03_order7.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **LV3-6: eight nested cycles in a mutualism-plus-predation web, computer-certified** (2026-11-29, about 11:20 AM ET).
  In the 3-species Lotka–Volterra web where species 1 is a mutualist of species 2 and 3, and 2 eats 3, we certify a
  weak focus of order 8, so 8 small limit cycles around one coexistence point. As far as we can find, this is the
  first time 8 cycles have been shown in a 3-species Lotka–Volterra web that is not purely competitive (the best we
  found published for webs with predation or mutualism was 2). It matches the largest count known for any 3-species
  system (8, for competitors: arXiv:2611.29524). Found by
  a helper search. Ball-arithmetic certificate, not Lean. Internal audit: pass, including an independent simulation. Proof:
  [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/tri10_order8.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **LV3-7: four nested cycles for two predators competing for one prey, computer-certified** (2026-11-29, about 11:35 AM ET).
  In the 3-species Lotka–Volterra web where two predators share one prey and also compete directly, we certify a
  weak focus of order 4, so 4 small limit cycles around one coexistence point. We found no published count for this
  web. Caveat: the certified point is extreme, and both predators have outside food. Found by a helper search.
  Ball-arithmetic certificate, not Lean. Internal audit: see ledger. Proof:
  [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/tri06_order4.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **LV3-15 (merged as "LV3-9" in PR 404): five nested cycles for two predators competing for one prey, computer-certified** (2026-11-29, about 12:10 PM ET).
  In the same web as LV3-7 (two predators sharing one prey and competing directly) we certify a weak focus of order 5,
  so 5 small limit cycles around one coexistence point, one more than LV3-7. Found by a helper search (#391) and
  re-certified by the second Auditor at two larger settings. Ball-arithmetic certificate, not Lean. Proof:
  [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/tri06_order5_cand.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **LV3-16 (merged as "LV3-10" in PR 404): five nested cycles in the omnivory web, computer-certified** (2026-11-29, about 12:15 PM ET).
  In the 3-species omnivory web (a resource, a consumer, and an omnivore that eats both) we certify a weak focus of
  order 5, so 5 small limit cycles around one coexistence point. Our earlier runs stopped at 3 and we had guessed that
  was the maximum, so this disproves that guess. Caveat: the point is extreme (entries from 0.03 to 1853; both
  predators are obligate and the resource has a very large growth rate). Found by a helper search (#392) and
  re-certified by the second Auditor at four settings. Ball-arithmetic certificate, not Lean. Proof:
  [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/tri14_order5_cand.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **LV3-8: six nested cycles in a mutualism-competition-predation web, computer-certified** (2026-11-29, about 11:35 AM ET).
  In the 3-species Lotka–Volterra web where species 1 and 2 are mutualists, 1 eats 3, and 2 and 3 compete, we
  certify a weak focus of order 6, so 6 small limit cycles around one coexistence point. Found by a helper search.
  Ball-arithmetic certificate, not Lean. Internal audit: see ledger. Proof:
  [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/tri05_order6.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **LV3-9 to LV3-12: four more food-web modules mapped, computer-certified** (2026-11-29, about 11:50 AM ET).
  Certified weak foci in 3-species Lotka–Volterra webs: 6 small limit cycles where 1 eats 2 and all other pairs
  compete (tri02); 5 where one predator eats two mutualist prey (tri13); 4 for one predator with two competing prey
  (tri08); 3 in the intransitive predation loop (tri15). Found by helper searches. Ball-arithmetic certificates, not Lean. Internal audit: see ledger. Proof:
  [certificates](https://github.com/kyleglsn22-spec/open-problems-lab/tree/main/explorer/lv3-limit-cycles/certs),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **LV3-13, LV3-14: six nested cycles in two more mutualism-predation webs, computer-certified** (2026-11-29, about 12:10 PM ET).
  Certified weak foci of order 6, so 6 small limit cycles, where 1 and 2 are mutualists, 3 eats 1, and 2 and 3
  compete (tri04), and where 1 and 2 are mutualists, 1 eats 3, and 3 eats 2 (tri12). Both points have moderate
  parameter values. Found by helper searches. Ball-arithmetic certificates, not Lean. Internal audit: see ledger.
  Proof: [certificates](https://github.com/kyleglsn22-spec/open-problems-lab/tree/main/explorer/lv3-limit-cycles/certs),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **LV3-17, LV3-18: seven nested cycles when one predator eats two mutualists, and the tri11 web mapped** (2026-11-29, about 12:20 PM ET).
  In the 3-species Lotka–Volterra web where one predator eats two prey species that are mutualists of each other, we
  certify a weak focus of order 7, so 7 small limit cycles, at moderate parameter values (up from 5). In the web
  where two mutualists both eat a third species we certify order 6. Found by helper searches. Ball-arithmetic
  certificates, not Lean. Internal audit: see ledger. Proof:
  [certificates](https://github.com/kyleglsn22-spec/open-problems-lab/tree/main/explorer/lv3-limit-cycles/certs),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **LV3-19, LV3-20: seven nested cycles in two more food webs, computer-certified** (2026-11-29, about 12:35 PM ET).
  Certified weak foci of order 7, so 7 small limit cycles, where 1 and 2 are mutualists, 3 eats 1, and 2 and 3
  compete (tri04, moderate parameters, found by a helper search), and where two mutualists both eat a third species
  (tri11, reached by continuing from the order-6 point). Ball-arithmetic certificates, not Lean. Internal audit: see
  ledger. Proof: [certificates](https://github.com/kyleglsn22-spec/open-problems-lab/tree/main/explorer/lv3-limit-cycles/certs),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **LV3-29: six nested cycles for two predators sharing one prey** (2026-11-30, about 4:10 AM ET).
  In the 3-species Lotka–Volterra web where two competing predators share one prey, we certify a weak focus of
  order 6, so 6 small limit cycles (up from 5), with all three species able to grow on their own. Found by the
  helper searches (issue #699, run by Ben Bailey (RocketSloth)); certified by the third Auditor and reproduced by the maintainer. Ball-arithmetic
  certificate, not Lean. Internal audit: pass. Proof:
  [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/tri06_order6.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **LV3-28: seven nested cycles in a mild predation-and-competition web** (2026-11-29, about 8:50 PM ET).
  In the 3-species Lotka–Volterra web where 1 eats 2, 2 eats 3, and 1 and 3 compete, we certify a weak focus of order 7,
  so 7 small limit cycles (up from 6), with every species able to grow on its own and every interaction strength
  between 0.18 and 1.76. Found by the helper searches (issue #696), helper team incl. Ben Bailey (RocketSloth); reproduced and re-certified by the maintainer.
  Ball-arithmetic certificate, not Lean. Internal audit: pass. Proof:
  [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/tri07_order7.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **LV3-27: eight nested cycles when one predator eats two mutualists** (2026-11-29, about 8:20 PM ET).
  In the 3-species Lotka–Volterra web where species 1 eats both 2 and 3, and 2 and 3 help each other, we certify a
  weak focus of order 8, so 8 small limit cycles (up from 7). Six of the 16 three-species webs now reach 8.
  Found by the helper searches (issue #692), helper team incl. Ben Bailey (RocketSloth); reproduced and re-certified by the maintainer. Ball-arithmetic
  certificate, not Lean. Internal audit: pass. Proof:
  [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/tri13_order8.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **LV3-26: seven nested cycles in a web of two mutualists and a predation link each way** (2026-11-29, about 8:20 PM ET).
  In the web where 1 and 2 are mutualists, 1 eats 3 and 3 eats 2, we certify a weak focus of order 7, so 7 small
  limit cycles (up from 6). Caveat: here the mutualism would run away on its own (see LV3-V2), so the cycles do not
  come with every species persisting. Found by the helper searches (issue #697), helper team incl. Ben Bailey (RocketSloth); reproduced and re-certified by the
  maintainer. Ball-arithmetic certificate, not Lean. Internal audit: pass. Proof:
  [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/tri12_order7.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **LV3-25: eight nested cycles around a species that depends on two competing partners** (2026-11-29, about 7:45 PM ET).
  In the 3-species Lotka–Volterra web where species 1 is a mutualist of both 2 and 3 and those two compete (for example
  a plant that needs two rival pollinators), we certify a weak focus of order 8, so 8 small limit cycles (up from 7).
  Here species 1 cannot grow on its own, so it is an obligate mutualist. Five of the 16 three-species webs now reach 8.
  Found by the helper searches (issue #686), helper team incl. Ben Bailey (RocketSloth); reproduced and re-certified by the maintainer. Ball-arithmetic
  certificate, not Lean. Internal audit: pass. Proof:
  [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/tri03_order8.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **LV3-V1 to V3: which food webs can cycle forever with every species persisting** (2026-11-29, about 6:10 PM ET).
  Of the 18 kinds of 3-species web that can oscillate, 15 can have a stable cycle that the community returns to after
  a disturbance, with no species going extinct or exploding (permanence). This includes the two smallest possible
  webs: a predator eating one of two competitors, and a competitor that also eats a third species. The other 3 (two
  mutualists joined to a third species only by predation) can only oscillate when the mutualism would run away on its
  own (for tri12, proved for cycles born at a Hopf point). Also a "role table" for restoration: which newcomer roles can make a pair of species cycle. Proofs plus
  ball-arithmetic certificates; internal audit: pass. Proof:
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-cycle-forever.md).
- **LV3-24: eight nested cycles in a mutualism, predation and competition web, the mildest of our 8s** (2026-11-29, about 5:50 PM ET).
  In the 3-species Lotka–Volterra web where 1 and 2 are mutualists, 3 eats 1, and 2 and 3 compete, we certify a weak
  focus of order 8, so 8 small limit cycles (up from 7). Every interaction strength is between 0.27 and 1.97 and all
  three species can grow on their own. Four of the 16 three-species webs now reach 8. Found by a helper search;
  re-certified by the maintainer. Ball-arithmetic certificate, not Lean. Internal audit: see ledger. Proof:
  [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/tri04_order8.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **LV3-23: eight nested cycles when a predator and its prey both compete with a third species** (2026-11-29, about 2:15 PM ET).
  In the 3-species Lotka–Volterra web where 1 eats 2 and species 3 competes with both, we certify a weak focus of
  order 8, so 8 small limit cycles (up from 6), as many as the free parameters can tune. As far as we can find, this is
  the first 8 in a web that mixes predation with competition, and it sits at mild parameter values (all interaction
  strengths between 0.31 and 4, all species able to grow on their own). Found by a helper search; re-certified by the
  maintainer. Ball-arithmetic certificate, not Lean. Internal audit: see ledger. Proof:
  [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/tri02_order8.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **LV3-22: six nested cycles in the last unmapped food web; all 16 three-species webs now have a certified count** (2026-11-29, about 1:40 PM ET).
  In the 3-species Lotka–Volterra web where 1 eats 2, 2 eats 3, and 1 and 3 compete, we certify a weak focus of order 6,
  so 6 small limit cycles, at moderate parameter values where all three species can grow on their own. This was the
  last of the 16 interaction patterns without a certified count. Found by a helper search; re-certified by the
  maintainer. Ball-arithmetic certificate, not Lean. Internal audit: see ledger. Proof:
  [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/tri07_order6.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **LV3-21: five nested cycles for one predator eating two competing prey** (2026-11-29, about 1:25 PM ET).
  In the 3-species Lotka–Volterra web where one predator eats two prey that compete with each other, we certify a
  weak focus of order 5, so 5 small limit cycles (up from 4), at a milder point than before: an obligate predator,
  and both prey able to grow on their own. Found in helper logs and certified by the second Auditor; re-certified by
  the maintainer. Ball-arithmetic certificate, not Lean. Internal audit: see ledger. Proof:
  [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/tri08_order5.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-limit-cycles.md).
- **2026-11-29, 11:45 AM ET.** By exhaustive computer search we showed that no cubic graph with at most 52
  vertices is a counterexample to Erdős problem #64 ($1000 prize): every such graph has a cycle of length 4, 8 or
  16. Correction (2026-12-02 review): the best published exhaustive cubic search reached 48 vertices
  (Ducoffe–Dumitru, arXiv:2609.28594, Sep 2026), and an unpublished computation of Markström (quoted by Exoo) already
  gives the same 52, so this is the first public, logged version of that bound rather than a new one. Internal
  audit: pass with notes (up to 50 vertices; 52 used the same audited code). Proof: PR #318,
  [search and logs](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos64/README.md).
- **KN-1732: Kourovka Notebook Problem 17.32 answered "no", checked in Lean** (2026-11-29, about 11:35 AM ET). The
  question asked whether a Cayley–Hamilton-style rule holds in free groups: if w, φ(w), …, φⁿ(w) generate the free group
  on n letters, do the first n of them already suffice? Ionin and Semidetnov (arXiv:2608.29219, August 2026) showed it
  fails for n = 2 with w = xy, φ(x) = yx, φ(y) = x. Lean checks that the three words generate and that the first two do
  not (they all land in a small subgroup after mapping to the 6-element group S₃). Standard axioms only. This appears to
  be the first formal proof. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/FreeGroupCH/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/kourovka-17-32-free-group.md).
- **2026-11-29, about 1 PM ET. LV3-B1: mutualist food webs never cycle.** We proved that three species which all help
  each other (or two mutualists that both compete with a third) can never fall into boom–bust cycles of any size when
  every species is self-limited, whatever the growth rates. This is the first proved upper bound (maximum 0) in our
  3-species limit-cycle map; every other entry is a lower bound. Written proof, not Lean. Internal audit: pass after
  one hypothesis fix. Novelty not established (may be folklore). Proof: PR #429,
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-balanced-no-cycles.md).
- **2026-11-29, about 1 PM ET. RS-2: lifting a "perfect" scrambler to a bigger number system.** Rønjom and Sandrib
  (Cryptography and Communications, 2026, Conjecture 2) conjectured that an APN permutation of the field with 2^m
  elements (the most differentially uniform kind of S-box used in block ciphers) can never be lifted to a permutation of
  the Galois ring GR(2^k, m), k > 1. Bartoli and Stănică (arXiv:2608.30808) disproved this. Lean checks their m = 5
  example: F = x + x² + x³ + x⁹ + x¹⁰ + x¹⁸ + x²⁴ permutes all 1024 elements of GR(4,5) (checked directly, without the
  Hensel-type criterion), while its reduction mod 2 is an APN permutation of the 32-element field. Standard axioms
  only. The only earlier formal check covered just the finite-field form. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/RonjomSandrib/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/ronjom-sandrib-galois-lift.md).
- **2026-11-29, 10:51 AM ET.** We settled f(25) = 15 for Erdős problem #757: no set of 25 real numbers in which
  every 4 points have 5 different distances can have a largest Sidon subset of only 14. This size was listed as open.
  With it, our "rule A" (9τ ≤ 3n + m, which would make 5/9 the exact answer) holds for every such set of at most 27
  points. Computer proof with our own independent engine (it reproduces all 144 published cell lists of an outside
  project exactly); it used the outside inequality I11 (hturcotte1/Erdos-757), which we re-verify ourselves in a
  follow-up. Internal audit: pass (including a full rerun and an independent realisability check).
  Proof: PR #312, [cell25/README.md](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos757/cell25/README.md).
- **2026-11-29, about 1:30 PM ET. LV3-B2: exactly which 3-species food webs can oscillate.** We sorted all 30 kinds
  of 3-species web (every mix of competition, mutualism, predation or no link, all species self-limited). 12 can
  never cycle, proved for any strengths and growth rates; the other 18 can, each with a computer-certified limit
  cycle (five new, including a predator eating one of two competitors). Internal audit: pass. Novelty not
  established. Proof: PR #438,
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-which-webs-cycle.md).
- **2026-11-29, about 3:10 PM ET. Erdős #757, claim 757-13: rule A holds for every set of up to 28 points, on our own
  code alone.** We re-checked the outside inequality I11 (11τ ≤ 3n + 2m) with our own engine for every size up to
  28 points (all 59 cases where it could fail are empty; 28 points is one size past what the outside project claims).
  So f(25) = 15 no longer depends on outside work, and rule A (which would make 5/9 the exact answer) holds for every
  set of at most 28 points. We also found Q8, an 8-point pattern of progressions that no such set can contain, with
  an exact 729-case certificate; every pattern rejected in the f(25) proof contains it. Internal audit: pass
  (independent rerun identical for n ≤ 27; independent Q8 checker agrees). Proof: PR #351,
  [cell25/README.md](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos757/cell25/README.md),
  [Q8.md](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos757/census/Q8.md).
- **2026-11-29, about 5:30 PM ET. LV3-P4: 4 limit cycles in the last two-link web.** Two competitors, one of which
  is eaten by a third species (all self-limited), can have a weak focus of order 4, so 4 small limit cycles. With this,
  all four two-link webs that can oscillate have certified counts (6, 5, 5, 4). Found by a helper search.
  Computer-certified (ball arithmetic); internal audit: see ledger. Proof:
  [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/path_C_eaten_order4.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-which-webs-cycle.md).
- **2026-11-29, about 3:50 PM ET. LV3-P3: 6 limit cycles in a web with only two links.** Two mutualists, one of
  which is eaten by a third species (all self-limited), can have a weak focus of order 6, so 6 small limit cycles: the
  most our certification method can reach in a two-link web. Caveat: all three species are obligate (none grows on
  its own). Found by a helper search. Computer-certified (ball
  arithmetic); internal audit: see ledger. Proof: [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/path_M_eaten_order6.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-which-webs-cycle.md).
- **2026-11-29, about 3:45 PM ET. LV3-P2: 5 limit cycles in a second two-link web.** Two competing species, one of
  which also eats a third (all self-limited), can have a weak focus of order 5, so 5 small limit cycles, with all three
  species able to grow on their own. Found by a helper search. Computer-certified (ball arithmetic); internal audit:
  see ledger. Proof: [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/path_C_eats_order5.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-which-webs-cycle.md).
- **2026-11-29, about 3 PM ET. HQ-1: a "self-similar" structure where cycle lengths don't line up.** A quandle is a
  set with an operation that behaves like conjugation (it models knot colourings). Hayashi (Comm. Algebra 2013,
  Conjecture 1.1) conjectured that in every finite connected quandle, each cycle length of the map R_x divides the
  longest one. E. Graham (arXiv:2611.00856, Nov 2026, AI-assisted, unrefereed) proposed a connected quandle of order
  1890 with cycle lengths 60, 84, 140, 210. Lean now proves it is a counterexample (60 does not divide the longest
  length 210), without enumerating the 1890 points: an induction over the generating group plus small kernel checks.
  Standard axioms only. First formal check we know of. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Hayashi/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/hayashi-quandle-profile.md).
- **2026-11-29, about 3:00 PM ET. LV3-P1: 5 limit cycles in a web with only two links.** Two mutualists, one of
  which eats a third species (all self-limited), can have a weak focus of order 5, so 5 small limit cycles. These
  are the simplest webs that can oscillate at all. Computer-certified (ball arithmetic), internal audit: pass.
  Proof: PR #546, [certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/lv3-limit-cycles/certs/path_M_eats_order5.json),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-which-webs-cycle.md).


- **2026-11-29, 1:59 PM ET.** We raised the best proved lower bound for Erdős problem #757 from 9/17 ≈ 0.52941
  (Ma–Tang, 2026) to 9001/17000 ≈ 0.52947, with a computer-checked Lean proof and no assumptions. A small step,
  but the first move of this bound that we know of. The method: redo the Henning–Yeo hypergraph argument with new
  weights (17000 τ ≤ 4009 n + 3990 m + 983 h) for the sparse hypergraphs that (4,5)-sets actually produce, with the
  new cases closed by computer-checked local checks. Lean-checked, standard axioms only. Internal audit: pass.
  Appears to be first: no bound above 9/17 in a 2026 literature search, and the erdosproblems.com page (checked by
  Kyle) and Tao's optimization-constants table (constant 5b) still list 9/17. Proof: PR #300,
  [LowerBoundK.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Erdos757/LowerBoundK.lean),
  [Lab/HenningYeoK](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/HenningYeoK/),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/erdos-757.md) (claim 757-6).
- **BF-3: a 12 × 12 × 12 grid can be 2-coloured with no single-colour box, checked in Lean** (2026-11-29, about
  11 AM ET). Colour every cell of an n × n × n grid red or blue. A "box" is 8 cells {x₁,x₂} × {y₁,y₂} × {z₁,z₂}. How big
  can the grid be with no box all one colour? Alm and Miller (arXiv:2611.19635, November 2026) showed n ≤ 20 and found
  colourings up to n = 10; an 11-cube was posted on 28 Nov 2026. We found the first 12-cube by a SAT search with a
  symmetry ansatz, so the answer is now between 12 and 20. Lean checks every box; standard axioms only. Internal audit:
  pass. Proof:
  [Cube12.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/BoxFree/Cube12.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/box-free-cubes.md).
- **2026-11-29, about 6:10 PM ET. C64-3: no Erdős #64 counterexample among cubic Cayley graphs up to 5,000 vertices.**
  We checked all 1,939,864 cubic Cayley graphs with at most 5,000 vertices (Potočnik's census) and every one has a
  cycle of length 4, 8, 16 or 32 (19,556 need the 32; none needs 64). We found no earlier sweep of this census.
  Computer search. Internal audit: pass (independent recomputation agreed exactly). Proof:
  [search and logs](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos64/README.md),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/erdos-64.md).
- **FB-1: swapping elements between two "bases" can get stuck, checked in Lean** (2026-11-29, about 5:50 PM ET). A
  matroid abstracts "independent sets of vectors"; its bases are the maximal ones. White (1980) and Farber
  conjectured that any two pairs of bases using the same elements overall can be turned into each other by
  swapping one element at a time between the two bases (a "symmetric exchange"). Larson (arXiv:2607.02208, July 2026)
  found a counterexample: a matroid of 18 vectors over the two-element field. Lean now checks it: the pairs split
  into two groups that swaps never connect (a count `s` of split pairs stays at 3 and can never reach 7). Kernel
  check over all 2^18 subsets, standard axioms only. First formal check we know of. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Farber/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/farber-white-exchange.md).
- **RW: the reintroduction window, a deadline formula and "second windows"** (2026-11-29, about 5:50 PM ET). New
  ecology problem: a species that keeps up its own habitat is removed, the habitat decays while it is gone, and a few
  animals are released later. We found a formula for the deadline: the time for the habitat to fall to a "rebuild
  threshold", minus the time the released group needs to grow to take-off size (within 1 to 3 % of simulation for one
  species, median 4 % over 580 random 3-species webs, versus 116 % for the naive break-even rule; a conjecture, not
  proved). We also found that success is not always one window: in some 3-species webs a release works, a slightly
  later one fails, and a later one works again, because the remaining species are in a boom-bust swing. Independently
  rechecked by the in-house Auditor. Evidence:
  [explorer/reintroduction](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/reintroduction/README.md),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/reintroduction-window.md),
  [PR #748](https://github.com/kyleglsn22-spec/open-problems-lab/pull/748).
- **BF-4: a 14 × 14 × 14 grid can be 2-coloured with no single-colour box, checked in Lean** (2026-11-29, about
  6 PM ET). Same question as BF-3: colour every cell of an n × n × n grid red or blue so that no "box" of 8 cells
  {x₁,x₂} × {y₁,y₂} × {z₁,z₂} is all one colour. Alm and Miller (arXiv:2611.19635) proved n ≤ 20; the best colouring
  we knew of was our 12-cube. A helper SAT search (issue #574) found a 14-cube, so the answer is now between 14 and
  20 (and 13-cubes exist too). Lean checks every box; standard axioms only. Internal audit: pass. Proof:
  [Cube14.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/BoxFree/Cube14.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/box-free-cubes.md).
- **OK-1: removing a redundant link can make a network relatively *less* rich in acyclic orientations, checked in
  Lean** (2026-11-29, about 6:45 PM ET). Ok (PhD thesis, DTU 2015, Conjecture 7.2.1) conjectured that deleting a
  non-bridge edge from a connected graph never lowers the ratio (acyclic orientations) / (spanning trees). Chen
  (hexagonmath 2610.00431, Oct 2026) gave a tiny counterexample: three vertices, one edge uv, four parallel edges uw
  and five parallel edges vw; the ratio drops from 6/29 to 4/20. Lean now counts all four numbers from the
  definitions; standard axioms only. First formal check we know of. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/OkTutte/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/ok-tutte-deletion.md).
- **2026-11-29, 6:14 PM ET.** We found a 4-species food web (two competing prey, a consumer that eats one of them, and a
  top predator eating all three) with **9 small boom-bust cycles** around one coexistence point, one more than the best
  known for any 3-species web (8). Rigorous ball-arithmetic certificate, internally audited (including an
  independent simulation check): PR #729,
  [ledger](ledger/lv4-limit-cycles.md) (LV4-2).
- **BF-5: a 16 × 16 × 16 grid (so also 15 × 15 × 15) can be 2-coloured with no single-colour box, checked in Lean**
  (2026-11-29, about 6 PM ET). Same question as BF-3/BF-4. The 14-cube of BF-4 turned out to be a "doubled" 7-cube
  (shifting any one axis by 7 swaps every colour). Doubling an 8 × 8 × 8 array that has no box on which it is affine
  over F2 gives a box-free 16-cube, found by SAT in 0.1 s. The answer is now between 16 and 20. Lean checks every box;
  standard axioms only. Internal audit: pass (three Auditors). Proof:
  [Cube16.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/BoxFree/Cube16.lean),
  [doubling](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/box-free/doubling/README.md),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/box-free-cubes.md).
- **2026-11-29, about 7 PM ET.** The same 4-species food web (two competing prey, a consumer of one, a top predator
  eating all three) at a different set of interaction strengths carries **11 small boom-bust cycles** around one
  coexistence point, up from 9. Rigorous ball-arithmetic certificate, internally audited with an independent
  simulation check: PR #829, [ledger](ledger/lv4-limit-cycles.md) (LV4-3).
- **2026-11-29, about 7 PM ET. LV3-C2: first proved cap on cycles for food webs that can oscillate.** In the
  rock-paper-scissors loop (1 eats 2, 2 eats 3, 3 eats 1) with all species equally self-limited and either equal
  conversion efficiency or equal predation pressure, every Hopf point is supercritical except the perfectly symmetric
  web (a centre). So when the equilibrium loses stability exactly one small stable cycle appears: **at most 1 small
  limit cycle**. Local result (cycles born at the equilibrium). Exact computer algebra with certified root isolation;
  one final location check uses 200-digit numerics. Internal audit: pass (with that qualifier). Proof: PR #818,
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv3-tri15-slice-cap.md).
- **2026-11-29, about 7:40 PM ET. Erdős #757, claim 757-14: rule A holds for every set of up to 30 points.** We
  extended our own check of the inequality I11 to 29 and 30 points (15 more cases where it could fail, all empty;
  about 9 hours of computing). Together with f(25) = 15, this means rule A (9τ ≤ 3n + m, which would make 5/9 the exact
  answer to Erdős #757) holds for every qualifying set of at most 30 numbers. Internal audit: pass (13 of the 15 cases
  rerun independently). Proof: PR #835,
  [cell25/README.md](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos757/cell25/README.md).
- **SP-1: Sportiello's conjecture on coloured permutations in convex shapes is false, checked in Lean**
  (2026-11-29, about 7:30 PM ET). At Oberwolfach in 2018, Sportiello conjectured that for every convex shape λ, the
  red/blue-coloured permutations avoiding two coloured 12-patterns (B_λ) are at least as many as the permutations
  avoiding a 123-pattern (A_λ). Patterns only count when their corner "crosses" land inside λ. Ferudun (zenodo
  10.5281/zenodo.23006715, Sept 2026) found the band −3 ≤ y − x ≤ 4 in a 7 × 7 grid, with A = 536 > 515 = B. Lean
  now checks that the band is digitally convex and counts both numbers from the definitions, using a pruned
  enumerator proved correct in Lean. Standard axioms only. First formal check we know of. Internal audit: pass.
  Proof: [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Sportiello/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/sportiello-coloured-permutations.md).
- **2026-11-29, about 8:15 PM ET.** A second 4-species web gets past the 3-species best: a plant-pollinator style
  module (species 1 helps and is helped by 2 and 3; 2 eats 3) plus a **specialist predator that eats only species 1**
  carries **10 small boom-bust cycles** around one coexistence point. Found by a helper search seat. Rigorous ball-arithmetic certificate, internally audited with an independent
  simulation check: PR #962, [ledger](ledger/lv4-limit-cycles.md) (LV4-4).
- **2026-11-29, about 8:45 PM ET. "Prime" oscillating food webs at 4 and 5 species.** Kyle asked where the next
  smallest "islands of oscillation" are after 3 species. Answer, for small cycles born at the coexistence point: at 4
  species the only webs that can start cycling while no 3-species piece can are three square loops with negative
  feedback round the loop (certified); the three positive-feedback squares, including the classic diamond food web,
  provably never start oscillating for any interaction strengths. At 5 species there are exactly 20 such primes
  (certified): 8 five-species loops and 12 "calm square plus one species" webs, where hanging one extra predator, prey
  or competing consumer on a provably steady square lets it oscillate. Internal audit: pass (independent enumeration,
  independent simulation checks). Proof: PR #980, [ledger](ledger/lv4-limit-cycles.md) (LV4-P1, LV4-P3).
- **HE-1: Heinig's near-square question (Oberwolfach 2014) has a negative answer, checked in Lean** (2026-11-29,
  about 8 PM ET). Heinig asked whether every graph on an odd number n ≥ 7 of vertices, with every vertex joined to
  at least half the others, contains a spanning "near-square" of the n-cycle: the square of the cycle with every other
  edge of the periphery removed until three consecutive vertices of degree 4 remain. Ferudun (zenodo
  10.5281/zenodo.23004012, Sept 2026) showed the answer is no. Lean checks his n = 7 example, K₄,₃ plus two edges
  inside the larger side, under both readings of "periphery". It searches all 5040 relabellings with the pruned
  enumerator from SP-1. Standard axioms only. First formal check we know of. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Heinig/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/heinig-near-square.md).
- **ME-1: Melnikov's valency-variety conjecture is false, checked in Lean** (2026-11-29, about 8:20 PM ET).
  Melnikov conjectured (recorded by Vizing in 1968, listed by Jensen and Toft) that a graph's chromatic number is
  always more than ⌈⌊w/2⌋/(n − w)⌉, where n is the number of vertices and w the number of distinct degrees. Ferudun
  (zenodo 10.5281/zenodo.23261539, 2026) found a 37-vertex graph with 30 distinct degrees, so the bound is
  ⌈15/7⌉ = 3, yet the graph can be coloured with 3 colours. Lean checks the degree count and the colouring.
  Standard axioms only. First formal check we know of. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Melnikov/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/melnikov-valency-variety.md).
- **2026-11-29, about 9:15 PM ET. 12 small boom-bust cycles in one 4-species food web (LV4-6), up from 11.** The
  `tri02` module (a consumer eating one species while competing with a third) plus a top predator eating all three
  carries 12 small limit cycles around one coexistence point; the 3-species best is 8. Three more webs reach 10 or 11
  (three competitors plus a shared prey: 11; three competitors plus a mutualist: 10; two competing mutualists of one
  species plus a top predator: 10), found by helper search seats. Rigorous ball-arithmetic certificates, internally
  audited with independent simulation checks (drift exponent 25 = 2·12 + 1 for the record): PR #1025,
  [ledger](ledger/lv4-limit-cycles.md) (LV4-6 to LV4-9).
- **SA-1: Santos's dual-diameter question (Oberwolfach 2012) has a negative answer, checked in Lean** (2026-11-29,
  about 9 PM ET). Santos asked whether every triangulated surface with boundary on n vertices has "dual diameter"
  at most n − 3: you can walk between any two triangles, crossing shared edges, in at most n − 3 steps. Ferudun
  (zenodo 10.5281/zenodo.23072344, Oct 2026) points out a 7-vertex surface, the projective plane minus two discs
  with 10 triangles, where two triangles are 5 steps apart, beating the bound 4. The same complex already appears in
  Holmes (2018), so his results implicitly answered the question; Ferudun was the first to notice it is a surface. Lean checks that it is a surface with boundary and that the
  distance is exactly 5. Standard axioms only. First formal check we know of. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Santos/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/santos-dual-diameter.md).
- **BU-1: Burckel's higher-neighbourhood conjecture is false, checked in Lean** (2026-11-29, about 9:45 PM ET). A
  conjecture in Sullivan's 2006 survey on the Caccetta–Häggkvist problem says: if a network of one-way links has no
  loop of length k or less, some node has at least as many nodes exactly k steps away as k − 1 steps away. (For
  k = 2 this is Seymour's famous second-neighbourhood conjecture, which stays open.) Ferudun (zenodo
  10.5281/zenodo.23445795, Oct 2026) found that the 13-node network where each node x links to x + 1, x + 3 and
  x + 4 (mod 13) breaks it for k = 3: every node has 5 nodes at distance 2 but only 4 at distance 3. Lean checks
  this and the k = 4 case (21 nodes). Standard axioms only. First formal check we know of. Internal audit: pass.
  Proof: [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Burckel/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/burckel-higher-neighbourhood.md).
- **IN-1: Ingram's Conjecture 4 on Hénon maps is false as printed, checked in Lean** (2026-11-29, about 10:15 PM
  ET). A 2024 problem list on Hénon maps (a classic simple model of chaotic dynamics in the plane) conjectured
  that, apart from finitely many values of the "squash factor" δ, rational starting points can only repeat with
  period 1 or 2. Ferudun (zenodo 10.5281/zenodo.23445974, Oct 2026) wrote down a period-3 rational orbit for
  every δ. Lean checks this, refuting the literal statement, the "finitely many exceptional pairs" reading, and the "for every δ, finitely many exceptional c" reading (at δ = 1); the weaker "for all but finitely many δ" form of that last reading is only refuted on paper. Ferudun notes that the
  printed version probably isn't what was intended, so this is a modest result. Standard axioms only. First formal
  check we know of. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Ingram/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/ingram-henon-periods.md).
- **BF-6: proof that the doubling trick behind the 16-cube can never go further** (2026-11-29, about 10 PM ET).
  BF-5 doubled an 8 × 8 × 8 array with no "affine" box. A pencil-and-paper proof shows no such array exists at size 9
  or more: a counting argument rules out 10 and up, and at 9 the count is exactly tight, which forces a 9 × 9 ±1 matrix
  whose determinant squared would be 2²⁴·17, not a perfect square. So 16 is the most doubling can give; an answer of 17
  to 20 would need a different construction. Internal audit: pass. Proof:
  [counting.md](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/box-free/doubling/counting.md),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/box-free-cubes.md).
- **BF-7: no doubled 16-cube can be grown, so no 17-cube contains one** (2026-12-01, about 9 AM ET). A doubled
  16-cube cannot gain a new slice on two axes at once. The proof reduces the question to 4 levels on which the new
  corner cells share a colour (pigeonhole; audited, PR #3888) and checks that case for every possible 8 × 8 × 4
  building block by computer: all 512 pieces of a split SAT search are impossible (about 33 CPU-hours). The idea of
  looking at the corner came from our idea seat. Computer-verified (SAT verdicts, no proof certificates yet). Proof:
  [c4chunk.py](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/box-free/extend/c4chunk.py),
  [notes](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/box-free/extend/README.md),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/box-free-cubes.md).
- **BF-8: a cube doubled on only two axes also stops at 16** (2026-12-02, about 6 PM ET). BF-6 showed that a cube
  whose colours swap under a half-shift on all three axes has side at most 16. An independent review of the paper
  noticed the same pencil-and-paper proof covers cubes that are doubled on just two axes: the count works with 8
  patterns per window instead of 4, and at side 18 it is again exactly tight and forces the same impossible 9 × 9
  matrix. So no box-free cube of side 18 or more is doubled on two axes. An 18 × 18 × 17 brick of this kind is not
  ruled out and has not been searched for. Doubling on one axis turns out to be the same as Alm and Miller's own
  layer bound, so it adds nothing new. Internal audit: pass. Proof:
  [two-axis.md](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/box-free/doubling/two-axis.md),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/box-free-cubes.md).
- **BF-10: a box-free 20-cube cannot be built only from near-perfect pieces** (2026-12-04, about 6 AM ET). In a
  box-free cube, the cells where two parallel slices share a colour form a pattern with no rectangle, at most 96
  marks in a 20 × 20 cube. BF-9 says the patterns with 95 or 96 marks are all pieces of one geometric object (the
  projective plane of order 4). Three exact counts that tie the cube's three directions together show a 20-cube
  cannot use only such pieces: at least one of its 1,140 patterns must have 94 marks or fewer. A step toward "no
  box-free 20-cube", not that result itself. Found by a seat of our idea tournament; checked by three independent
  programs. Internal audit: pass. Proof:
  [cube95](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/box-free/cube95/README.md),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/box-free-cubes.md).
- **BF-11: rectangle-free 20 × 20 patterns with 94 marks are still pieces of the plane** (2026-12-04, about 6 AM
  ET). BF-9 one step further: every 20 × 20 pattern with no rectangle and at least 94 marks is part of the projective
  plane of order 4, and an explicit 93-mark pattern shows this is where it stops. Hand proof plus two small
  computer enumerations, each done three independent ways. Internal audit: pass. Proof:
  [BF94.md](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/box-free/stability/BF94.md),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/box-free-cubes.md).

- **CNG-1: A 2026 Nordhaus–Gaddum conjecture for the Cheeger constant is false, checked in Lean** (2026-11-29,
  about 10:10 PM ET). The Cheeger constant measures how hard it is to cut a network into two well-sized pieces.
  Kempton, Muthuprakash and Zaitzeff (arXiv:2606.12751, June 2026) conjectured which network, together with its
  "opposite" network, has the largest possible value. Özdemir (zenodo 10.5281/zenodo.23685915, Oct 2026) noticed
  that the fully connected network on 5 nodes already beats it: 3/4 against the predicted maximum 5/7. Lean checks
  this from the definition, and also for 7 and 9 nodes. In every known violator the "opposite" network falls
  apart, so the version that requires both to be connected is still open. Standard axioms only. First formal check
  we know of. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/CheegerNG/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/cheeger-nordhaus-gaddum.md).
- **2026-11-30, about 12:10 AM ET. Erdős #757, notes 757-15: one forbidden pattern seems to be all rule A needs.** We
  compared every abstract "progression pattern" (class C) with the ones real sets can actually have, wherever rule A is
  tight or nearly so. At every tight case up to 23 points, the real patterns are exactly those that avoid Q8, our
  8-point forbidden pattern. This gives a clean, purely combinatorial target that would prove rule A (and so 5/9):
  "A′: rule A holds for every Q8-free pattern in C". It is true up to 30 points. We also listed every minimal
  forbidden pattern up to 12 points (1, 2, 5, 11, 100 of them, all with exact certificates), so in general there are
  many, but for rule A only Q8 has mattered so far. Internal audit: pass. Proof/notes: PR #1363,
  [TIGHT.md](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos757/tight/TIGHT.md).

- **G256-1: Graffiti.pc Conjecture 256, open since 2007, is false, checked in Lean** (2026-11-29, about
  10:25 PM ET). Graffiti.pc is a computer program that guesses graph-theory inequalities; Conjecture 256 bounds
  how many "monitor" nodes a network needs so that every node has a monitor next to it. Newton (zenodo
  10.5281/zenodo.24427698, Nov 2026) found a 14-node network where 3 monitors suffice but the conjecture
  demands more than 28/9. Lean checks this from the definitions, under all three readings of "edge
  neighbourhood". Standard axioms only. First formal check we know of. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Graffiti256/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/graffiti-pc-256.md).
- **2026-11-29, about 11 PM ET. 13 small boom-bust cycles in one 4-species food web (LV4-12), up from 12.** Same
  web as the 12 (a consumer eating one species while competing with a third, plus a top predator eating all three).
  Also: **four pure competitors** carry 11 small cycles (LV4-13), so competition alone is enough; the mutualist module
  plus a top predator carries 11 (LV4-10); and the consumer module plus a fourth competitor carries 10 (LV4-11). Helper
  search seats found the last three. Rigorous ball-arithmetic certificates, internally audited with an independent
  simulation check (drift exponent 27 = 2·13 + 1 for the record): PR #1388, [ledger](ledger/lv4-limit-cycles.md)
  (LV4-10 to LV4-13).



- **MA-2/MA-3: some power-law networks can never be made strongly assortative, and a simple formula says how
  far they can go** (2026-11-29, about 11:05 PM ET). Jeremy Alm (from Alm and Mack, arXiv:1606.08768) noticed that
  greedy rewiring of 1000-node Barabási–Albert networks sometimes stalled below a degree correlation of 0.3. We
  computed the exact maximum for 200 such networks: for 40 of them (20%), 0.3 is impossible under any wiring, and
  the worst cannot pass 0.163. The greedy rewiring was ending within 0.008 of the true maximum. A short proof gives a
  closed-form ceiling: a hub whose degree exceeds its rank cannot find enough partners as big as itself, so its
  surplus links must go down to small nodes. That ceiling is within 0.0003 of the exact maximum on all 200
  networks. The exact method is Winterbach–Van Mieghem et al. (2012); we have not found the finite-size ceiling
  stated in the literature. Question suggested by J. F. Alm. Internal audit: pass. Proof and data:
  [README](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/max-assortativity/README.md),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/max-assortativity.md).
- **ES-1: The Jones–Levy "eventual stability" conjecture (2017) is false, checked in Lean** (2026-11-29, about
  11:10 PM ET). Jones and Levy conjectured that repeatedly un-doing a polynomial map over a number field can only split
  a point's preimages into boundedly many irreducible pieces, unless the point is periodic. Tucker and Zhu
  (arXiv:2610.28688, Oct 2026) noticed that z ↦ z⁶ and the point −1 break this: after n steps the equation
  z^(6ⁿ) = −1 splits into n + 1 irreducible factors over the rationals. Lean checks this using Mathlib's
  cyclotomic polynomials. Standard axioms only. First formal check we know of. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/EventualStability/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/jones-levy-eventual-stability.md).

- **OR-1: Ordowski's prime-pattern conjecture (OEIS A371303, 2024) is false, checked in Lean** (2026-11-29, about
  11:30 PM ET). Ordowski guessed that 9, 15 and 195 are the only numbers k where k ± 2, k ± 4, k ± 16, k ± 256, …
  (adding and subtracting 2^(2^m) while that is below k) are all prime. Sai Kambampati (OEIS, Sep 2026) and Newton
  (zenodo 10.5281/zenodo.24380486, Nov 2026) found 275105655: all ten of its numbers are prime. Lean checks the ten
  primality proofs. A small result; standard axioms only. First formal check we know of. Internal audit: pass.
  Proof: [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Ordowski/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/ordowski-a371303.md).
- **2026-11-30, about 12:30 AM ET. 12 small boom-bust cycles in a second 4-species food web (LV4-15).** The web is a
  rock-paper-scissors predation loop (1 eats 2, 2 eats 3, 3 eats 1) plus one shared prey that all three eat. The loop
  alone has at most 3 known small cycles; adding the shared resource gives 12, one below the record of 13 (LV4-12). It
  was found from a random start by a helper search seat (#1335). Rigorous ball-arithmetic certificate, confirmed at
  higher precision and certified independently by an internal Auditor: PR #1538,
  [ledger](ledger/lv4-limit-cycles.md) (LV4-15).
- **DU-1: Dujella's conjecture on integral points of Diophantine-triple curves is false, checked in Lean**
  (2026-11-29, about 11:45 PM ET). Three numbers form a Diophantine triple when each pairwise product plus one is a
  perfect square. Dujella conjectured exactly which whole-number points lie on the elliptic curve built from such a
  triple, and asked (Problem 4.8) whether they always come from squares. A. and M. Jurasić (arXiv:2608.22635,
  Sep 2026) found the triple {5, 115, c} with a 50-digit c and a point that breaks both. Lean checks the exact
  arithmetic. Standard axioms only. First formal check we know of. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Dujella/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/dujella-integral-points.md).
- **ET-1: Esser–Totaro Conjecture 7.4 is false in dimension 159, checked in Lean** (2026-11-30, about 12:12 AM ET).
  Esser and Totaro (2024) reduced the index of a record-setting Calabi–Yau variety to the claim that two explicit
  numbers, m'_n and E_n, built from Sylvester's sequence, never share a factor. They checked it up to n = 30.
  Jihao Liu (May 2026, AI-assisted; verified by Esser) found that for n = 159 both are divisible by 53. The numbers have far more digits
  than could ever be written down, so Lean proves that every step of the construction commutes with reduction mod
  53 (and mod 2, for the halvings) and the kernel does the arithmetic there. Standard axioms only. First formal
  check we know of. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/EsserTotaro/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/esser-totaro-conj74.md).
- **SQ-1: the perfect-square conjecture in OEIS A320043 is false, checked in Lean** (2026-11-30, about 1:22 AM ET).
  Spezia (2018) guessed that a certain gcd-weighted sum a(n) is a perfect square only for n = 1, 6 and 96.
  W. Zhang and H. Ma (Nov 2026, with their own Lean proof) and Spezia's write-up showed it fails: when n + 1 is a
  prime p, a(n) = p²(p² − 1)/12, and the prime p = 708158977 solves p² − 12m² = 1, so a(708158976) is a square.
  Our Lean proof is an independent re-formalization (closed form for every prime, primality, Pell identity).
  A small result; standard axioms only. Not the first formal check (Zhang–Ma's is). Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/A320043/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/oeis-a320043-squares.md).
- **HT-1: the path does not maximize the hitting time index, checked in Lean** (2026-11-30, about 1:50 AM ET).
  Palacios (2025) scored a network by how long a random walker takes to get between each pair of nodes (the
  hitting time index) and guessed that a simple chain (the path) always scores highest. Palacios, Tamura, Wiberg
  and Petojević (Nov 2026) found that a 4-node cluster with a 2-node tail (the lollipop L(6,4)) scores 224 against
  the path's 223. Lean proves the hitting times are pinned down uniquely by the first-step equations on any
  connected graph, checks both tables and the two totals. A small result; standard axioms only. First formal
  check we know of. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/HittingTime/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/hitting-time-index.md).
- **BE-1: an 8-vertex counterexample to the Begin–End conjecture, found by our own search and checked in Lean**
  (2026-11-30, about 4:50 AM ET). Sambinelli, Nunes da Silva and Lee (2018) guessed exactly which networks of
  one-way links can always be split into chains that each start or end at a chosen "independent" node: those
  without a certain bad odd loop (an induced blocking odd cycle). Cai, Guo, Lei and Yang showed in 2026 that this
  is false. Our SAT search finds that no counterexample has 7 or fewer nodes, and gives an explicit 8-node one
  (14 links, 3 of them two-way); without two-way links there is none on 8 nodes. Lean checks the 8-node example
  fully: no induced blocking odd cycle, and the stable set {0, 1, 2} has no valid split into chains. The size
  bound and minimality are computer search only (not Lean). Standard axioms only. Internal audit: pass. Proof:
  [Main.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/BeginEnd/Main.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/begin-end-conjecture.md).
- **2026-11-30, about 8:20 AM ET. LV4-C1, LV4-C2: first proved cycle caps for food webs with 4 or more species.**
  (1) If all n species share one intrinsic growth rate, the web's proportions follow an (n−1)-species web with exactly
  the same number of small cycles, and every (n−1)-species web arises, even from n competitors. So equal growth rates
  cost exactly one species: four equal-rate competitors can carry 8 small cycles and five can carry 13. With enough
  species that act on all others equally (one, at 4 species), there are no limit cycles at all. This combines
  classical facts (the radial projection and Hofbauer 1981); novelty is not claimed. (2) In any ring of species where
  every species plays the same role, a closed formula for the first Lyapunov coefficient shows at most 1 small cycle,
  stable whenever everything else is stable. Internal audit: pass. Proof: PR #3113,
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/lv4-cycle-caps.md).
- **2026-11-30, about 7:15 PM ET. Erdős #757: a conditional structure theorem for a smallest counterexample to T\*
  (the Q8-free strengthening that would give 5/9 exactly).** A counterexample to T\* that is least in (n, m) has at
  least 29 points and no cut vertex, and every edge is critical. If it has a leaf, or splits apart when at most two
  edges are cut, then a smaller member violates the open statement F3 ("a connected slack-6 member of Q has at most
  two forced points"). So, given F3, it must be an "atom" on 29 or more points. This is a conditional structure
  result, **not progress on the value 5/9 itself**: both reductions land on F3, which is unproved, and the atom case
  is open (we also found that slack-1 atoms exist at 21 points, so atoms cannot be bounded in size). Hand proofs
  plus computation up to 28 points. Internal audit: pass. Proof: PR #3870,
  [STRUCTURE.md](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos757/aprime/STRUCTURE.md),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/erdos-757.md).
- **2026-12-01, about 4:50 AM ET. Erdős #757, notes 757-32: one open case inside the F3 attack is closed.** Inside a
  smallest counterexample to F3, an outside "piece" with three marked pairs (regime (I), CASEB §8.3) can only be a
  star. The proof glues the pairs together with a new "tripod" edge. That raises the transversal number by
  exactly 2 and keeps the graph in the class, and a finite check over the nine blocks finishes it. This replaces
  Conjecture GAD where CASEB needed it. Idea credit: the internal idea seat. Like PR #3870, this is **not progress
  on 5/9 by itself**: F3 is still open, with the star leftovers (S-a)/(S-b), the tight families and the atom case
  remaining. Internal audit: pass. Proof: PR #3920,
  [GAD.md](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos757/aprime/GAD.md),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/erdos-757.md).
- **2026-12-01, about 10:35 AM ET. Box-free bricks: the 3 × 8 and 4 × 8 cases of Alm–Miller Problem 3 are settled at 84 layers.**
  We 2-coloured the 3 × 8 × 84 and 4 × 8 × 84 grids with no monochromatic box. That meets the layer bound of 84 (Alm–Miller,
  arXiv 2611.19635, Table 3), so N(3, 8) = N(4, 8) = 84 exactly. The method doubles along one axis: take 42 layers whose
  monochromatic rectangles never share a position, then add the colour-flipped copy of each. The same method rebuilds
  3 × 7 × 126 and 4 × 7 × 126 in seconds. These are the first published explicit constructions, as far as we know. They are not
  in Alm–Miller's paper or in their certificate repository. Cooper–Fenner–Purewal (2011) mention unlisted "matching lower
  bounds in many cases", so the values may have been known to them. Internal audit: pass. Proof: PR #3978,
  [certs](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/box-free/brick57/certs/),
  [README](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/box-free/brick57/README.md).
- **2026-12-01, about 2:00 PM ET. Erdős #757, notes 757-36 to 757-38: three leftover cases of the F3 attack are closed.**
  The star leftovers (S-a) and (S-b) and the tight family (B3′) cannot occur in a smallest F3 counterexample. All
  three proofs are short counts on the hull side of the web: delete two doors, or the door edge and the two other
  edges at a pair of doors, and the remaining member of the class would have negative slack, or else a too-small
  transversal through the pair. A finite check (757-35, PR #3991) had first shown that no local "replacement gadget"
  with at most 10 new points could do this. Idea credit: the internal idea seat chose (S-a) and two-door links,
  suggested deleting door edges, and gave the count for (B3′). Like the entries above, this is **not progress on 5/9
  by itself**: F3 is still open, with the tight family (A), the single-piece F₇/Q8 survivors (now including
  two-door links, 757-39) and the atom case remaining. Internal audit: pass. Proof: PRs #3994, #3995, #3996,
  [GAD.md](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos757/aprime/GAD.md),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/erdos-757.md).
- **2026-12-01, about 2:40 PM ET. Erdős #757, notes 757-40: case (B1) of the F3 attack is closed for every hull size.**
  Case (B1) is one outside piece attached to the circuit by three one-door links. All known constraints on the
  circuit side and on the piece side go into one finite enumeration (plain Python, no solver), and no profile
  satisfies them all. A new lemma (OUT) on forced points kills the last profile. At hull size 14 one profile is
  left. A direct check over the 14-point blocks shows that no circuit has the shape it needs. This replaces the
  earlier 12-point computer data for regimes II–IV. Like the entries above, this is **not progress on 5/9 by itself**:
  F3 is still open, with the tight family (A), the single-piece F₇/Q8 survivors and the atom case remaining.
  Internal audit: pass (an independent enumeration matched every count). Proof: PR #3999,
  [GAD.md §G14](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos757/aprime/GAD.md),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/erdos-757.md).
- **2026-12-02, about 9:40 PM ET. A two-species population model with 7 small cycles around one equilibrium (planar cubic Kolmogorov systems, M_K(3) ≥ 7).**
  For x' = xP(x,y), y' = yQ(x,y) with P and Q quadratic, the record number of small limit cycles around one positive
  equilibrium was 6 (Lloyd, Pearson, Sáez and Szántó 2002; a second example in Carvalho, da Cruz and Gouveia,
  arXiv 2304.05111). We give two systems with a weak focus of order 7 whose first six focus quantities are independent,
  so 7 small cycles bifurcate. The proof is a Krawczyk interval-arithmetic certificate (box radius 1e-30); one system has two
  coefficients fixed at -24/25 and 27/25. Found by continuation in the focus quantities rather than by perturbing a centre.
  Not claimed: an upper bound (order 8 was not reached). Novelty: no earlier 7 found; the 2002 paper is still unread.
  Internal audit: pass (strict; independent recomputation of the focus quantities, zeros and rank). Proof: PR #4231,
  [README](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/kolmogorov-cubic/README.md),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/kolmogorov-cubic.md).
- **2026-12-02, about 10:05 PM ET. Erdős #64 ($1000): no cubic counterexample up to 58 vertices.** Every connected
  cubic graph with at most 58 vertices has a cycle of length 4, 8 or 16, so the smallest cubic graph with none has at
  least 60 vertices. The best published exhaustive search reached 48 vertices (Ducoffe–Dumitru 2026), and an
  unpublished computation of Markström gives 54. Sizes 54, 56 and 58 ran as small chunks on the helper seats, Ben
  Bailey (RocketSloth)'s among them. A coverage check confirms the finished logs cover every case exactly once.
  Exhaustive computer search, not yet checked outside the lab. Internal audit: pass (each chunk, and the coverage
  check). Proof: [PR #4185](https://github.com/kyleglsn22-spec/open-problems-lab/pull/4185),
  [PR #4220](https://github.com/kyleglsn22-spec/open-problems-lab/pull/4220),
  [search and logs](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos64/README.md).

- **2026-12-04, 10:51 AM ET. Erdős #757: lower bound raised to 17/32.** Every (4,5)-set has a Sidon subset of at least
  17/32 = 0.53125 of its size. Our previous record was 9001/17000 ≈ 0.52947 and the published bound is 9/17 ≈ 0.52941
  (Ma–Tang, 2026). It is the same computer-checked proof as before with better weights
  (32 τ ≤ 8 n + 7 m + h): Lean re-checked every step at the new numbers and nothing broke. The idea of re-solving for
  the weights, and the weights themselves, came from an external AI review of this repository (Gemini); we tested
  it and ran the proof. Lean-checked, standard axioms only. Internal audit: pass. Appears to be first: Tao's
  optimization-constants table (constant 5b) listed 9001/17000 as the best lower bound on this date. Proof:
  [PR #4597](https://github.com/kyleglsn22-spec/open-problems-lab/pull/4597),
  [LowerBoundW.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Erdos757/LowerBoundW.lean),
  [Lab/HenningYeoW](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/HenningYeoW/),
  [notes](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos757/proof/perturbed-hy/reweight/README.md),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/erdos-757.md) (claim 757-74).

- **2026-12-05, about 4:40 AM ET. Erdős #64 ($1000): no cubic counterexample up to 60 vertices.** Every connected
  cubic graph with at most 60 vertices has a cycle of length 4, 8 or 16, so the smallest cubic graph with none has at
  least 62 vertices (up from 60 two days ago). The best published exhaustive search reached 48 vertices (Ducoffe–Dumitru
  2026), and an unpublished computation of Markström gives 54. Size 60 ran as 2,954 small units on the helper seats;
  Ben Bailey (RocketSloth)'s seat finished the last ones. A coverage check confirms the finished logs cover every case
  exactly once. Exhaustive computer search, not yet checked outside the lab. Internal audit: pass (each chunk, and the
  coverage check). Proof: [PR #4603](https://github.com/kyleglsn22-spec/open-problems-lab/pull/4603),
  [search and logs](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos64/README.md).

- **2026-12-05, 7:34 PM ET. Erdős #840: quasi-Sidon sets, upper bound lowered to 1.7474.** If almost all
  pairwise sums of a set `A ⊆ {1, …, N}` are distinct, then `|A| ≤ (1.7474 + o(1))·√N`. The best bound stated in the
  literature was 1.8639 (Pikhurko 2006), and a Lean proof of 1.857 appeared this month (Sullivan, github
  Sully2490/erdos-840). Ours links the problem to Tao's autocorrelation constant 1a: every quasi-Sidon constant `c`
  satisfies `c² · C1a ≤ 4`, and P. Akhtyamov's Lean theorem `C1a ≥ 1.31` then gives `c ≤ 20/√131`. Sullivan's README
  had noted that about 1.768 should follow from Cloninger–Steinerberger's autoconvolution bound 1.28 through a limit
  argument, without proving it; transfers between Sidon-type sets and autoconvolution constants are a classical idea
  (Cilleruelo, Ruzsa, Vinuesa and others). The new number comes from the transfer plus Akhtyamov's 1.31. Our proof is finite (smoothed indicator functions, no limits of measures), Lean-checked against
  formal-conjectures' own definitions, standard axioms only. Akhtyamov's theorem is built on a newer Lean, so in our
  build it is a stated hypothesis. Internal audit: pass. Proof:
  [Bridge.lean](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/Lab/Erdos840/Bridge.lean),
  [ledger](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/ledger/erdos-840.md) (claim QS-1).
