import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.Ring.Parity

/-!
# Heinig's near-square question (Oberwolfach 2014)

P. Heinig, problem session of the Oberwolfach workshop *Combinatorics* (January 2014), Oberwolfach
Reports 11 (2014), pp. 81–82, Question 2: for every odd `n ≥ 7`, does every `n`-vertex graph with
minimum degree at least `⌈n/2⌉` contain a spanning copy of the graph obtained from the square `C_n²`
of the `n`-cycle by deleting "every other edge on the periphery" until exactly three consecutive
vertices of degree 4 remain?

We follow the two readings of "periphery" made explicit by A. Ferudun (zenodo
10.5281/zenodo.23004012, eulersolve OWR-12861-021, §2), with `n = 2s + 1` and vertices `0, …, n-1`:
* (R1) the periphery is the `n`-circuit: delete the cycle edges `{2j, 2j+1}`, `0 ≤ j ≤ s - 2`
  (graph `H1`);
* (R2) the periphery is the Möbius-band boundary `Q = (0, 2, 4, …, n-1, 1, 3, …, n-2)` formed by
  the square edges: delete the edges `{2k, 2k+2}` (mod `n`) for even `k`, `0 ≤ k ≤ 2s - 4`, i.e.
  every other edge along `Q` (graph `H2`).
Each graph is unique up to symmetry (Ferudun §2), and containing a spanning copy is invariant under
relabelling, so fixing these representatives loses nothing.
-/

namespace OpenProblemsLab.Heinig

/-- Adjacency in the square of the `n`-cycle on `Fin n`: `v = u ± 1` or `v = u ± 2` (mod `n`). -/
def SqAdj (n : ℕ) (u v : Fin n) : Prop :=
  u ≠ v ∧ ((u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val ∨
    (u.val + 2) % n = v.val ∨ (v.val + 2) % n = u.val)

/-- Reading (R1): the deleted cycle edges `{2j, 2j+1}` with `0 ≤ j ≤ s - 2`, i.e. `2j + 5 ≤ n`. -/
def Del1 (n : ℕ) (u v : Fin n) : Prop :=
  ∃ j : ℕ, j < n ∧ 2 * j + 5 ≤ n ∧ ((u.val = 2 * j ∧ v.val = 2 * j + 1) ∨ (v.val = 2 * j ∧ u.val = 2 * j + 1))

/-- Reading (R2): the deleted square edges `{2k, 2k+2}` (mod `n`) with `k` even, `k + 5 ≤ n`; these
are the edges number `0, 2, 4, …, 2s - 4` along the boundary cycle `Q`. -/
def Del2 (n : ℕ) (u v : Fin n) : Prop :=
  ∃ k : ℕ, k < n ∧ k % 2 = 0 ∧ k + 5 ≤ n ∧
    ((u.val = 2 * k % n ∧ v.val = (2 * k + 2) % n) ∨ (v.val = 2 * k % n ∧ u.val = (2 * k + 2) % n))

/-- Heinig's graph, reading (R1). -/
def H1 (n : ℕ) (u v : Fin n) : Prop := SqAdj n u v ∧ ¬ Del1 n u v

/-- Heinig's graph, reading (R2). -/
def H2 (n : ℕ) (u v : Fin n) : Prop := SqAdj n u v ∧ ¬ Del2 n u v

instance (n : ℕ) : DecidableRel (SqAdj n) := fun u v => by unfold SqAdj; infer_instance
instance (n : ℕ) : DecidableRel (Del1 n) := fun u v => by unfold Del1; infer_instance
instance (n : ℕ) : DecidableRel (Del2 n) := fun u v => by unfold Del2; infer_instance
instance (n : ℕ) : DecidableRel (H1 n) := fun u v => by unfold H1; infer_instance
instance (n : ℕ) : DecidableRel (H2 n) := fun u v => by unfold H2; infer_instance

/-- `G` contains a spanning copy of the graph with adjacency `H`. -/
def HasSpanningCopy {n : ℕ} (H : Fin n → Fin n → Prop) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ φ : Fin n ≃ Fin n, ∀ u v, H u v → G.Adj (φ u) (φ v)

/-- Heinig's Question 2 for a reading `H` (a family of graphs `H n` on `Fin n`): an affirmative
answer. Minimum degree `≥ ⌈n/2⌉ = (n+1)/2` for odd `n`. -/
def HeinigQuestion (H : (n : ℕ) → Fin n → Fin n → Prop) : Prop :=
  ∀ n : ℕ, Odd n → 7 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v, (n + 1) / 2 ≤ G.degree v) → HasSpanningCopy (H n) G

/-- Ferudun's host graph for `n = 7`: `K_{4,3}` with parts `{0,1,2,3}` and `{4,5,6}`, plus the
perfect matching `{0,1}, {2,3}` inside the part of size 4. -/
def G7 : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun u v =>
    (u.val < 4 ∧ 4 ≤ v.val) ∨ (u.val = 0 ∧ v.val = 1) ∨ (u.val = 2 ∧ v.val = 3)

instance : DecidableRel G7.Adj := fun u v => by
  unfold G7; simp only [SimpleGraph.fromRel_adj]; infer_instance

end OpenProblemsLab.Heinig
