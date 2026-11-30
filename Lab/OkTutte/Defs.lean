import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card

/-!
# Ok's deletion-ratio conjecture (Conjecture 7.2.1): statement

S. Ok, *Aspects of the Tutte polynomial* (PhD thesis, DTU 2015), Conjecture 7.2.1: for a connected loopless
graph `G` (parallel edges allowed) and an edge `e` that is not a bridge,
`a(G) / τ(G) ≤ a(G − e) / τ(G − e)`, where `a` counts acyclic orientations and `τ` spanning trees.

A multigraph on `Fin n` is a list of edges `E : List (Fin n × Fin n)`; edge `i` joins `(E.get i).1` and
`(E.get i).2`, and parallel edges are distinct list entries.
* An orientation picks a direction for each edge (`o i = true`: from `.1` to `.2`). It is acyclic iff the
  vertices can be ranked so every edge points up (a topological order; with `n` vertices, ranks in `Fin n`
  suffice). This is the usual equivalent of "no directed cycle".
* A spanning tree is a set of `n - 1` edges that connects the vertex set: every nonempty proper vertex set
  `U` is crossed by one of its edges (cut characterisation of connectivity).
-/

namespace OpenProblemsLab.OkTutte

variable {n : ℕ}

/-- Tail of edge `i` under orientation `o`. -/
def tail (E : List (Fin n × Fin n)) (o : Fin E.length → Bool) (i : Fin E.length) : Fin n :=
  if o i then (E.get i).1 else (E.get i).2

/-- Head of edge `i` under orientation `o`. -/
def head (E : List (Fin n × Fin n)) (o : Fin E.length → Bool) (i : Fin E.length) : Fin n :=
  if o i then (E.get i).2 else (E.get i).1

/-- The orientation `o` has no directed cycle: some ranking of the vertices increases along every edge. -/
def IsAcyclic (E : List (Fin n × Fin n)) (o : Fin E.length → Bool) : Prop :=
  ∃ r : Fin n → Fin n, ∀ i, r (tail E o i) < r (head E o i)

instance (E : List (Fin n × Fin n)) (o : Fin E.length → Bool) : Decidable (IsAcyclic E o) := by
  unfold IsAcyclic; infer_instance

/-- `a(G)`: the number of acyclic orientations. -/
def acyc (E : List (Fin n × Fin n)) : ℕ :=
  (Finset.univ.filter fun o : Fin E.length → Bool => IsAcyclic E o).card

/-- The edge set `S` connects all vertices: every nonempty proper vertex set is crossed by an edge of `S`. -/
def Connects (E : List (Fin n × Fin n)) (S : Finset (Fin E.length)) : Prop :=
  ∀ U : Finset (Fin n), U.Nonempty → U ≠ Finset.univ →
    ∃ i ∈ S, ((E.get i).1 ∈ U ∧ (E.get i).2 ∉ U) ∨ ((E.get i).1 ∉ U ∧ (E.get i).2 ∈ U)

instance (E : List (Fin n × Fin n)) (S : Finset (Fin E.length)) : Decidable (Connects E S) := by
  unfold Connects; infer_instance

/-- `S` is (the edge set of) a spanning tree: `n - 1` edges connecting all vertices. -/
def IsSpanningTree (E : List (Fin n × Fin n)) (S : Finset (Fin E.length)) : Prop :=
  S.card = n - 1 ∧ Connects E S

instance (E : List (Fin n × Fin n)) (S : Finset (Fin E.length)) : Decidable (IsSpanningTree E S) := by
  unfold IsSpanningTree; infer_instance

/-- `τ(G)`: the number of spanning trees (parallel edges give different trees). -/
def tau (E : List (Fin n × Fin n)) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin E.length) => IsSpanningTree E S).card

/-- The graph is connected. -/
def Connected (E : List (Fin n × Fin n)) : Prop := Connects E Finset.univ

instance (E : List (Fin n × Fin n)) : Decidable (Connected E) := by
  unfold Connected; infer_instance

/-- No loops. -/
def Loopless (E : List (Fin n × Fin n)) : Prop := ∀ p ∈ E, p.1 ≠ p.2

instance (E : List (Fin n × Fin n)) : Decidable (Loopless E) := by
  unfold Loopless; infer_instance

/-- Ok's Conjecture 7.2.1, cross-multiplied (`τ > 0` for connected graphs):
`a(G) τ(G − e) ≤ a(G − e) τ(G)` whenever `G` is connected and loopless and `G − e` is connected
(`e` is not a bridge). -/
def Conjecture721 : Prop :=
  ∀ (n : ℕ) (E : List (Fin n × Fin n)) (i : Fin E.length), Loopless E → Connected E →
    Connected (E.eraseIdx i) → acyc E * tau (E.eraseIdx i) ≤ acyc (E.eraseIdx i) * tau E

end OpenProblemsLab.OkTutte
