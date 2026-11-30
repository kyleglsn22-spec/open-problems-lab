import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Santos's dual-diameter question for surfaces with boundary (Oberwolfach 2012)

F. Santos, problem session of the Oberwolfach workshop *Triangulations* (2012), Oberwolfach
Reports 9 (2012), p. 1480, problem 9: writing `f̄(2, n)` for the maximal diameter of the dual graph
of a triangulated surface with boundary on `n` vertices, is `f̄(2, n) ≤ n - 3`?

A. Ferudun (zenodo 10.5281/zenodo.23072344, eulersolve OWR-11786-023, Theorem 1.1(a)) answers no:
the complex `M7` on `{0, …, 6}` with the ten triangles
`012, 014, 035, 036, 045, 123, 235, 245, 246, 346`
(the real projective plane minus two disjoint open triangles) is a surface with boundary, and the
triangles `012` and `346` are at dual distance `5 > 7 - 3`.

Definitions follow Ferudun's Definition 2.1: a *surface* is a connected pure 2-complex in which
every vertex link is a path (with at least one edge) or a cycle; it has boundary if some edge lies
in exactly one triangle. The dual graph has the triangles as vertices, two triangles adjacent when
they share an edge (two vertices). A complex "on `n` vertices" uses every vertex of `Fin n`.
-/

namespace OpenProblemsLab.Santos

open Finset

variable {n : ℕ}

/-- Every face is a triangle. -/
def IsPure (K : Finset (Finset (Fin n))) : Prop := ∀ T ∈ K, T.card = 3

/-- Every vertex of `Fin n` lies in some triangle (the complex has exactly `n` vertices). -/
def CoversVertices (K : Finset (Finset (Fin n))) : Prop := ∀ v : Fin n, ∃ T ∈ K, v ∈ T

/-- Two vertices lying in a common triangle. -/
def SkelRel (K : Finset (Finset (Fin n))) (u w : Fin n) : Prop := ∃ T ∈ K, u ∈ T ∧ w ∈ T

/-- The 1-skeleton (graph of edges) of the complex. -/
def skeleton (K : Finset (Finset (Fin n))) : SimpleGraph (Fin n) := SimpleGraph.fromRel (SkelRel K)

/-- `w` is a vertex of the link of `v`: `vw` is an edge. -/
def LinkVert (K : Finset (Finset (Fin n))) (v w : Fin n) : Prop := w ≠ v ∧ SkelRel K v w

/-- `ab` is an edge of the link of `v`: `vab` is a triangle. -/
def LinkEdge (K : Finset (Finset (Fin n))) (v a b : Fin n) : Prop :=
  a ≠ b ∧ a ≠ v ∧ b ≠ v ∧ ({v, a, b} : Finset (Fin n)) ∈ K

/-- `a, b` are consecutive in the list `l` (in either order). -/
def Consec (l : List (Fin n)) (a b : Fin n) : Prop :=
  (a, b) ∈ l.zip l.tail ∨ (b, a) ∈ l.zip l.tail

/-- `a, b` are cyclically consecutive in the list `l` (in either order). -/
def ConsecCyc (l : List (Fin n)) (a b : Fin n) : Prop :=
  (a, b) ∈ l.zip (l.rotate 1) ∨ (b, a) ∈ l.zip (l.rotate 1)

instance (K : Finset (Finset (Fin n))) : DecidableRel (SkelRel K) := fun u w => by
  unfold SkelRel; infer_instance
instance (K : Finset (Finset (Fin n))) (v : Fin n) : DecidablePred (LinkVert K v) := fun w => by
  unfold LinkVert; infer_instance
instance (K : Finset (Finset (Fin n))) (v : Fin n) : DecidableRel (LinkEdge K v) := fun a b => by
  unfold LinkEdge; infer_instance
instance (l : List (Fin n)) : DecidableRel (Consec l) := fun a b => by
  unfold Consec; infer_instance
instance (l : List (Fin n)) : DecidableRel (ConsecCyc l) := fun a b => by
  unfold ConsecCyc; infer_instance
instance (K : Finset (Finset (Fin n))) : DecidableRel (skeleton K).Adj := fun u w => by
  unfold skeleton; infer_instance

/-- The link of `v` is a path with at least one edge, or a cycle: its vertices can be listed
without repetition as `a₀, …, a_k` so that its edges are exactly the consecutive pairs
(`k ≥ 1`), or exactly the cyclically consecutive pairs (`k ≥ 2`). -/
def LinkIsPathOrCycle (K : Finset (Finset (Fin n))) (v : Fin n) : Prop :=
  ∃ l : List (Fin n), l.Nodup ∧ (∀ w, LinkVert K v w ↔ w ∈ l) ∧
    ((2 ≤ l.length ∧ ∀ a b, LinkEdge K v a b ↔ Consec l a b) ∨
      (3 ≤ l.length ∧ ∀ a b, LinkEdge K v a b ↔ ConsecCyc l a b))

/-- A (triangulated) surface on the vertex set `Fin n` (Ferudun, Definition 2.1). -/
structure IsSurface (K : Finset (Finset (Fin n))) : Prop where
  pure : IsPure K
  covers : CoversVertices K
  connected : (skeleton K).Connected
  link : ∀ v, LinkIsPathOrCycle K v

/-- Some edge lies in exactly one triangle. -/
def HasBoundary (K : Finset (Finset (Fin n))) : Prop :=
  ∃ a b : Fin n, a ≠ b ∧ (K.filter fun T => a ∈ T ∧ b ∈ T).card = 1

/-- The dual graph: triangles, adjacent when they share an edge. -/
def dualGraph (K : Finset (Finset (Fin n))) : SimpleGraph {T // T ∈ K} :=
  SimpleGraph.fromRel fun S T => (S.1 ∩ T.1).card = 2

instance (K : Finset (Finset (Fin n))) : DecidableRel (dualGraph K).Adj := fun S T => by
  unfold dualGraph; infer_instance

/-- Santos's question, affirmative form: every surface with boundary on `n ≥ 3` vertices has dual
diameter at most `n - 3`, i.e. any two triangles are at dual distance at most `n - 3`. -/
def SantosQuestion : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ K : Finset (Finset (Fin n)), IsSurface K → HasBoundary K →
    ∀ S T : {T // T ∈ K}, (dualGraph K).dist S T ≤ n - 3

/-! ## The surface `M7` -/

/-- Ferudun's `M7`: the real projective plane minus two disjoint open triangles. -/
def M7 : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 1, 4}, {0, 3, 5}, {0, 3, 6}, {0, 4, 5},
   {1, 2, 3}, {2, 3, 5}, {2, 4, 5}, {2, 4, 6}, {3, 4, 6}}

theorem M7_connected : (skeleton M7).Connected := by
  have h : ∀ v : Fin 7, v = 0 ∨ (skeleton M7).Adj 0 v := by decide +kernel
  have : Nonempty (Fin 7) := ⟨0⟩
  refine ⟨fun u v => ?_⟩
  have r : ∀ w : Fin 7, (skeleton M7).Reachable 0 w := fun w => by
    rcases h w with rfl | hw
    · exact SimpleGraph.Reachable.refl _
    · exact hw.reachable
  exact (r u).symm.trans (r v)

/-- The vertex links, as listed by Ferudun (§3): paths for `v ≠ 5`, the 4-cycle `(0 3 2 4)` for
`v = 5`. -/
theorem M7_link : ∀ v, LinkIsPathOrCycle M7 v := by
  intro v
  fin_cases v
  · exact ⟨[2, 1, 4, 5, 3, 6], by decide +kernel⟩
  · exact ⟨[3, 2, 0, 4], by decide +kernel⟩
  · exact ⟨[0, 1, 3, 5, 4, 6], by decide +kernel⟩
  · exact ⟨[1, 2, 5, 0, 6, 4], by decide +kernel⟩
  · exact ⟨[1, 0, 5, 2, 6, 3], by decide +kernel⟩
  · exact ⟨[0, 3, 2, 4], by decide +kernel⟩
  · exact ⟨[0, 3, 4, 2], by decide +kernel⟩

theorem M7_isSurface : IsSurface M7 where
  pure := by unfold IsPure; decide +kernel
  covers := by unfold CoversVertices; decide +kernel
  connected := M7_connected
  link := M7_link

/-- The edge `02` lies only in the triangle `012`. -/
theorem M7_hasBoundary : HasBoundary M7 := ⟨0, 2, by decide +kernel⟩

/-! ## Dual distance from `012` to `346` -/

/-- Breadth-first layers from `012` (Ferudun §3). -/
def lev (T : Finset (Fin 7)) : ℕ :=
  if T = {0, 1, 2} then 0
  else if T = {0, 1, 4} ∨ T = {1, 2, 3} then 1
  else if T = {0, 4, 5} ∨ T = {2, 3, 5} then 2
  else if T = {0, 3, 5} ∨ T = {2, 4, 5} then 3
  else if T = {0, 3, 6} ∨ T = {2, 4, 6} then 4
  else 5

theorem lev_step : ∀ S ∈ M7, ∀ T ∈ M7, (S ∩ T).card = 2 → lev T ≤ lev S + 1 := by
  decide +kernel

theorem lev_walk {S T : {T // T ∈ M7}} (p : (dualGraph M7).Walk S T) :
    lev T.1 ≤ lev S.1 + p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have hab : lev b.1 ≤ lev a.1 + 1 := by
      rcases h.2 with h' | h'
      · exact lev_step a.1 a.2 b.1 b.2 h'
      · exact lev_step a.1 a.2 b.1 b.2 (by rw [inter_comm]; exact h')
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- `X = 012`, `Y = 346`. -/
def X : {T // T ∈ M7} := ⟨{0, 1, 2}, by decide +kernel⟩
def Y : {T // T ∈ M7} := ⟨{3, 4, 6}, by decide +kernel⟩

/-- A vertex of the dual graph of `M7`, from a triangle that is decided to lie in `M7`. -/
abbrev tri (T : Finset (Fin 7)) (h : T ∈ M7 := by decide +kernel) : {T // T ∈ M7} := ⟨T, h⟩

/-- The dual path `012, 123, 235, 245, 246, 346`. -/
def W : (dualGraph M7).Walk X Y :=
  .cons (v := tri {1, 2, 3}) (by decide +kernel) <|
  .cons (v := tri {2, 3, 5}) (by decide +kernel) <|
  .cons (v := tri {2, 4, 5}) (by decide +kernel) <|
  .cons (v := tri {2, 4, 6}) (by decide +kernel) <|
  .cons (by decide +kernel) .nil

theorem dist_X_Y : (dualGraph M7).dist X Y = 5 := by
  obtain ⟨p, hp⟩ := W.reachable.exists_walk_length_eq_dist
  have h1 := lev_walk p
  have h2 : (dualGraph M7).dist X Y ≤ W.length := (dualGraph M7).dist_le W
  have hW : W.length = 5 := rfl
  have e1 : lev X.1 = 0 := by decide +kernel
  have e2 : lev Y.1 = 5 := by decide +kernel
  omega

/-- **Santos's question has a negative answer**: `M7` is a surface with boundary on `7` vertices
whose dual diameter is at least `5 > 7 - 3`. -/
theorem not_santosQuestion : ¬ SantosQuestion := by
  intro h
  have := h 7 (by decide) M7 M7_isSurface M7_hasBoundary X Y
  rw [dist_X_Y] at this
  exact absurd this (by decide)

end OpenProblemsLab.Santos
