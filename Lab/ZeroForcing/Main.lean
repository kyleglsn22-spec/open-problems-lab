import Mathlib
/-!
# TXG-9: TxGraffiti–Davila Conjecture 9 (zero forcing vs domination in cubic graphs) is false

For a graph `G`, colour a vertex set `S` blue; a blue vertex with exactly one white neighbour forces
that neighbour blue. `S` is a *zero forcing set* if repeating this colours every vertex, and `Z(G)` is
the least size of a zero forcing set. `γ(G)` is the domination number.

**Conjecture 9** (R. Davila, "Another conjecture of TxGraffiti concerning zero forcing and domination
in graphs", arXiv:2406.19231v2, §4, "TxGraffiti – Open"): if `G` is a connected, cubic, and
diamond-free graph, then `Z(G) ≤ γ(G) + 2`.

Counterexample (Demonstrandum, 2026; artifacts repository `davila-conj9`): take two copies of
`K₃,₃`, subdivide one edge in each, and join the two subdivision vertices. This graph `G₁₄` on 14
vertices is connected, cubic and triangle-free (so diamond-free in every reading), with `γ = 4`
and `Z = 7`. Lean proves `γ ≤ 4` and `Z ≥ 7`, which is all the refutation needs.

Proof of `Z(G₁₄) ≥ 7`: a *fort* is a nonempty vertex set `F` such that no vertex outside `F` has
exactly one neighbour in `F`; a zero forcing set must meet every fort (`not_blue_of_fort`). `G₁₄`
has 28 minimal forts (`forts`), and a kernel search over all `2¹⁴` vertex subsets shows that every
set meeting all of them has at least 7 vertices (`hit_card`).

Vertex numbering: block A has sides `{0,1,2}`, `{3,4,5}` with edge `0–3` subdivided by `6`; block B
has sides `{7,8,9}`, `{10,11,12}` with edge `7–10` subdivided by `13`; the bridge is `6–13`.
-/

namespace OpenProblemsLab.ZeroForcing

open SimpleGraph Finset

/-! ## Definitions -/

/-- The vertices that end up blue when the zero forcing process starts from `S`: `S` itself, and
`w` whenever some blue `v` adjacent to `w` has all its other neighbours blue (so `w` is the unique
white neighbour of `v`). -/
inductive Blue {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Fin n → Prop
  | base {v : Fin n} : v ∈ S → Blue G S v
  | force {v w : Fin n} : Blue G S v → G.Adj v w →
      (∀ u, G.Adj v u → u ≠ w → Blue G S u) → Blue G S w

/-- `S` is a zero forcing set: the forcing process colours every vertex. -/
def IsZeroForcingSet {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ v, Blue G S v

/-- The zero forcing number `Z(G)`. -/
noncomputable def zeroForcingNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ S, IsZeroForcingSet G S ∧ S.card = k}

/-- `S` dominates `G`: every vertex is in `S` or has a neighbour in `S`. -/
def IsDominatingSet {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj v u

/-- The domination number `γ(G)`. -/
noncomputable def dominationNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ S, IsDominatingSet G S ∧ S.card = k}

/-- `G` contains no diamond (`K₄` minus an edge) as a subgraph, induced or not: there are no
distinct `a, b, c, d` with edges `ab, ac, bc, bd, cd`. This is the strongest reading of
"diamond-free", so refuting the conjecture under it refutes every reading. -/
def DiamondFree {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a b c d : Fin n, a ≠ d → G.Adj a b → G.Adj a c → G.Adj b c → G.Adj b d → G.Adj c d → False

/-- TxGraffiti–Davila Conjecture 9. -/
def DavilaConjecture9 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → G.IsRegularOfDegree 3 → DiamondFree G →
      zeroForcingNumber G ≤ dominationNumber G + 2

/-! ## Forts -/

/-- A zero forcing process never enters a fort that misses the starting set. -/
theorem not_blue_of_fort {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S F : Finset (Fin n)} (hF : ∀ u ∉ F, (G.neighborFinset u ∩ F).card ≠ 1)
    (hd : Disjoint F S) : ∀ v, Blue G S v → v ∉ F := by
  intro v hv
  induction hv with
  | base h => exact fun hF' => Finset.disjoint_left.mp hd hF' h
  | @force v w _ hadj _ ihv ihall =>
    intro hw
    apply hF v ihv
    rw [Finset.card_eq_one]
    refine ⟨w, Finset.ext fun u => ?_⟩
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hu, huF⟩
      by_contra hne
      exact ihall u hu hne huF
    · rintro rfl; exact ⟨hadj, hw⟩

/-! ## The graph `G₁₄` -/

/-- The 21 edges of `G₁₄`. -/
def edges : List (ℕ × ℕ) := [(0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (0, 6), (3, 6), (7, 11), (7, 12), (8, 10), (8, 11), (8, 12), (9, 10), (9, 11), (9, 12), (7, 13), (10, 13), (6, 13)]

/-- Adjacency as a Boolean function. -/
def adjB (u v : Fin 14) : Bool :=
  edges.any fun e => (e.1 == u.val && e.2 == v.val) || (e.1 == v.val && e.2 == u.val)

theorem adjB_symm : ∀ u v, adjB u v = adjB v u := by decide +kernel

theorem adjB_irrefl : ∀ u, adjB u u = false := by decide +kernel

/-- The graph `G₁₄`. -/
def G14 : SimpleGraph (Fin 14) where
  Adj u v := adjB u v = true
  symm := ⟨fun u v h => by rw [adjB_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [adjB_irrefl] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel G14.Adj := fun u v => inferInstanceAs (Decidable (adjB u v = true))

theorem G14_cubic : G14.IsRegularOfDegree 3 := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  revert v
  decide +kernel

/-- `G₁₄` has no triangle. -/
theorem G14_triangleFree : ∀ a b c : Fin 14, adjB a b = true → adjB b c = true → adjB a c = true →
    False := by decide +kernel

theorem G14_diamondFree : DiamondFree G14 :=
  fun a b c _ _ hab hac hbc _ _ => G14_triangleFree a b c hab hbc hac

/-- A BFS tree of `G₁₄` rooted at `0`: parent and depth. -/
def par : Fin 14 → Fin 14 := ![0, 4, 4, 6, 0, 0, 0, 13, 10, 10, 13, 7, 7, 6]

def rk : Fin 14 → ℕ := ![0, 2, 2, 2, 1, 1, 1, 3, 4, 4, 3, 4, 4, 2]

theorem par_spec : ∀ v : Fin 14, v ≠ 0 → adjB v (par v) = true ∧ rk (par v) < rk v := by
  decide +kernel

theorem rk_zero : ∀ v : Fin 14, rk v = 0 → v = 0 := by decide +kernel

theorem reach0 : ∀ d : ℕ, ∀ v : Fin 14, rk v ≤ d → G14.Reachable 0 v := by
  intro d
  induction d with
  | zero => intro v hv; rw [rk_zero v (Nat.le_zero.mp hv)]
  | succ d ih =>
    intro v hv
    by_cases h0 : v = 0
    · rw [h0]
    · obtain ⟨hadj, hlt⟩ := par_spec v h0
      exact (ih (par v) (by omega)).trans (show G14.Adj v (par v) from hadj).symm.reachable

theorem G14_connected : G14.Connected :=
  (connected_iff_exists_forall_reachable G14).mpr ⟨0, fun v => reach0 _ v le_rfl⟩

/-! ## Domination: `γ(G₁₄) ≤ 4` -/

theorem dom4 : IsDominatingSet G14 {0, 3, 7, 10} := by
  unfold IsDominatingSet
  decide +kernel

theorem domination_le : dominationNumber G14 ≤ 4 := Nat.sInf_le ⟨_, dom4, rfl⟩

/-! ## Zero forcing: `Z(G₁₄) ≥ 7` -/

/-- The 28 minimal forts of `G₁₄`. -/
def forts : List (Finset (Fin 14)) :=
  [{1, 2}, {0, 1, 3, 4}, {0, 2, 3, 4}, {0, 1, 3, 5}, {0, 2, 3, 5}, {4, 5}, {8, 9}, {7, 8, 10, 11}, {7, 9, 10, 11}, {7, 8, 10, 12}, {7, 9, 10, 12}, {11, 12}, {0, 1, 6, 7, 8, 13}, {0, 2, 6, 7, 8, 13}, {3, 4, 6, 7, 8, 13}, {3, 5, 6, 7, 8, 13}, {0, 1, 6, 7, 9, 13}, {0, 2, 6, 7, 9, 13}, {3, 4, 6, 7, 9, 13}, {3, 5, 6, 7, 9, 13}, {0, 1, 6, 10, 11, 13}, {0, 2, 6, 10, 11, 13}, {3, 4, 6, 10, 11, 13}, {3, 5, 6, 10, 11, 13}, {0, 1, 6, 10, 12, 13}, {0, 2, 6, 10, 12, 13}, {3, 4, 6, 10, 12, 13}, {3, 5, 6, 10, 12, 13}]

/-- Fort condition checked as a Boolean over the list. -/
theorem forts_ok : forts.all (fun F =>
    decide (F.Nonempty ∧ ∀ u : Fin 14, u ∉ F → (Finset.univ.filter (fun w => adjB u w = true) ∩ F).card ≠ 1)) = true := by
  decide +kernel

theorem forts_are_forts : ∀ F ∈ forts, F.Nonempty ∧
    ∀ u : Fin 14, u ∉ F → (Finset.univ.filter (fun w => adjB u w = true) ∩ F).card ≠ 1 := by
  intro F hF
  exact of_decide_eq_true (List.all_eq_true.mp forts_ok F hF)

/-- Every set meeting all 28 forts has at least 7 vertices: a kernel search over `2¹⁴` subsets,
split by the values of `b6` and `b13` to keep each check small. -/
theorem hit_card_ff : ∀ b0 b1 b2 b3 b4 b5 b7 b8 b9 b10 b11 b12 : Bool,
    ((b1 = true ∨ b2 = true) ∧
      (b0 = true ∨ b1 = true ∨ b3 = true ∨ b4 = true) ∧
      (b0 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true) ∧
      (b0 = true ∨ b1 = true ∨ b3 = true ∨ b5 = true) ∧
      (b0 = true ∨ b2 = true ∨ b3 = true ∨ b5 = true) ∧
      (b4 = true ∨ b5 = true) ∧
      (b8 = true ∨ b9 = true) ∧
      (b7 = true ∨ b8 = true ∨ b10 = true ∨ b11 = true) ∧
      (b7 = true ∨ b9 = true ∨ b10 = true ∨ b11 = true) ∧
      (b7 = true ∨ b8 = true ∨ b10 = true ∨ b12 = true) ∧
      (b7 = true ∨ b9 = true ∨ b10 = true ∨ b12 = true) ∧
      (b11 = true ∨ b12 = true) ∧
      (b0 = true ∨ b1 = true ∨ false = true ∨ b7 = true ∨ b8 = true ∨ false = true) ∧
      (b0 = true ∨ b2 = true ∨ false = true ∨ b7 = true ∨ b8 = true ∨ false = true) ∧
      (b3 = true ∨ b4 = true ∨ false = true ∨ b7 = true ∨ b8 = true ∨ false = true) ∧
      (b3 = true ∨ b5 = true ∨ false = true ∨ b7 = true ∨ b8 = true ∨ false = true) ∧
      (b0 = true ∨ b1 = true ∨ false = true ∨ b7 = true ∨ b9 = true ∨ false = true) ∧
      (b0 = true ∨ b2 = true ∨ false = true ∨ b7 = true ∨ b9 = true ∨ false = true) ∧
      (b3 = true ∨ b4 = true ∨ false = true ∨ b7 = true ∨ b9 = true ∨ false = true) ∧
      (b3 = true ∨ b5 = true ∨ false = true ∨ b7 = true ∨ b9 = true ∨ false = true) ∧
      (b0 = true ∨ b1 = true ∨ false = true ∨ b10 = true ∨ b11 = true ∨ false = true) ∧
      (b0 = true ∨ b2 = true ∨ false = true ∨ b10 = true ∨ b11 = true ∨ false = true) ∧
      (b3 = true ∨ b4 = true ∨ false = true ∨ b10 = true ∨ b11 = true ∨ false = true) ∧
      (b3 = true ∨ b5 = true ∨ false = true ∨ b10 = true ∨ b11 = true ∨ false = true) ∧
      (b0 = true ∨ b1 = true ∨ false = true ∨ b10 = true ∨ b12 = true ∨ false = true) ∧
      (b0 = true ∨ b2 = true ∨ false = true ∨ b10 = true ∨ b12 = true ∨ false = true) ∧
      (b3 = true ∨ b4 = true ∨ false = true ∨ b10 = true ∨ b12 = true ∨ false = true) ∧
      (b3 = true ∨ b5 = true ∨ false = true ∨ b10 = true ∨ b12 = true ∨ false = true)) →
      7 ≤ ∑ i, (![b0, b1, b2, b3, b4, b5, false, b7, b8, b9, b10, b11, b12, false] i).toNat := by
  set_option synthInstance.maxHeartbeats 0 in
  set_option synthInstance.maxSize 100000 in
  decide +kernel

theorem hit_card_ft : ∀ b0 b1 b2 b3 b4 b5 b7 b8 b9 b10 b11 b12 : Bool,
    ((b1 = true ∨ b2 = true) ∧
      (b0 = true ∨ b1 = true ∨ b3 = true ∨ b4 = true) ∧
      (b0 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true) ∧
      (b0 = true ∨ b1 = true ∨ b3 = true ∨ b5 = true) ∧
      (b0 = true ∨ b2 = true ∨ b3 = true ∨ b5 = true) ∧
      (b4 = true ∨ b5 = true) ∧
      (b8 = true ∨ b9 = true) ∧
      (b7 = true ∨ b8 = true ∨ b10 = true ∨ b11 = true) ∧
      (b7 = true ∨ b9 = true ∨ b10 = true ∨ b11 = true) ∧
      (b7 = true ∨ b8 = true ∨ b10 = true ∨ b12 = true) ∧
      (b7 = true ∨ b9 = true ∨ b10 = true ∨ b12 = true) ∧
      (b11 = true ∨ b12 = true) ∧
      (b0 = true ∨ b1 = true ∨ false = true ∨ b7 = true ∨ b8 = true ∨ true = true) ∧
      (b0 = true ∨ b2 = true ∨ false = true ∨ b7 = true ∨ b8 = true ∨ true = true) ∧
      (b3 = true ∨ b4 = true ∨ false = true ∨ b7 = true ∨ b8 = true ∨ true = true) ∧
      (b3 = true ∨ b5 = true ∨ false = true ∨ b7 = true ∨ b8 = true ∨ true = true) ∧
      (b0 = true ∨ b1 = true ∨ false = true ∨ b7 = true ∨ b9 = true ∨ true = true) ∧
      (b0 = true ∨ b2 = true ∨ false = true ∨ b7 = true ∨ b9 = true ∨ true = true) ∧
      (b3 = true ∨ b4 = true ∨ false = true ∨ b7 = true ∨ b9 = true ∨ true = true) ∧
      (b3 = true ∨ b5 = true ∨ false = true ∨ b7 = true ∨ b9 = true ∨ true = true) ∧
      (b0 = true ∨ b1 = true ∨ false = true ∨ b10 = true ∨ b11 = true ∨ true = true) ∧
      (b0 = true ∨ b2 = true ∨ false = true ∨ b10 = true ∨ b11 = true ∨ true = true) ∧
      (b3 = true ∨ b4 = true ∨ false = true ∨ b10 = true ∨ b11 = true ∨ true = true) ∧
      (b3 = true ∨ b5 = true ∨ false = true ∨ b10 = true ∨ b11 = true ∨ true = true) ∧
      (b0 = true ∨ b1 = true ∨ false = true ∨ b10 = true ∨ b12 = true ∨ true = true) ∧
      (b0 = true ∨ b2 = true ∨ false = true ∨ b10 = true ∨ b12 = true ∨ true = true) ∧
      (b3 = true ∨ b4 = true ∨ false = true ∨ b10 = true ∨ b12 = true ∨ true = true) ∧
      (b3 = true ∨ b5 = true ∨ false = true ∨ b10 = true ∨ b12 = true ∨ true = true)) →
      7 ≤ ∑ i, (![b0, b1, b2, b3, b4, b5, false, b7, b8, b9, b10, b11, b12, true] i).toNat := by
  set_option synthInstance.maxHeartbeats 0 in
  set_option synthInstance.maxSize 100000 in
  decide +kernel

theorem hit_card_tf : ∀ b0 b1 b2 b3 b4 b5 b7 b8 b9 b10 b11 b12 : Bool,
    ((b1 = true ∨ b2 = true) ∧
      (b0 = true ∨ b1 = true ∨ b3 = true ∨ b4 = true) ∧
      (b0 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true) ∧
      (b0 = true ∨ b1 = true ∨ b3 = true ∨ b5 = true) ∧
      (b0 = true ∨ b2 = true ∨ b3 = true ∨ b5 = true) ∧
      (b4 = true ∨ b5 = true) ∧
      (b8 = true ∨ b9 = true) ∧
      (b7 = true ∨ b8 = true ∨ b10 = true ∨ b11 = true) ∧
      (b7 = true ∨ b9 = true ∨ b10 = true ∨ b11 = true) ∧
      (b7 = true ∨ b8 = true ∨ b10 = true ∨ b12 = true) ∧
      (b7 = true ∨ b9 = true ∨ b10 = true ∨ b12 = true) ∧
      (b11 = true ∨ b12 = true) ∧
      (b0 = true ∨ b1 = true ∨ true = true ∨ b7 = true ∨ b8 = true ∨ false = true) ∧
      (b0 = true ∨ b2 = true ∨ true = true ∨ b7 = true ∨ b8 = true ∨ false = true) ∧
      (b3 = true ∨ b4 = true ∨ true = true ∨ b7 = true ∨ b8 = true ∨ false = true) ∧
      (b3 = true ∨ b5 = true ∨ true = true ∨ b7 = true ∨ b8 = true ∨ false = true) ∧
      (b0 = true ∨ b1 = true ∨ true = true ∨ b7 = true ∨ b9 = true ∨ false = true) ∧
      (b0 = true ∨ b2 = true ∨ true = true ∨ b7 = true ∨ b9 = true ∨ false = true) ∧
      (b3 = true ∨ b4 = true ∨ true = true ∨ b7 = true ∨ b9 = true ∨ false = true) ∧
      (b3 = true ∨ b5 = true ∨ true = true ∨ b7 = true ∨ b9 = true ∨ false = true) ∧
      (b0 = true ∨ b1 = true ∨ true = true ∨ b10 = true ∨ b11 = true ∨ false = true) ∧
      (b0 = true ∨ b2 = true ∨ true = true ∨ b10 = true ∨ b11 = true ∨ false = true) ∧
      (b3 = true ∨ b4 = true ∨ true = true ∨ b10 = true ∨ b11 = true ∨ false = true) ∧
      (b3 = true ∨ b5 = true ∨ true = true ∨ b10 = true ∨ b11 = true ∨ false = true) ∧
      (b0 = true ∨ b1 = true ∨ true = true ∨ b10 = true ∨ b12 = true ∨ false = true) ∧
      (b0 = true ∨ b2 = true ∨ true = true ∨ b10 = true ∨ b12 = true ∨ false = true) ∧
      (b3 = true ∨ b4 = true ∨ true = true ∨ b10 = true ∨ b12 = true ∨ false = true) ∧
      (b3 = true ∨ b5 = true ∨ true = true ∨ b10 = true ∨ b12 = true ∨ false = true)) →
      7 ≤ ∑ i, (![b0, b1, b2, b3, b4, b5, true, b7, b8, b9, b10, b11, b12, false] i).toNat := by
  set_option synthInstance.maxHeartbeats 0 in
  set_option synthInstance.maxSize 100000 in
  decide +kernel

theorem hit_card_tt : ∀ b0 b1 b2 b3 b4 b5 b7 b8 b9 b10 b11 b12 : Bool,
    ((b1 = true ∨ b2 = true) ∧
      (b0 = true ∨ b1 = true ∨ b3 = true ∨ b4 = true) ∧
      (b0 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true) ∧
      (b0 = true ∨ b1 = true ∨ b3 = true ∨ b5 = true) ∧
      (b0 = true ∨ b2 = true ∨ b3 = true ∨ b5 = true) ∧
      (b4 = true ∨ b5 = true) ∧
      (b8 = true ∨ b9 = true) ∧
      (b7 = true ∨ b8 = true ∨ b10 = true ∨ b11 = true) ∧
      (b7 = true ∨ b9 = true ∨ b10 = true ∨ b11 = true) ∧
      (b7 = true ∨ b8 = true ∨ b10 = true ∨ b12 = true) ∧
      (b7 = true ∨ b9 = true ∨ b10 = true ∨ b12 = true) ∧
      (b11 = true ∨ b12 = true) ∧
      (b0 = true ∨ b1 = true ∨ true = true ∨ b7 = true ∨ b8 = true ∨ true = true) ∧
      (b0 = true ∨ b2 = true ∨ true = true ∨ b7 = true ∨ b8 = true ∨ true = true) ∧
      (b3 = true ∨ b4 = true ∨ true = true ∨ b7 = true ∨ b8 = true ∨ true = true) ∧
      (b3 = true ∨ b5 = true ∨ true = true ∨ b7 = true ∨ b8 = true ∨ true = true) ∧
      (b0 = true ∨ b1 = true ∨ true = true ∨ b7 = true ∨ b9 = true ∨ true = true) ∧
      (b0 = true ∨ b2 = true ∨ true = true ∨ b7 = true ∨ b9 = true ∨ true = true) ∧
      (b3 = true ∨ b4 = true ∨ true = true ∨ b7 = true ∨ b9 = true ∨ true = true) ∧
      (b3 = true ∨ b5 = true ∨ true = true ∨ b7 = true ∨ b9 = true ∨ true = true) ∧
      (b0 = true ∨ b1 = true ∨ true = true ∨ b10 = true ∨ b11 = true ∨ true = true) ∧
      (b0 = true ∨ b2 = true ∨ true = true ∨ b10 = true ∨ b11 = true ∨ true = true) ∧
      (b3 = true ∨ b4 = true ∨ true = true ∨ b10 = true ∨ b11 = true ∨ true = true) ∧
      (b3 = true ∨ b5 = true ∨ true = true ∨ b10 = true ∨ b11 = true ∨ true = true) ∧
      (b0 = true ∨ b1 = true ∨ true = true ∨ b10 = true ∨ b12 = true ∨ true = true) ∧
      (b0 = true ∨ b2 = true ∨ true = true ∨ b10 = true ∨ b12 = true ∨ true = true) ∧
      (b3 = true ∨ b4 = true ∨ true = true ∨ b10 = true ∨ b12 = true ∨ true = true) ∧
      (b3 = true ∨ b5 = true ∨ true = true ∨ b10 = true ∨ b12 = true ∨ true = true)) →
      7 ≤ ∑ i, (![b0, b1, b2, b3, b4, b5, true, b7, b8, b9, b10, b11, b12, true] i).toNat := by
  set_option synthInstance.maxHeartbeats 0 in
  set_option synthInstance.maxSize 100000 in
  decide +kernel

theorem hit_card : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool,
    ((b1 = true ∨ b2 = true) ∧
      (b0 = true ∨ b1 = true ∨ b3 = true ∨ b4 = true) ∧
      (b0 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true) ∧
      (b0 = true ∨ b1 = true ∨ b3 = true ∨ b5 = true) ∧
      (b0 = true ∨ b2 = true ∨ b3 = true ∨ b5 = true) ∧
      (b4 = true ∨ b5 = true) ∧
      (b8 = true ∨ b9 = true) ∧
      (b7 = true ∨ b8 = true ∨ b10 = true ∨ b11 = true) ∧
      (b7 = true ∨ b9 = true ∨ b10 = true ∨ b11 = true) ∧
      (b7 = true ∨ b8 = true ∨ b10 = true ∨ b12 = true) ∧
      (b7 = true ∨ b9 = true ∨ b10 = true ∨ b12 = true) ∧
      (b11 = true ∨ b12 = true) ∧
      (b0 = true ∨ b1 = true ∨ b6 = true ∨ b7 = true ∨ b8 = true ∨ b13 = true) ∧
      (b0 = true ∨ b2 = true ∨ b6 = true ∨ b7 = true ∨ b8 = true ∨ b13 = true) ∧
      (b3 = true ∨ b4 = true ∨ b6 = true ∨ b7 = true ∨ b8 = true ∨ b13 = true) ∧
      (b3 = true ∨ b5 = true ∨ b6 = true ∨ b7 = true ∨ b8 = true ∨ b13 = true) ∧
      (b0 = true ∨ b1 = true ∨ b6 = true ∨ b7 = true ∨ b9 = true ∨ b13 = true) ∧
      (b0 = true ∨ b2 = true ∨ b6 = true ∨ b7 = true ∨ b9 = true ∨ b13 = true) ∧
      (b3 = true ∨ b4 = true ∨ b6 = true ∨ b7 = true ∨ b9 = true ∨ b13 = true) ∧
      (b3 = true ∨ b5 = true ∨ b6 = true ∨ b7 = true ∨ b9 = true ∨ b13 = true) ∧
      (b0 = true ∨ b1 = true ∨ b6 = true ∨ b10 = true ∨ b11 = true ∨ b13 = true) ∧
      (b0 = true ∨ b2 = true ∨ b6 = true ∨ b10 = true ∨ b11 = true ∨ b13 = true) ∧
      (b3 = true ∨ b4 = true ∨ b6 = true ∨ b10 = true ∨ b11 = true ∨ b13 = true) ∧
      (b3 = true ∨ b5 = true ∨ b6 = true ∨ b10 = true ∨ b11 = true ∨ b13 = true) ∧
      (b0 = true ∨ b1 = true ∨ b6 = true ∨ b10 = true ∨ b12 = true ∨ b13 = true) ∧
      (b0 = true ∨ b2 = true ∨ b6 = true ∨ b10 = true ∨ b12 = true ∨ b13 = true) ∧
      (b3 = true ∨ b4 = true ∨ b6 = true ∨ b10 = true ∨ b12 = true ∨ b13 = true) ∧
      (b3 = true ∨ b5 = true ∨ b6 = true ∨ b10 = true ∨ b12 = true ∨ b13 = true)) →
      7 ≤ ∑ i, (![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13] i).toNat := by
  intro b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
  cases b6 <;> cases b13
  · exact hit_card_ff b0 b1 b2 b3 b4 b5 b7 b8 b9 b10 b11 b12
  · exact hit_card_ft b0 b1 b2 b3 b4 b5 b7 b8 b9 b10 b11 b12
  · exact hit_card_tf b0 b1 b2 b3 b4 b5 b7 b8 b9 b10 b11 b12
  · exact hit_card_tt b0 b1 b2 b3 b4 b5 b7 b8 b9 b10 b11 b12

theorem sum_card {n : ℕ} (S : Finset (Fin n)) : ∑ i, (decide (i ∈ S)).toNat = S.card := by
  have : ∀ i : Fin n, (decide (i ∈ S)).toNat = if i ∈ S then 1 else 0 := by
    intro i; by_cases h : i ∈ S <;> simp [h]
  simp only [this, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]

theorem vec_eq (f : Fin 14 → Bool) : ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13] = f := by
  funext i; fin_cases i <;> rfl

theorem neighborFinset_eq (u : Fin 14) :
    G14.neighborFinset u = Finset.univ.filter (fun w => adjB u w = true) := by
  ext w; simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]; rfl

/-- A zero forcing set meets every fort. -/
theorem meets_forts (S : Finset (Fin 14)) (hS : IsZeroForcingSet G14 S) :
    ∀ F ∈ forts, ∃ i ∈ F, i ∈ S := by
  intro F hF
  obtain ⟨⟨v, hv⟩, hfort⟩ := forts_are_forts F hF
  by_contra hno
  have hd : Disjoint F S := Finset.disjoint_left.mpr fun i hiF hiS => hno ⟨i, hiF, hiS⟩
  exact not_blue_of_fort (G := G14) (fun u hu => by rw [neighborFinset_eq]; exact hfort u hu)
    hd v (hS v) hv

/-- Every zero forcing set of `G₁₄` has at least 7 vertices. -/
theorem card_ge_of_zf (S : Finset (Fin 14)) (hS : IsZeroForcingSet G14 S) : 7 ≤ S.card := by
  have hm := meets_forts S hS
  simp only [forts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at hm
  have h := hit_card (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (2 ∈ S)) (decide (3 ∈ S)) (decide (4 ∈ S)) (decide (5 ∈ S)) (decide (6 ∈ S)) (decide (7 ∈ S)) (decide (8 ∈ S)) (decide (9 ∈ S)) (decide (10 ∈ S)) (decide (11 ∈ S)) (decide (12 ∈ S)) (decide (13 ∈ S))
  simp only [decide_eq_true_eq] at h
  have h7 := h hm
  rw [vec_eq (fun i => decide (i ∈ S)), sum_card] at h7
  exact h7

/-- `Z(G₁₄) = 7`, witnessed by `{0, 1, 3, 4, 7, 8, 11}`; we only need the lower bound. -/
theorem zeroForcing_ge : 7 ≤ zeroForcingNumber G14 := by
  apply le_csInf
  · exact ⟨_, Finset.univ, fun v => Blue.base (Finset.mem_univ v), rfl⟩
  · rintro k ⟨S, hS, rfl⟩
    exact card_ge_of_zf S hS

/-- **Davila's Conjecture 9 is false**: `G₁₄` is a connected, cubic, diamond-free graph with
`Z(G₁₄) ≥ 7 > 6 ≥ γ(G₁₄) + 2`. -/
theorem not_davilaConjecture9 : ¬ DavilaConjecture9 := by
  intro h
  have := h 14 G14 G14_connected G14_cubic G14_diamondFree
  have := domination_le
  have := zeroForcing_ge
  omega

end OpenProblemsLab.ZeroForcing
