import Mathlib

/-!
# HT-1: the path does not maximize the hitting time index

For a connected graph `G` on `n` vertices let `E_i T_j` be the expected hitting time of `j` by the
simple random walk started at `i`. Palacios defined the *hitting time index*
`HT(G) = ∑_{i<j} max(E_i T_j, E_j T_i)` and conjectured that among connected `n`-vertex graphs it is
maximized by the path `P_n`. Palacios–Tamura–Wiberg–Petojević (arXiv:2611.34295, Section 3) disprove
this: the lollipop `L(6,4)` (a 4-clique with a 2-vertex path hanging off it) has `HT = 224`, while
`HT(P_6) = 223`.

Hitting times are characterised here by the first-step equations
`E_j T_j = 0` and `E_i T_j = 1 + (1/d_i) ∑_{k ~ i} E_k T_j` for `i ≠ j`.
`hittingTime_unique` proves (maximum principle) that on a connected graph these equations have at
most one solution, so the statement below is the conjecture and not a strengthening of it.
-/

namespace OpenProblemsLab.HittingTime

open Finset SimpleGraph

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `h i j` satisfies the first-step equations of expected hitting times `E_i T_j` of the simple
random walk on `G`. -/
def IsHittingTime (G : SimpleGraph V) [DecidableRel G.Adj] (h : V → V → ℝ) : Prop :=
  ∀ j, h j j = 0 ∧ ∀ i, i ≠ j → h i j = 1 + (∑ k ∈ G.neighborFinset i, h k j) / G.degree i

/-- Maximum principle: a function vanishing at `j` that equals the average of its neighbours at
every other vertex of a connected graph is `≤ 0` everywhere. -/
theorem le_zero_of_harmonic (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (j : V) (f : V → ℝ) (hj : f j = 0)
    (hf : ∀ i, i ≠ j → f i = (∑ k ∈ G.neighborFinset i, f k) / G.degree i) : ∀ i, f i ≤ 0 := by
  classical
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ f ⟨j, Finset.mem_univ j⟩
  set M := f m
  have hmax : ∀ i, f i ≤ M := fun i => hm i (Finset.mem_univ i)
  -- at a maximum other than `j`, every neighbour is a maximum
  have spread : ∀ i, i ≠ j → f i = M → ∀ k, G.Adj i k → f k = M := by
    intro i hij hi k hik
    have hk : k ∈ G.neighborFinset i := (G.mem_neighborFinset i k).2 hik
    have hdeg : (0 : ℝ) < G.degree i := by
      have : 0 < G.degree i := Finset.card_pos.2 ⟨k, hk⟩
      exact_mod_cast this
    have hsum : ∑ k ∈ G.neighborFinset i, f k = ∑ _k ∈ G.neighborFinset i, M := by
      have h1 := hf i hij
      rw [hi, eq_div_iff hdeg.ne'] at h1
      rw [Finset.sum_const, nsmul_eq_mul, ← card_neighborFinset_eq_degree] at *
      linarith
    exact ((Finset.sum_eq_sum_iff_of_le (fun k _ => hmax k)).1 hsum) k hk
  have walk : ∀ u w (p : G.Walk u w), w = j → f u = M → f j = M := by
    intro u w p
    induction p with
    | nil => intro hw hu; exact hw ▸ hu
    | @cons u v w huv p ih =>
      intro hw hu
      by_cases huj : u = j
      · exact huj ▸ hu
      · exact ih hw (spread u huj hu v huv)
  have hM : M = 0 := by
    obtain ⟨p⟩ := hc.preconnected m j
    rw [← walk m j p rfl rfl, hj]
  intro i
  exact hM ▸ hmax i

/-- On a connected graph the first-step equations determine the hitting times uniquely. -/
theorem hittingTime_unique (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    {h h' : V → V → ℝ} (H : IsHittingTime G h) (H' : IsHittingTime G h') : h = h' := by
  funext i j
  have harm : ∀ s : ℝ, ∀ x, x ≠ j →
      s * (h x j - h' x j) =
        (∑ k ∈ G.neighborFinset x, s * (h k j - h' k j)) / G.degree x := by
    intro s x hx
    rw [(H j).2 x hx, (H' j).2 x hx, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  have z : ∀ s : ℝ, s * (h j j - h' j j) = 0 := by
    intro s; rw [(H j).1, (H' j).1]; ring
  have a := le_zero_of_harmonic G hc j (fun x => 1 * (h x j - h' x j)) (z 1) (harm 1) i
  have b := le_zero_of_harmonic G hc j (fun x => (-1) * (h x j - h' x j)) (z (-1)) (harm (-1)) i
  linarith

end General

/-- The hitting time index `HT = ∑_{i<j} max(h i j, h j i)`. -/
def htIndex {n : ℕ} (h : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then max (h i j) (h j i) else 0

instance (n : ℕ) : DecidableRel (pathGraph n).Adj := fun _ _ =>
  decidable_of_iff _ pathGraph_adj.symm

/-- Palacios's conjecture: the path `P_n` maximizes the hitting time index among connected graphs
on `n` vertices. -/
def PathMaximalityConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h hP : Fin n → Fin n → ℝ),
    G.Connected → IsHittingTime G h → IsHittingTime (pathGraph n) hP → htIndex h ≤ htIndex hP

/-- The lollipop `L(6,4)`: a clique on `{0,1,2,3}` and the path `3 – 4 – 5`. -/
def lollipop : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun a b => (a.val < 4 ∧ b.val < 4) ∨ (a.val = 3 ∧ b.val = 4) ∨
    (a.val = 4 ∧ b.val = 5)

instance : DecidableRel lollipop.Adj := fun a b => by
  unfold lollipop; infer_instance

theorem lollipop_connected : lollipop.Connected := by
  have h : ∀ v, lollipop.Reachable 0 v := by
    have a1 : lollipop.Adj 0 1 := by decide
    have a2 : lollipop.Adj 0 2 := by decide
    have a3 : lollipop.Adj 0 3 := by decide
    have a4 : lollipop.Adj 3 4 := by decide
    have a5 : lollipop.Adj 4 5 := by decide
    intro v
    fin_cases v
    · exact Reachable.refl _
    · exact a1.reachable
    · exact a2.reachable
    · exact a3.reachable
    · exact a3.reachable.trans a4.reachable
    · exact (a3.reachable.trans a4.reachable).trans a5.reachable
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

/-- Hitting times `E_i T_j` on `L(6,4)` (row `i`, column `j`). -/
def tL : Fin 6 → Fin 6 → ℤ :=
  ![![0, 4, 4, 3, 16, 31], ![4, 0, 4, 3, 16, 31], ![4, 4, 0, 3, 16, 31],
    ![5, 5, 5, 0, 13, 28], ![8, 8, 8, 3, 0, 15], ![9, 9, 9, 4, 1, 0]]

/-- Hitting times `E_i T_j` on `P_6`. -/
def tP : Fin 6 → Fin 6 → ℤ :=
  ![![0, 1, 4, 9, 16, 25], ![9, 0, 3, 8, 15, 24], ![16, 7, 0, 5, 12, 21],
    ![21, 12, 5, 0, 7, 16], ![24, 15, 8, 3, 0, 9], ![25, 16, 9, 4, 1, 0]]

/-- Integer tables satisfying the first-step equations (cleared of denominators) are hitting
times. -/
theorem isHittingTime_of_int (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (t : Fin 6 → Fin 6 → ℤ)
    (h0 : ∀ j, t j j = 0) (hdeg : ∀ i, 0 < G.degree i)
    (heq : ∀ i j, i ≠ j → t i j * G.degree i = G.degree i + ∑ k ∈ G.neighborFinset i, t k j) :
    IsHittingTime G (fun i j => (t i j : ℝ)) := by
  intro j
  refine ⟨by simp [h0 j], fun i hij => ?_⟩
  have hd : (0 : ℝ) < G.degree i := by exact_mod_cast hdeg i
  have e : ((t i j * G.degree i : ℤ) : ℝ) = ((G.degree i + ∑ k ∈ G.neighborFinset i, t k j : ℤ) : ℝ) :=
    congrArg _ (heq i j hij)
  push_cast at e
  field_simp
  linarith

theorem lollipop_hittingTime : IsHittingTime lollipop (fun i j => (tL i j : ℝ)) :=
  isHittingTime_of_int lollipop tL (by decide) (by decide) (by decide)

theorem path_hittingTime : IsHittingTime (pathGraph 6) (fun i j => (tP i j : ℝ)) :=
  isHittingTime_of_int (pathGraph 6) tP (by decide) (by decide) (by decide)

theorem htIndex_int (t : Fin 6 → Fin 6 → ℤ) :
    htIndex (fun i j => (t i j : ℝ)) =
      ((∑ i, ∑ j, if i < j then max (t i j) (t j i) else 0 : ℤ) : ℝ) := by
  unfold htIndex
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem htIndex_lollipop : htIndex (fun i j => (tL i j : ℝ)) = 224 := by
  rw [htIndex_int]; norm_cast

theorem htIndex_path : htIndex (fun i j => (tP i j : ℝ)) = 223 := by
  rw [htIndex_int]; norm_cast

/-- **HT-1.** The path does not maximize the hitting time index: `HT(L(6,4)) = 224 > 223 = HT(P_6)`. -/
theorem not_pathMaximalityConjecture : ¬ PathMaximalityConjecture := by
  intro hC
  have := hC 6 lollipop _ _ lollipop_connected lollipop_hittingTime path_hittingTime
  rw [htIndex_lollipop, htIndex_path] at this
  norm_num at this

end OpenProblemsLab.HittingTime
