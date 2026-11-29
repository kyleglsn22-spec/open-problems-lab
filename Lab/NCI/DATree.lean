import Mathlib

/-!
# Dot-algebra trees and the Non-Cancelling Intersections conjecture (lattice form)

Definitions follow Wilhelm, arXiv:2608.27416, §2–§3 (Definition 3.1 and the sentence after Remark 3.3:
"The NCI conjecture states that every finite lattice has a winning da-tree").

* `mobius v` is the Möbius function `μ(v) = μ(v, ⊤)`: `μ(⊤) = 1` and `μ(v) = -∑_{u > v} μ(u)`.
* `S v = ↓v`; a da-tree has leaves labelled `∅` or `v ≠ ⊤` with `μ(v) ≠ 0`, and internal nodes `+`
  (disjoint union) and `-` (difference of a subset). It is winning if the root state is `P \ {⊤}`.

We also prove Wilhelm's Lemma 5.3 (signed leaf counts decide membership) for any finite poset with a top.
-/

namespace Lab.NCI

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α] [OrderTop α]
  [DecidableRel (α := α) (· ≤ ·)]

/-- The Möbius function `μ(v) = μ(v, ⊤)`, by well-founded recursion on `>`. -/
noncomputable def mobius : α → ℤ :=
  (wellFounded_gt (α := α)).fix fun v rec =>
    if v = ⊤ then 1 else -∑ u ∈ (univ.filter (fun u => v ≤ u ∧ v ≠ u)).attach, rec u.1 (by
      have h := (mem_filter.mp u.2).2; exact lt_of_le_of_ne h.1 h.2)

lemma mobius_eq (v : α) :
    mobius v = if v = ⊤ then 1 else -∑ u ∈ univ.filter (fun u => v ≤ u ∧ v ≠ u), mobius u := by
  rw [mobius, WellFounded.fix_eq]
  split_ifs
  · rfl
  · congr 1
    exact Finset.sum_attach (univ.filter (fun u => v ≤ u ∧ v ≠ u)) (fun u => mobius u)

/-- The set `S_v = ↓v`. -/
def S (v : α) : Finset α := univ.filter (· ≤ v)

/-- Dot-algebra trees (Definition 3.1); `leaf none` is the `∅` leaf. -/
inductive DATree (α : Type*)
  | leaf : Option α → DATree α
  | plus : DATree α → DATree α → DATree α
  | minus : DATree α → DATree α → DATree α

namespace DATree

/-- The state of a node. -/
def state : DATree α → Finset α
  | leaf none => ∅
  | leaf (some v) => S v
  | plus l r => l.state ∪ r.state
  | minus l r => l.state \ r.state

/-- Leaf labels are `∅` or `v ≠ ⊤` with `μ(v) ≠ 0`; `+` nodes need disjoint states and `-` nodes a subset. -/
noncomputable def Valid : DATree α → Prop
  | leaf none => True
  | leaf (some v) => v ≠ ⊤ ∧ mobius v ≠ 0
  | plus l r => l.Valid ∧ r.Valid ∧ Disjoint l.state r.state
  | minus l r => l.Valid ∧ r.Valid ∧ r.state ⊆ l.state

/-- A winning da-tree: valid, with root state `P \ {⊤}`. -/
def Winning (D : DATree α) : Prop := D.Valid ∧ D.state = univ.erase ⊤

/-- Every right child is a leaf. -/
def LeftLinear : DATree α → Prop
  | leaf _ => True
  | plus l r => l.LeftLinear ∧ ∃ x, r = leaf x
  | minus l r => l.LeftLinear ∧ ∃ x, r = leaf x

/-- Signed leaf count: `+1` for a leaf reached through an even number of right children of `-` nodes. -/
def cnt : DATree α → α → ℤ
  | leaf none, _ => 0
  | leaf (some v), b => if b = v then 1 else 0
  | plus l r, b => l.cnt b + r.cnt b
  | minus l r, b => l.cnt b - r.cnt b

/-- `net(a) = ∑_{b ≥ a} cnt(b)`. -/
def net (D : DATree α) (a : α) : ℤ := ∑ b ∈ univ.filter (fun b => a ≤ b), D.cnt b

/-- Wilhelm's Lemma 5.3: `net(a) = [a ∈ X]`. -/
lemma net_eq (a : α) : ∀ D : DATree α, D.Valid → D.net a = if a ∈ D.state then 1 else 0
  | leaf none, _ => by simp [net, cnt, state]
  | leaf (some v), _ => by
      simp only [net, cnt, state, S, mem_filter, mem_univ, true_and]
      rw [Finset.sum_ite_eq']; simp
  | plus l r, ⟨hl, hr, hd⟩ => by
      have e : (plus l r).net a = l.net a + r.net a := by
        simp [net, cnt, Finset.sum_add_distrib]
      rw [e, net_eq a l hl, net_eq a r hr]
      simp only [state, mem_union]
      by_cases h1 : a ∈ l.state
      · have h2 : a ∉ r.state := Finset.disjoint_left.mp hd h1
        simp [h1, h2]
      · by_cases h2 : a ∈ r.state <;> simp [h1, h2]
  | minus l r, ⟨hl, hr, hs⟩ => by
      have e : (minus l r).net a = l.net a - r.net a := by
        simp [net, cnt, Finset.sum_sub_distrib]
      rw [e, net_eq a l hl, net_eq a r hr]
      simp only [state, mem_sdiff]
      by_cases h2 : a ∈ r.state
      · have h1 : a ∈ l.state := hs h2
        simp [h1, h2]
      · by_cases h1 : a ∈ l.state <;> simp [h1, h2]

/-- Leaves are never `⊤` and never have `μ = 0`, so such vertices have signed count `0`. -/
lemma cnt_eq_zero (v : α) (hv : v = ⊤ ∨ mobius v = 0) :
    ∀ D : DATree α, D.Valid → D.cnt v = 0
  | leaf none, _ => rfl
  | leaf (some w), ⟨h1, h2⟩ => by
      simp only [cnt]
      split_ifs with h
      · subst h; rcases hv with h | h
        · exact absurd h h1
        · exact absurd h h2
      · rfl
  | plus l r, ⟨hl, hr, _⟩ => by simp [cnt, cnt_eq_zero v hv l hl, cnt_eq_zero v hv r hr]
  | minus l r, ⟨hl, hr, _⟩ => by simp [cnt, cnt_eq_zero v hv l hl, cnt_eq_zero v hv r hr]

end DATree

/-- **The NCI conjecture (lattice form).** Every finite lattice has a winning da-tree. -/
def NCIConjecture : Prop :=
  ∀ (β : Type) [Fintype β] [DecidableEq β] [Lattice β] [BoundedOrder β]
    [DecidableRel (α := β) (· ≤ ·)], ∃ D : DATree β, D.Winning

/-- The left-linear version (winning toggle sequences, Wilhelm arXiv:2608.19414). -/
def NCIConjectureLeftLinear : Prop :=
  ∀ (β : Type) [Fintype β] [DecidableEq β] [Lattice β] [BoundedOrder β]
    [DecidableRel (α := β) (· ≤ ·)], ∃ D : DATree β, D.Winning ∧ D.LeftLinear

end Lab.NCI
