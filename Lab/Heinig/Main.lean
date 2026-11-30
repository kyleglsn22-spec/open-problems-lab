import Lab.Heinig.Defs
import Lab.Sportiello.Transfer

/-!
# HE-1: Heinig's near-square question has a negative answer (both readings)

Ferudun (zenodo 10.5281/zenodo.23004012, Theorem 1.1) showed that for every odd `n ≥ 7` the graph
`K_{s+1,s}` plus a matching inside the larger side has minimum degree `⌈n/2⌉` but no spanning copy of
Heinig's graph. We check the case `n = 7` for both readings: `G7` is 4-regular and contains neither
`H1 7` nor `H2 7`. The search over all relabellings uses the verified pruned enumerator
`OpenProblemsLab.Sportiello.pcount` (`Lab/Sportiello/Enum.lean`): the count of embeddings is 0.
-/

namespace OpenProblemsLab.Heinig

open Finset OpenProblemsLab.Sportiello

theorem G7_degree : ∀ v, 4 ≤ G7.degree v := by decide

/-- Every edge of `H` is mapped to an edge of `G7` (Boolean form). -/
def presB (H : Fin 7 → Fin 7 → Prop) [DecidableRel H] (f : Fin 7 → Fin 7) : Bool :=
  (List.finRange 7).all fun u => (List.finRange 7).all fun v => !decide (H u v) || decide (G7.Adj (f u) (f v))

theorem presB_iff (H : Fin 7 → Fin 7 → Prop) [DecidableRel H] (f : Fin 7 → Fin 7) :
    presB H f = true ↔ ∀ u v, H u v → G7.Adj (f u) (f v) := by
  simp only [presB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  exact forall₂_congr fun u v => by tauto

/-- Leaf weight: 1 for an embedding. -/
def gH (H : Fin 7 → Fin 7 → Prop) [DecidableRel H] (L : List (Fin 7)) : ℕ :=
  if (decide (L.length = 7) && injB (fL L) && presB H (fL L)) = true then 1 else 0

/-- Pruning: the new image `a` of vertex `acc.length` is unused, and every `H`-edge between it and an
earlier vertex goes to a `G7`-edge. -/
def okH (H : Fin 7 → Fin 7 → Prop) [DecidableRel H] (acc : List (Fin 7)) (a : Fin 7) : Bool :=
  if h : acc.length < 7 then
    !acc.contains a && (List.finRange 7).all fun u => !decide (u.val < acc.length) ||
      ((!decide (H u ⟨acc.length, h⟩) || decide (G7.Adj (acc.getD u 0) a)) &&
        (!decide (H ⟨acc.length, h⟩ u) || decide (G7.Adj a (acc.getD u 0))))
  else false

theorem gH_H (H : Fin 7 → Fin 7 → Prop) [DecidableRel H] (acc : List (Fin 7)) (a : Fin 7)
    (l : List (Fin 7)) (h : okH H acc a = false) : gH H (acc ++ a :: l) = 0 := by
  unfold gH; split_ifs with hc
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hlen, hinj⟩, hpres⟩ := hc
    set L := acc ++ a :: l with hL
    have hj : acc.length < 7 := by simp [L] at hlen; omega
    have hLeq : L = List.ofFn (fL L) := by
      apply List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
      rw [List.getElem_ofFn]
      simp only [fL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
    have hnd : L.Nodup := by rw [hLeq, List.nodup_ofFn]; exact (injB_iff _).1 hinj
    have hfj : fL L ⟨acc.length, hj⟩ = a := getD_append_eq _ _ _ _
    have hfu : ∀ u : Fin 7, u.val < acc.length → fL L u = acc.getD u 0 := fun u hu =>
      getD_append_lt _ _ _ _ hu
    have hp := (presB_iff H _).1 hpres
    have hok : okH H acc a = true := by
      simp only [okH, dif_pos hj, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
        List.mem_finRange, true_implies, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨?_, fun u => ?_⟩
      · rw [Bool.eq_false_iff]; intro hc
        have ha : a ∈ acc := by simpa using hc
        exact (List.nodup_append.1 hnd).2.2 a ha a (by simp) rfl
      · by_cases hu : u.val < acc.length
        · right
          refine ⟨?_, ?_⟩
          · by_cases h3 : H u ⟨acc.length, hj⟩
            · right; rw [← hfu u hu, ← hfj]; exact hp _ _ h3
            · left; simpa using h3
          · by_cases h3 : H ⟨acc.length, hj⟩ u
            · right; rw [← hfu u hu, ← hfj]; exact hp _ _ h3
            · left; simpa using h3
        · left; simpa using hu
    rw [hok] at h; exact absurd h (by decide)
  · rfl

theorem not_hasSpanningCopy (H : Fin 7 → Fin 7 → Prop) [DecidableRel H]
    (h0 : pcount (okH H) (gH H) 7 [] = 0) : ¬ HasSpanningCopy H G7 := by
  rintro ⟨φ, hφ⟩
  have hpos : 0 < (univ.filter fun σ : Equiv.Perm (Fin 7) =>
      ∀ u v, H u v → G7.Adj (σ u) (σ v)).card :=
    Finset.card_pos.2 ⟨φ, by simpa using hφ⟩
  rw [card_perm_filter (fun f => ∀ u v, H u v → G7.Adj (f u) (f v)), card_filter] at hpos
  have : (∑ f : Fin 7 → Fin 7, if Function.Bijective f ∧ (∀ u v, H u v → G7.Adj (f u) (f v))
      then 1 else 0) = ∑ f : Fin 7 → Fin 7, gH H (List.ofFn f) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [gH, fL_ofFn, List.length_ofFn, ← Finite.injective_iff_bijective, ← injB_iff,
      ← presB_iff]
    by_cases h1 : injB f <;> by_cases h2 : presB H f <;> simp [h1, h2]
  rw [this, sum_ofFn_eq_pcount (okH H) (gH H) (gH_H H), h0] at hpos
  exact absurd hpos (lt_irrefl 0)

set_option maxRecDepth 100000 in
theorem count_H1 : pcount (okH (H1 7)) (gH (H1 7)) 7 [] = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem count_H2 : pcount (okH (H2 7)) (gH (H2 7)) 7 [] = 0 := by decide +kernel

/-- Heinig's Question 2 has a negative answer under reading (R1). -/
theorem not_heinigQuestion_R1 : ¬ HeinigQuestion H1 := fun h =>
  not_hasSpanningCopy _ count_H1 (h 7 (by decide) le_rfl G7 G7_degree)

/-- Heinig's Question 2 has a negative answer under reading (R2). -/
theorem not_heinigQuestion_R2 : ¬ HeinigQuestion H2 := fun h =>
  not_hasSpanningCopy _ count_H2 (h 7 (by decide) le_rfl G7 G7_degree)

end OpenProblemsLab.Heinig
