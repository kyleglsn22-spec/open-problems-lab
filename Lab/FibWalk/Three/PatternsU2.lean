import Lab.FibWalk.Three.PatternsU

/-!
# Window case analyses behind `D₃ = U₃`, part 2

Second half of `Three/PatternsU.lean` (split only to keep each file under 3,000 lines;
nothing else changed). See that file for the explanation.
-/

-- Generated proofs: silence style linters (unused hypotheses, unreachable tactic branches).
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OpenProblemsLab.FibWalk

open Real
open scoped goldenRatio Classical

/-- Real-arithmetic core of the up window `4_3_5`. -/
theorem core_U_4_3_5 (x d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (e1 : d1 = x + (1 * φ - 1) ∨ d1 = x + (1 * φ - 1) - 1) (b1 : 0 ≤ d1 ∧ d1 < 1)
    (e2 : d2 = x + (2 * φ - 3) ∨ d2 = x + (2 * φ - 3) - 1) (b2 : 0 ≤ d2 ∧ d2 < 1)
    (e3 : d3 = x + (3 * φ - 4) ∨ d3 = x + (3 * φ - 4) - 1) (b3 : 0 ≤ d3 ∧ d3 < 1)
    (e4 : d4 = x + (4 * φ - 6) ∨ d4 = x + (4 * φ - 6) - 1) (b4 : 0 ≤ d4 ∧ d4 < 1)
    (e5 : d5 = x + (5 * φ - 8) ∨ d5 = x + (5 * φ - 8) - 1) (b5 : 0 ≤ d5 ∧ d5 < 1)
    (e6 : d6 = x + (6 * φ - 9) ∨ d6 = x + (6 * φ - 9) - 1) (b6 : 0 ≤ d6 ∧ d6 < 1)
    (e7 : d7 = x + (7 * φ - 11) ∨ d7 = x + (7 * φ - 11) - 1) (b7 : 0 ≤ d7 ∧ d7 < 1)
    (e8 : d8 = x + (8 * φ - 12) ∨ d8 = x + (8 * φ - 12) - 1) (b8 : 0 ≤ d8 ∧ d8 < 1)
    (e9 : d9 = x + (9 * φ - 14) ∨ d9 = x + (9 * φ - 14) - 1) (b9 : 0 ≤ d9 ∧ d9 < 1)
    (e10 : d10 = x + (10 * φ - 16) ∨ d10 = x + (10 * φ - 16) - 1) (b10 : 0 ≤ d10 ∧ d10 < 1)
    (e11 : d11 = x + (11 * φ - 17) ∨ d11 = x + (11 * φ - 17) - 1) (b11 : 0 ≤ d11 ∧ d11 < 1)
    (e12 : d12 = x + (12 * φ - 19) ∨ d12 = x + (12 * φ - 19) - 1) (b12 : 0 ≤ d12 ∧ d12 < 1)
    (t0 : η < x)
    (t1 : d1 < ρ)
    (t2 : d2 < ρ)
    (t3 : d3 < ρ)
    (t4 : η < d4)
    (t5 : d5 < ρ)
    (t6 : d6 < ρ)
    (t7 : η < d7)
    (t8 : d8 < ρ)
    (t9 : d9 < ρ)
    (t10 : d10 < ρ)
    (t11 : d11 < ρ)
    (t12 : η < d12)
    (s0_2 : 1 - θ₃ < x)
    (s0_5 : 1 - θ₅ < x)
    (s4_3 : 1 - θ₂ < d4)
    (s4_6 : 1 - θ₃ < d4)
    (s4_1 : 1 - θ₄ < d4)
    (s4_9 : 1 - θ₅ < d4)
    (s7_6 : 1 - θ₂ < d7)
    (s7_9 : 1 - θ₃ < d7)
    (s12_11 : 1 - θ₂ < d12)
    (s12_9 : 1 - θ₄ < d12) : False := by
  have hp := phi_bounds
  simp only [ρ, η, θ₂, θ₃, θ₄, θ₅, θ₆] at *
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨b1l, b1r⟩ := b1
  obtain ⟨b2l, b2r⟩ := b2
  obtain ⟨b3l, b3r⟩ := b3
  obtain ⟨b4l, b4r⟩ := b4
  obtain ⟨b5l, b5r⟩ := b5
  obtain ⟨b6l, b6r⟩ := b6
  obtain ⟨b7l, b7r⟩ := b7
  obtain ⟨b8l, b8r⟩ := b8
  obtain ⟨b9l, b9r⟩ := b9
  obtain ⟨b10l, b10r⟩ := b10
  obtain ⟨b11l, b11r⟩ := b11
  obtain ⟨b12l, b12r⟩ := b12
  rcases e1 with e1 | e1 <;> subst e1 <;> (try linarith) <;>
    rcases e2 with e2 | e2 <;> subst e2 <;> (try linarith) <;>
    rcases e3 with e3 | e3 <;> subst e3 <;> (try linarith) <;>
    rcases e4 with e4 | e4 <;> subst e4 <;> (try linarith) <;>
    rcases e5 with e5 | e5 <;> subst e5 <;> (try linarith) <;>
    rcases e6 with e6 | e6 <;> subst e6 <;> (try linarith) <;>
    rcases e7 with e7 | e7 <;> subst e7 <;> (try linarith) <;>
    rcases e8 with e8 | e8 <;> subst e8 <;> (try linarith) <;>
    rcases e9 with e9 | e9 <;> subst e9 <;> (try linarith) <;>
    rcases e10 with e10 | e10 <;> subst e10 <;> (try linarith) <;>
    rcases e11 with e11 | e11 <;> subst e11 <;> (try linarith) <;>
    rcases e12 with e12 | e12 <;> subst e12 <;> (try linarith)

/-- No window `[n, n + 12]`, `n ≥ 105`, has `IsUp`-pattern `4_3_5` (members at offsets [0, 4, 7, 12]). -/
theorem pat_U_4_3_5 (n : ℕ) (hn : 105 ≤ n)
    (h : ∀ j ≤ 12, (IsUp (n + j) ↔ j = 0 ∨ j = 4 ∨ j = 7 ∨ j = 12)) : False := by
  have hp := phi_bounds
  have M0 : IsUp n := by simpa using (h 0 (by norm_num)).2 (by norm_num)
  have N1 : ¬ IsUp (n + 1) := fun hh => absurd ((h 1 (by norm_num)).1 hh) (by norm_num)
  have N2 : ¬ IsUp (n + 2) := fun hh => absurd ((h 2 (by norm_num)).1 hh) (by norm_num)
  have N3 : ¬ IsUp (n + 3) := fun hh => absurd ((h 3 (by norm_num)).1 hh) (by norm_num)
  have M4 : IsUp (n + 4) := (h 4 (by norm_num)).2 (by norm_num)
  have N5 : ¬ IsUp (n + 5) := fun hh => absurd ((h 5 (by norm_num)).1 hh) (by norm_num)
  have N6 : ¬ IsUp (n + 6) := fun hh => absurd ((h 6 (by norm_num)).1 hh) (by norm_num)
  have M7 : IsUp (n + 7) := (h 7 (by norm_num)).2 (by norm_num)
  have N8 : ¬ IsUp (n + 8) := fun hh => absurd ((h 8 (by norm_num)).1 hh) (by norm_num)
  have N9 : ¬ IsUp (n + 9) := fun hh => absurd ((h 9 (by norm_num)).1 hh) (by norm_num)
  have N10 : ¬ IsUp (n + 10) := fun hh => absurd ((h 10 (by norm_num)).1 hh) (by norm_num)
  have N11 : ¬ IsUp (n + 11) := fun hh => absurd ((h 11 (by norm_num)).1 hh) (by norm_num)
  have M12 : IsUp (n + 12) := (h 12 (by norm_num)).2 (by norm_num)
  exact core_U_4_3_5
    (δ n) (δ (n + 1)) (δ (n + 2)) (δ (n + 3)) (δ (n + 4)) (δ (n + 5)) (δ (n + 6)) (δ (n + 7)) (δ (n + 8)) (δ (n + 9)) (δ (n + 10)) (δ (n + 11)) (δ (n + 12))
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (by have := delta_add n 1 1 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 2 3 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 3 4 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 4 6 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 5 8 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 6 9 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 7 11 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 8 12 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 9 14 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 10 16 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 11 17 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 12 19 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    M0.lt_delta
    (isDown_of_not_isUp (by omega) N1).delta_lt
    (isDown_of_not_isUp (by omega) N2).delta_lt
    (isDown_of_not_isUp (by omega) N3).delta_lt
    M4.lt_delta
    (isDown_of_not_isUp (by omega) N5).delta_lt
    (isDown_of_not_isUp (by omega) N6).delta_lt
    M7.lt_delta
    (isDown_of_not_isUp (by omega) N8).delta_lt
    (isDown_of_not_isUp (by omega) N9).delta_lt
    (isDown_of_not_isUp (by omega) N10).delta_lt
    (isDown_of_not_isUp (by omega) N11).delta_lt
    M12.lt_delta
    (lt_of_not_ge fun hθ => N2 (by have hh := up_plus2 (N := n) (by omega) M0 hθ; rwa [show n + 2 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N5 (by have hh := up_plus5 (N := n) (by omega) M0 hθ; rwa [show n + 5 = n + 5 by omega] at hh))
    (lt_of_not_ge fun hθ => N3 (by have hh := up_minus1 (N := n + 4) (by omega) M4 hθ; rwa [show n + 4 - 1 = n + 3 by omega] at hh))
    (lt_of_not_ge fun hθ => N6 (by have hh := up_plus2 (N := n + 4) (by omega) M4 hθ; rwa [show n + 4 + 2 = n + 6 by omega] at hh))
    (lt_of_not_ge fun hθ => N1 (by have hh := up_minus3 (N := n + 4) (by omega) M4 hθ; rwa [show n + 4 - 3 = n + 1 by omega] at hh))
    (lt_of_not_ge fun hθ => N9 (by have hh := up_plus5 (N := n + 4) (by omega) M4 hθ; rwa [show n + 4 + 5 = n + 9 by omega] at hh))
    (lt_of_not_ge fun hθ => N6 (by have hh := up_minus1 (N := n + 7) (by omega) M7 hθ; rwa [show n + 7 - 1 = n + 6 by omega] at hh))
    (lt_of_not_ge fun hθ => N9 (by have hh := up_plus2 (N := n + 7) (by omega) M7 hθ; rwa [show n + 7 + 2 = n + 9 by omega] at hh))
    (lt_of_not_ge fun hθ => N11 (by have hh := up_minus1 (N := n + 12) (by omega) M12 hθ; rwa [show n + 12 - 1 = n + 11 by omega] at hh))
    (lt_of_not_ge fun hθ => N9 (by have hh := up_minus3 (N := n + 12) (by omega) M12 hθ; rwa [show n + 12 - 3 = n + 9 by omega] at hh))

/-- Real-arithmetic core of the up window `4_4_1`. -/
theorem core_U_4_4_1 (x d1 d2 d3 d4 d5 d6 d7 d8 d9 : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (e1 : d1 = x + (1 * φ - 1) ∨ d1 = x + (1 * φ - 1) - 1) (b1 : 0 ≤ d1 ∧ d1 < 1)
    (e2 : d2 = x + (2 * φ - 3) ∨ d2 = x + (2 * φ - 3) - 1) (b2 : 0 ≤ d2 ∧ d2 < 1)
    (e3 : d3 = x + (3 * φ - 4) ∨ d3 = x + (3 * φ - 4) - 1) (b3 : 0 ≤ d3 ∧ d3 < 1)
    (e4 : d4 = x + (4 * φ - 6) ∨ d4 = x + (4 * φ - 6) - 1) (b4 : 0 ≤ d4 ∧ d4 < 1)
    (e5 : d5 = x + (5 * φ - 8) ∨ d5 = x + (5 * φ - 8) - 1) (b5 : 0 ≤ d5 ∧ d5 < 1)
    (e6 : d6 = x + (6 * φ - 9) ∨ d6 = x + (6 * φ - 9) - 1) (b6 : 0 ≤ d6 ∧ d6 < 1)
    (e7 : d7 = x + (7 * φ - 11) ∨ d7 = x + (7 * φ - 11) - 1) (b7 : 0 ≤ d7 ∧ d7 < 1)
    (e8 : d8 = x + (8 * φ - 12) ∨ d8 = x + (8 * φ - 12) - 1) (b8 : 0 ≤ d8 ∧ d8 < 1)
    (e9 : d9 = x + (9 * φ - 14) ∨ d9 = x + (9 * φ - 14) - 1) (b9 : 0 ≤ d9 ∧ d9 < 1)
    (t0 : η < x)
    (t1 : d1 < ρ)
    (t2 : d2 < ρ)
    (t3 : d3 < ρ)
    (t4 : η < d4)
    (t5 : d5 < ρ)
    (t6 : d6 < ρ)
    (t7 : d7 < ρ)
    (t8 : η < d8)
    (t9 : η < d9)
    (s0_2 : 1 - θ₃ < x)
    (s0_5 : 1 - θ₅ < x)
    (s4_3 : 1 - θ₂ < d4)
    (s4_6 : 1 - θ₃ < d4)
    (s4_1 : 1 - θ₄ < d4)
    (s8_7 : 1 - θ₂ < d8)
    (s8_5 : 1 - θ₄ < d8)
    (s9_6 : 1 - θ₄ < d9)
    (s9_1 : 1 - θ₆ < d9) : False := by
  have hp := phi_bounds
  simp only [ρ, η, θ₂, θ₃, θ₄, θ₅, θ₆] at *
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨b1l, b1r⟩ := b1
  obtain ⟨b2l, b2r⟩ := b2
  obtain ⟨b3l, b3r⟩ := b3
  obtain ⟨b4l, b4r⟩ := b4
  obtain ⟨b5l, b5r⟩ := b5
  obtain ⟨b6l, b6r⟩ := b6
  obtain ⟨b7l, b7r⟩ := b7
  obtain ⟨b8l, b8r⟩ := b8
  obtain ⟨b9l, b9r⟩ := b9
  rcases e1 with e1 | e1 <;> subst e1 <;> (try linarith) <;>
    rcases e2 with e2 | e2 <;> subst e2 <;> (try linarith) <;>
    rcases e3 with e3 | e3 <;> subst e3 <;> (try linarith) <;>
    rcases e4 with e4 | e4 <;> subst e4 <;> (try linarith) <;>
    rcases e5 with e5 | e5 <;> subst e5 <;> (try linarith) <;>
    rcases e6 with e6 | e6 <;> subst e6 <;> (try linarith) <;>
    rcases e7 with e7 | e7 <;> subst e7 <;> (try linarith) <;>
    rcases e8 with e8 | e8 <;> subst e8 <;> (try linarith) <;>
    rcases e9 with e9 | e9 <;> subst e9 <;> (try linarith)

/-- No window `[n, n + 9]`, `n ≥ 105`, has `IsUp`-pattern `4_4_1` (members at offsets [0, 4, 8, 9]). -/
theorem pat_U_4_4_1 (n : ℕ) (hn : 105 ≤ n)
    (h : ∀ j ≤ 9, (IsUp (n + j) ↔ j = 0 ∨ j = 4 ∨ j = 8 ∨ j = 9)) : False := by
  have hp := phi_bounds
  have M0 : IsUp n := by simpa using (h 0 (by norm_num)).2 (by norm_num)
  have N1 : ¬ IsUp (n + 1) := fun hh => absurd ((h 1 (by norm_num)).1 hh) (by norm_num)
  have N2 : ¬ IsUp (n + 2) := fun hh => absurd ((h 2 (by norm_num)).1 hh) (by norm_num)
  have N3 : ¬ IsUp (n + 3) := fun hh => absurd ((h 3 (by norm_num)).1 hh) (by norm_num)
  have M4 : IsUp (n + 4) := (h 4 (by norm_num)).2 (by norm_num)
  have N5 : ¬ IsUp (n + 5) := fun hh => absurd ((h 5 (by norm_num)).1 hh) (by norm_num)
  have N6 : ¬ IsUp (n + 6) := fun hh => absurd ((h 6 (by norm_num)).1 hh) (by norm_num)
  have N7 : ¬ IsUp (n + 7) := fun hh => absurd ((h 7 (by norm_num)).1 hh) (by norm_num)
  have M8 : IsUp (n + 8) := (h 8 (by norm_num)).2 (by norm_num)
  have M9 : IsUp (n + 9) := (h 9 (by norm_num)).2 (by norm_num)
  exact core_U_4_4_1
    (δ n) (δ (n + 1)) (δ (n + 2)) (δ (n + 3)) (δ (n + 4)) (δ (n + 5)) (δ (n + 6)) (δ (n + 7)) (δ (n + 8)) (δ (n + 9))
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (by have := delta_add n 1 1 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 2 3 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 3 4 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 4 6 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 5 8 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 6 9 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 7 11 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 8 12 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 9 14 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    M0.lt_delta
    (isDown_of_not_isUp (by omega) N1).delta_lt
    (isDown_of_not_isUp (by omega) N2).delta_lt
    (isDown_of_not_isUp (by omega) N3).delta_lt
    M4.lt_delta
    (isDown_of_not_isUp (by omega) N5).delta_lt
    (isDown_of_not_isUp (by omega) N6).delta_lt
    (isDown_of_not_isUp (by omega) N7).delta_lt
    M8.lt_delta
    M9.lt_delta
    (lt_of_not_ge fun hθ => N2 (by have hh := up_plus2 (N := n) (by omega) M0 hθ; rwa [show n + 2 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N5 (by have hh := up_plus5 (N := n) (by omega) M0 hθ; rwa [show n + 5 = n + 5 by omega] at hh))
    (lt_of_not_ge fun hθ => N3 (by have hh := up_minus1 (N := n + 4) (by omega) M4 hθ; rwa [show n + 4 - 1 = n + 3 by omega] at hh))
    (lt_of_not_ge fun hθ => N6 (by have hh := up_plus2 (N := n + 4) (by omega) M4 hθ; rwa [show n + 4 + 2 = n + 6 by omega] at hh))
    (lt_of_not_ge fun hθ => N1 (by have hh := up_minus3 (N := n + 4) (by omega) M4 hθ; rwa [show n + 4 - 3 = n + 1 by omega] at hh))
    (lt_of_not_ge fun hθ => N7 (by have hh := up_minus1 (N := n + 8) (by omega) M8 hθ; rwa [show n + 8 - 1 = n + 7 by omega] at hh))
    (lt_of_not_ge fun hθ => N5 (by have hh := up_minus3 (N := n + 8) (by omega) M8 hθ; rwa [show n + 8 - 3 = n + 5 by omega] at hh))
    (lt_of_not_ge fun hθ => N6 (by have hh := up_minus3 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 3 = n + 6 by omega] at hh))
    (lt_of_not_ge fun hθ => N1 (by have hh := up_minus8 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 8 = n + 1 by omega] at hh))

/-- Real-arithmetic core of the up window `4_4_4`. -/
theorem core_U_4_4_4 (x d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (e1 : d1 = x + (1 * φ - 1) ∨ d1 = x + (1 * φ - 1) - 1) (b1 : 0 ≤ d1 ∧ d1 < 1)
    (e2 : d2 = x + (2 * φ - 3) ∨ d2 = x + (2 * φ - 3) - 1) (b2 : 0 ≤ d2 ∧ d2 < 1)
    (e3 : d3 = x + (3 * φ - 4) ∨ d3 = x + (3 * φ - 4) - 1) (b3 : 0 ≤ d3 ∧ d3 < 1)
    (e4 : d4 = x + (4 * φ - 6) ∨ d4 = x + (4 * φ - 6) - 1) (b4 : 0 ≤ d4 ∧ d4 < 1)
    (e5 : d5 = x + (5 * φ - 8) ∨ d5 = x + (5 * φ - 8) - 1) (b5 : 0 ≤ d5 ∧ d5 < 1)
    (e6 : d6 = x + (6 * φ - 9) ∨ d6 = x + (6 * φ - 9) - 1) (b6 : 0 ≤ d6 ∧ d6 < 1)
    (e7 : d7 = x + (7 * φ - 11) ∨ d7 = x + (7 * φ - 11) - 1) (b7 : 0 ≤ d7 ∧ d7 < 1)
    (e8 : d8 = x + (8 * φ - 12) ∨ d8 = x + (8 * φ - 12) - 1) (b8 : 0 ≤ d8 ∧ d8 < 1)
    (e9 : d9 = x + (9 * φ - 14) ∨ d9 = x + (9 * φ - 14) - 1) (b9 : 0 ≤ d9 ∧ d9 < 1)
    (e10 : d10 = x + (10 * φ - 16) ∨ d10 = x + (10 * φ - 16) - 1) (b10 : 0 ≤ d10 ∧ d10 < 1)
    (e11 : d11 = x + (11 * φ - 17) ∨ d11 = x + (11 * φ - 17) - 1) (b11 : 0 ≤ d11 ∧ d11 < 1)
    (e12 : d12 = x + (12 * φ - 19) ∨ d12 = x + (12 * φ - 19) - 1) (b12 : 0 ≤ d12 ∧ d12 < 1)
    (t0 : η < x)
    (t1 : d1 < ρ)
    (t2 : d2 < ρ)
    (t3 : d3 < ρ)
    (t4 : η < d4)
    (t5 : d5 < ρ)
    (t6 : d6 < ρ)
    (t7 : d7 < ρ)
    (t8 : η < d8)
    (t9 : d9 < ρ)
    (t10 : d10 < ρ)
    (t11 : d11 < ρ)
    (t12 : η < d12)
    (s0_2 : 1 - θ₃ < x)
    (s0_5 : 1 - θ₅ < x)
    (s4_3 : 1 - θ₂ < d4)
    (s4_6 : 1 - θ₃ < d4)
    (s4_1 : 1 - θ₄ < d4)
    (s4_9 : 1 - θ₅ < d4)
    (s8_7 : 1 - θ₂ < d8)
    (s8_10 : 1 - θ₃ < d8)
    (s8_5 : 1 - θ₄ < d8)
    (s12_11 : 1 - θ₂ < d12)
    (s12_9 : 1 - θ₄ < d12) : False := by
  have hp := phi_bounds
  simp only [ρ, η, θ₂, θ₃, θ₄, θ₅, θ₆] at *
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨b1l, b1r⟩ := b1
  obtain ⟨b2l, b2r⟩ := b2
  obtain ⟨b3l, b3r⟩ := b3
  obtain ⟨b4l, b4r⟩ := b4
  obtain ⟨b5l, b5r⟩ := b5
  obtain ⟨b6l, b6r⟩ := b6
  obtain ⟨b7l, b7r⟩ := b7
  obtain ⟨b8l, b8r⟩ := b8
  obtain ⟨b9l, b9r⟩ := b9
  obtain ⟨b10l, b10r⟩ := b10
  obtain ⟨b11l, b11r⟩ := b11
  obtain ⟨b12l, b12r⟩ := b12
  rcases e1 with e1 | e1 <;> subst e1 <;> (try linarith) <;>
    rcases e2 with e2 | e2 <;> subst e2 <;> (try linarith) <;>
    rcases e3 with e3 | e3 <;> subst e3 <;> (try linarith) <;>
    rcases e4 with e4 | e4 <;> subst e4 <;> (try linarith) <;>
    rcases e5 with e5 | e5 <;> subst e5 <;> (try linarith) <;>
    rcases e6 with e6 | e6 <;> subst e6 <;> (try linarith) <;>
    rcases e7 with e7 | e7 <;> subst e7 <;> (try linarith) <;>
    rcases e8 with e8 | e8 <;> subst e8 <;> (try linarith) <;>
    rcases e9 with e9 | e9 <;> subst e9 <;> (try linarith) <;>
    rcases e10 with e10 | e10 <;> subst e10 <;> (try linarith) <;>
    rcases e11 with e11 | e11 <;> subst e11 <;> (try linarith) <;>
    rcases e12 with e12 | e12 <;> subst e12 <;> (try linarith)

/-- No window `[n, n + 12]`, `n ≥ 105`, has `IsUp`-pattern `4_4_4` (members at offsets [0, 4, 8, 12]). -/
theorem pat_U_4_4_4 (n : ℕ) (hn : 105 ≤ n)
    (h : ∀ j ≤ 12, (IsUp (n + j) ↔ j = 0 ∨ j = 4 ∨ j = 8 ∨ j = 12)) : False := by
  have hp := phi_bounds
  have M0 : IsUp n := by simpa using (h 0 (by norm_num)).2 (by norm_num)
  have N1 : ¬ IsUp (n + 1) := fun hh => absurd ((h 1 (by norm_num)).1 hh) (by norm_num)
  have N2 : ¬ IsUp (n + 2) := fun hh => absurd ((h 2 (by norm_num)).1 hh) (by norm_num)
  have N3 : ¬ IsUp (n + 3) := fun hh => absurd ((h 3 (by norm_num)).1 hh) (by norm_num)
  have M4 : IsUp (n + 4) := (h 4 (by norm_num)).2 (by norm_num)
  have N5 : ¬ IsUp (n + 5) := fun hh => absurd ((h 5 (by norm_num)).1 hh) (by norm_num)
  have N6 : ¬ IsUp (n + 6) := fun hh => absurd ((h 6 (by norm_num)).1 hh) (by norm_num)
  have N7 : ¬ IsUp (n + 7) := fun hh => absurd ((h 7 (by norm_num)).1 hh) (by norm_num)
  have M8 : IsUp (n + 8) := (h 8 (by norm_num)).2 (by norm_num)
  have N9 : ¬ IsUp (n + 9) := fun hh => absurd ((h 9 (by norm_num)).1 hh) (by norm_num)
  have N10 : ¬ IsUp (n + 10) := fun hh => absurd ((h 10 (by norm_num)).1 hh) (by norm_num)
  have N11 : ¬ IsUp (n + 11) := fun hh => absurd ((h 11 (by norm_num)).1 hh) (by norm_num)
  have M12 : IsUp (n + 12) := (h 12 (by norm_num)).2 (by norm_num)
  exact core_U_4_4_4
    (δ n) (δ (n + 1)) (δ (n + 2)) (δ (n + 3)) (δ (n + 4)) (δ (n + 5)) (δ (n + 6)) (δ (n + 7)) (δ (n + 8)) (δ (n + 9)) (δ (n + 10)) (δ (n + 11)) (δ (n + 12))
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (by have := delta_add n 1 1 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 2 3 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 3 4 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 4 6 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 5 8 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 6 9 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 7 11 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 8 12 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 9 14 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 10 16 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 11 17 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 12 19 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    M0.lt_delta
    (isDown_of_not_isUp (by omega) N1).delta_lt
    (isDown_of_not_isUp (by omega) N2).delta_lt
    (isDown_of_not_isUp (by omega) N3).delta_lt
    M4.lt_delta
    (isDown_of_not_isUp (by omega) N5).delta_lt
    (isDown_of_not_isUp (by omega) N6).delta_lt
    (isDown_of_not_isUp (by omega) N7).delta_lt
    M8.lt_delta
    (isDown_of_not_isUp (by omega) N9).delta_lt
    (isDown_of_not_isUp (by omega) N10).delta_lt
    (isDown_of_not_isUp (by omega) N11).delta_lt
    M12.lt_delta
    (lt_of_not_ge fun hθ => N2 (by have hh := up_plus2 (N := n) (by omega) M0 hθ; rwa [show n + 2 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N5 (by have hh := up_plus5 (N := n) (by omega) M0 hθ; rwa [show n + 5 = n + 5 by omega] at hh))
    (lt_of_not_ge fun hθ => N3 (by have hh := up_minus1 (N := n + 4) (by omega) M4 hθ; rwa [show n + 4 - 1 = n + 3 by omega] at hh))
    (lt_of_not_ge fun hθ => N6 (by have hh := up_plus2 (N := n + 4) (by omega) M4 hθ; rwa [show n + 4 + 2 = n + 6 by omega] at hh))
    (lt_of_not_ge fun hθ => N1 (by have hh := up_minus3 (N := n + 4) (by omega) M4 hθ; rwa [show n + 4 - 3 = n + 1 by omega] at hh))
    (lt_of_not_ge fun hθ => N9 (by have hh := up_plus5 (N := n + 4) (by omega) M4 hθ; rwa [show n + 4 + 5 = n + 9 by omega] at hh))
    (lt_of_not_ge fun hθ => N7 (by have hh := up_minus1 (N := n + 8) (by omega) M8 hθ; rwa [show n + 8 - 1 = n + 7 by omega] at hh))
    (lt_of_not_ge fun hθ => N10 (by have hh := up_plus2 (N := n + 8) (by omega) M8 hθ; rwa [show n + 8 + 2 = n + 10 by omega] at hh))
    (lt_of_not_ge fun hθ => N5 (by have hh := up_minus3 (N := n + 8) (by omega) M8 hθ; rwa [show n + 8 - 3 = n + 5 by omega] at hh))
    (lt_of_not_ge fun hθ => N11 (by have hh := up_minus1 (N := n + 12) (by omega) M12 hθ; rwa [show n + 12 - 1 = n + 11 by omega] at hh))
    (lt_of_not_ge fun hθ => N9 (by have hh := up_minus3 (N := n + 12) (by omega) M12 hθ; rwa [show n + 12 - 3 = n + 9 by omega] at hh))

/-- Real-arithmetic core of the up window `4_5_3`. -/
theorem core_U_4_5_3 (x d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (e1 : d1 = x + (1 * φ - 1) ∨ d1 = x + (1 * φ - 1) - 1) (b1 : 0 ≤ d1 ∧ d1 < 1)
    (e2 : d2 = x + (2 * φ - 3) ∨ d2 = x + (2 * φ - 3) - 1) (b2 : 0 ≤ d2 ∧ d2 < 1)
    (e3 : d3 = x + (3 * φ - 4) ∨ d3 = x + (3 * φ - 4) - 1) (b3 : 0 ≤ d3 ∧ d3 < 1)
    (e4 : d4 = x + (4 * φ - 6) ∨ d4 = x + (4 * φ - 6) - 1) (b4 : 0 ≤ d4 ∧ d4 < 1)
    (e5 : d5 = x + (5 * φ - 8) ∨ d5 = x + (5 * φ - 8) - 1) (b5 : 0 ≤ d5 ∧ d5 < 1)
    (e6 : d6 = x + (6 * φ - 9) ∨ d6 = x + (6 * φ - 9) - 1) (b6 : 0 ≤ d6 ∧ d6 < 1)
    (e7 : d7 = x + (7 * φ - 11) ∨ d7 = x + (7 * φ - 11) - 1) (b7 : 0 ≤ d7 ∧ d7 < 1)
    (e8 : d8 = x + (8 * φ - 12) ∨ d8 = x + (8 * φ - 12) - 1) (b8 : 0 ≤ d8 ∧ d8 < 1)
    (e9 : d9 = x + (9 * φ - 14) ∨ d9 = x + (9 * φ - 14) - 1) (b9 : 0 ≤ d9 ∧ d9 < 1)
    (e10 : d10 = x + (10 * φ - 16) ∨ d10 = x + (10 * φ - 16) - 1) (b10 : 0 ≤ d10 ∧ d10 < 1)
    (e11 : d11 = x + (11 * φ - 17) ∨ d11 = x + (11 * φ - 17) - 1) (b11 : 0 ≤ d11 ∧ d11 < 1)
    (e12 : d12 = x + (12 * φ - 19) ∨ d12 = x + (12 * φ - 19) - 1) (b12 : 0 ≤ d12 ∧ d12 < 1)
    (t0 : η < x)
    (t1 : d1 < ρ)
    (t2 : d2 < ρ)
    (t3 : d3 < ρ)
    (t4 : η < d4)
    (t5 : d5 < ρ)
    (t6 : d6 < ρ)
    (t7 : d7 < ρ)
    (t8 : d8 < ρ)
    (t9 : η < d9)
    (t10 : d10 < ρ)
    (t11 : d11 < ρ)
    (t12 : η < d12)
    (s0_2 : 1 - θ₃ < x)
    (s0_5 : 1 - θ₅ < x)
    (s4_3 : 1 - θ₂ < d4)
    (s4_6 : 1 - θ₃ < d4)
    (s4_1 : 1 - θ₄ < d4)
    (s9_8 : 1 - θ₂ < d9)
    (s9_11 : 1 - θ₃ < d9)
    (s9_6 : 1 - θ₄ < d9)
    (s9_1 : 1 - θ₆ < d9)
    (s12_11 : 1 - θ₂ < d12) : False := by
  have hp := phi_bounds
  simp only [ρ, η, θ₂, θ₃, θ₄, θ₅, θ₆] at *
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨b1l, b1r⟩ := b1
  obtain ⟨b2l, b2r⟩ := b2
  obtain ⟨b3l, b3r⟩ := b3
  obtain ⟨b4l, b4r⟩ := b4
  obtain ⟨b5l, b5r⟩ := b5
  obtain ⟨b6l, b6r⟩ := b6
  obtain ⟨b7l, b7r⟩ := b7
  obtain ⟨b8l, b8r⟩ := b8
  obtain ⟨b9l, b9r⟩ := b9
  obtain ⟨b10l, b10r⟩ := b10
  obtain ⟨b11l, b11r⟩ := b11
  obtain ⟨b12l, b12r⟩ := b12
  rcases e1 with e1 | e1 <;> subst e1 <;> (try linarith) <;>
    rcases e2 with e2 | e2 <;> subst e2 <;> (try linarith) <;>
    rcases e3 with e3 | e3 <;> subst e3 <;> (try linarith) <;>
    rcases e4 with e4 | e4 <;> subst e4 <;> (try linarith) <;>
    rcases e5 with e5 | e5 <;> subst e5 <;> (try linarith) <;>
    rcases e6 with e6 | e6 <;> subst e6 <;> (try linarith) <;>
    rcases e7 with e7 | e7 <;> subst e7 <;> (try linarith) <;>
    rcases e8 with e8 | e8 <;> subst e8 <;> (try linarith) <;>
    rcases e9 with e9 | e9 <;> subst e9 <;> (try linarith) <;>
    rcases e10 with e10 | e10 <;> subst e10 <;> (try linarith) <;>
    rcases e11 with e11 | e11 <;> subst e11 <;> (try linarith) <;>
    rcases e12 with e12 | e12 <;> subst e12 <;> (try linarith)

/-- No window `[n, n + 12]`, `n ≥ 105`, has `IsUp`-pattern `4_5_3` (members at offsets [0, 4, 9, 12]). -/
theorem pat_U_4_5_3 (n : ℕ) (hn : 105 ≤ n)
    (h : ∀ j ≤ 12, (IsUp (n + j) ↔ j = 0 ∨ j = 4 ∨ j = 9 ∨ j = 12)) : False := by
  have hp := phi_bounds
  have M0 : IsUp n := by simpa using (h 0 (by norm_num)).2 (by norm_num)
  have N1 : ¬ IsUp (n + 1) := fun hh => absurd ((h 1 (by norm_num)).1 hh) (by norm_num)
  have N2 : ¬ IsUp (n + 2) := fun hh => absurd ((h 2 (by norm_num)).1 hh) (by norm_num)
  have N3 : ¬ IsUp (n + 3) := fun hh => absurd ((h 3 (by norm_num)).1 hh) (by norm_num)
  have M4 : IsUp (n + 4) := (h 4 (by norm_num)).2 (by norm_num)
  have N5 : ¬ IsUp (n + 5) := fun hh => absurd ((h 5 (by norm_num)).1 hh) (by norm_num)
  have N6 : ¬ IsUp (n + 6) := fun hh => absurd ((h 6 (by norm_num)).1 hh) (by norm_num)
  have N7 : ¬ IsUp (n + 7) := fun hh => absurd ((h 7 (by norm_num)).1 hh) (by norm_num)
  have N8 : ¬ IsUp (n + 8) := fun hh => absurd ((h 8 (by norm_num)).1 hh) (by norm_num)
  have M9 : IsUp (n + 9) := (h 9 (by norm_num)).2 (by norm_num)
  have N10 : ¬ IsUp (n + 10) := fun hh => absurd ((h 10 (by norm_num)).1 hh) (by norm_num)
  have N11 : ¬ IsUp (n + 11) := fun hh => absurd ((h 11 (by norm_num)).1 hh) (by norm_num)
  have M12 : IsUp (n + 12) := (h 12 (by norm_num)).2 (by norm_num)
  exact core_U_4_5_3
    (δ n) (δ (n + 1)) (δ (n + 2)) (δ (n + 3)) (δ (n + 4)) (δ (n + 5)) (δ (n + 6)) (δ (n + 7)) (δ (n + 8)) (δ (n + 9)) (δ (n + 10)) (δ (n + 11)) (δ (n + 12))
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (by have := delta_add n 1 1 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 2 3 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 3 4 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 4 6 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 5 8 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 6 9 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 7 11 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 8 12 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 9 14 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 10 16 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 11 17 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 12 19 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    M0.lt_delta
    (isDown_of_not_isUp (by omega) N1).delta_lt
    (isDown_of_not_isUp (by omega) N2).delta_lt
    (isDown_of_not_isUp (by omega) N3).delta_lt
    M4.lt_delta
    (isDown_of_not_isUp (by omega) N5).delta_lt
    (isDown_of_not_isUp (by omega) N6).delta_lt
    (isDown_of_not_isUp (by omega) N7).delta_lt
    (isDown_of_not_isUp (by omega) N8).delta_lt
    M9.lt_delta
    (isDown_of_not_isUp (by omega) N10).delta_lt
    (isDown_of_not_isUp (by omega) N11).delta_lt
    M12.lt_delta
    (lt_of_not_ge fun hθ => N2 (by have hh := up_plus2 (N := n) (by omega) M0 hθ; rwa [show n + 2 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N5 (by have hh := up_plus5 (N := n) (by omega) M0 hθ; rwa [show n + 5 = n + 5 by omega] at hh))
    (lt_of_not_ge fun hθ => N3 (by have hh := up_minus1 (N := n + 4) (by omega) M4 hθ; rwa [show n + 4 - 1 = n + 3 by omega] at hh))
    (lt_of_not_ge fun hθ => N6 (by have hh := up_plus2 (N := n + 4) (by omega) M4 hθ; rwa [show n + 4 + 2 = n + 6 by omega] at hh))
    (lt_of_not_ge fun hθ => N1 (by have hh := up_minus3 (N := n + 4) (by omega) M4 hθ; rwa [show n + 4 - 3 = n + 1 by omega] at hh))
    (lt_of_not_ge fun hθ => N8 (by have hh := up_minus1 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 1 = n + 8 by omega] at hh))
    (lt_of_not_ge fun hθ => N11 (by have hh := up_plus2 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 + 2 = n + 11 by omega] at hh))
    (lt_of_not_ge fun hθ => N6 (by have hh := up_minus3 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 3 = n + 6 by omega] at hh))
    (lt_of_not_ge fun hθ => N1 (by have hh := up_minus8 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 8 = n + 1 by omega] at hh))
    (lt_of_not_ge fun hθ => N11 (by have hh := up_minus1 (N := n + 12) (by omega) M12 hθ; rwa [show n + 12 - 1 = n + 11 by omega] at hh))

/-- Real-arithmetic core of the up window `4_5_5`. -/
theorem core_U_4_5_5 (x d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (e1 : d1 = x + (1 * φ - 1) ∨ d1 = x + (1 * φ - 1) - 1) (b1 : 0 ≤ d1 ∧ d1 < 1)
    (e2 : d2 = x + (2 * φ - 3) ∨ d2 = x + (2 * φ - 3) - 1) (b2 : 0 ≤ d2 ∧ d2 < 1)
    (e3 : d3 = x + (3 * φ - 4) ∨ d3 = x + (3 * φ - 4) - 1) (b3 : 0 ≤ d3 ∧ d3 < 1)
    (e4 : d4 = x + (4 * φ - 6) ∨ d4 = x + (4 * φ - 6) - 1) (b4 : 0 ≤ d4 ∧ d4 < 1)
    (e5 : d5 = x + (5 * φ - 8) ∨ d5 = x + (5 * φ - 8) - 1) (b5 : 0 ≤ d5 ∧ d5 < 1)
    (e6 : d6 = x + (6 * φ - 9) ∨ d6 = x + (6 * φ - 9) - 1) (b6 : 0 ≤ d6 ∧ d6 < 1)
    (e7 : d7 = x + (7 * φ - 11) ∨ d7 = x + (7 * φ - 11) - 1) (b7 : 0 ≤ d7 ∧ d7 < 1)
    (e8 : d8 = x + (8 * φ - 12) ∨ d8 = x + (8 * φ - 12) - 1) (b8 : 0 ≤ d8 ∧ d8 < 1)
    (e9 : d9 = x + (9 * φ - 14) ∨ d9 = x + (9 * φ - 14) - 1) (b9 : 0 ≤ d9 ∧ d9 < 1)
    (e10 : d10 = x + (10 * φ - 16) ∨ d10 = x + (10 * φ - 16) - 1) (b10 : 0 ≤ d10 ∧ d10 < 1)
    (e11 : d11 = x + (11 * φ - 17) ∨ d11 = x + (11 * φ - 17) - 1) (b11 : 0 ≤ d11 ∧ d11 < 1)
    (e12 : d12 = x + (12 * φ - 19) ∨ d12 = x + (12 * φ - 19) - 1) (b12 : 0 ≤ d12 ∧ d12 < 1)
    (e13 : d13 = x + (13 * φ - 21) ∨ d13 = x + (13 * φ - 21) - 1) (b13 : 0 ≤ d13 ∧ d13 < 1)
    (e14 : d14 = x + (14 * φ - 22) ∨ d14 = x + (14 * φ - 22) - 1) (b14 : 0 ≤ d14 ∧ d14 < 1)
    (t0 : η < x)
    (t1 : d1 < ρ)
    (t2 : d2 < ρ)
    (t3 : d3 < ρ)
    (t4 : η < d4)
    (t5 : d5 < ρ)
    (t6 : d6 < ρ)
    (t7 : d7 < ρ)
    (t8 : d8 < ρ)
    (t9 : η < d9)
    (t10 : d10 < ρ)
    (t11 : d11 < ρ)
    (t12 : d12 < ρ)
    (t13 : d13 < ρ)
    (t14 : η < d14)
    (s0_2 : 1 - θ₃ < x)
    (s0_5 : 1 - θ₅ < x)
    (s4_3 : 1 - θ₂ < d4)
    (s4_6 : 1 - θ₃ < d4)
    (s4_1 : 1 - θ₄ < d4)
    (s9_8 : 1 - θ₂ < d9)
    (s9_11 : 1 - θ₃ < d9)
    (s9_6 : 1 - θ₄ < d9)
    (s9_1 : 1 - θ₆ < d9)
    (s14_13 : 1 - θ₂ < d14)
    (s14_11 : 1 - θ₄ < d14)
    (s14_6 : 1 - θ₆ < d14) : False := by
  have hp := phi_bounds
  simp only [ρ, η, θ₂, θ₃, θ₄, θ₅, θ₆] at *
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨b1l, b1r⟩ := b1
  obtain ⟨b2l, b2r⟩ := b2
  obtain ⟨b3l, b3r⟩ := b3
  obtain ⟨b4l, b4r⟩ := b4
  obtain ⟨b5l, b5r⟩ := b5
  obtain ⟨b6l, b6r⟩ := b6
  obtain ⟨b7l, b7r⟩ := b7
  obtain ⟨b8l, b8r⟩ := b8
  obtain ⟨b9l, b9r⟩ := b9
  obtain ⟨b10l, b10r⟩ := b10
  obtain ⟨b11l, b11r⟩ := b11
  obtain ⟨b12l, b12r⟩ := b12
  obtain ⟨b13l, b13r⟩ := b13
  obtain ⟨b14l, b14r⟩ := b14
  rcases e1 with e1 | e1 <;> subst e1 <;> (try linarith) <;>
    rcases e2 with e2 | e2 <;> subst e2 <;> (try linarith) <;>
    rcases e3 with e3 | e3 <;> subst e3 <;> (try linarith) <;>
    rcases e4 with e4 | e4 <;> subst e4 <;> (try linarith) <;>
    rcases e5 with e5 | e5 <;> subst e5 <;> (try linarith) <;>
    rcases e6 with e6 | e6 <;> subst e6 <;> (try linarith) <;>
    rcases e7 with e7 | e7 <;> subst e7 <;> (try linarith) <;>
    rcases e8 with e8 | e8 <;> subst e8 <;> (try linarith) <;>
    rcases e9 with e9 | e9 <;> subst e9 <;> (try linarith) <;>
    rcases e10 with e10 | e10 <;> subst e10 <;> (try linarith) <;>
    rcases e11 with e11 | e11 <;> subst e11 <;> (try linarith) <;>
    rcases e12 with e12 | e12 <;> subst e12 <;> (try linarith) <;>
    rcases e13 with e13 | e13 <;> subst e13 <;> (try linarith) <;>
    rcases e14 with e14 | e14 <;> subst e14 <;> (try linarith)

/-- No window `[n, n + 14]`, `n ≥ 105`, has `IsUp`-pattern `4_5_5` (members at offsets [0, 4, 9, 14]). -/
theorem pat_U_4_5_5 (n : ℕ) (hn : 105 ≤ n)
    (h : ∀ j ≤ 14, (IsUp (n + j) ↔ j = 0 ∨ j = 4 ∨ j = 9 ∨ j = 14)) : False := by
  have hp := phi_bounds
  have M0 : IsUp n := by simpa using (h 0 (by norm_num)).2 (by norm_num)
  have N1 : ¬ IsUp (n + 1) := fun hh => absurd ((h 1 (by norm_num)).1 hh) (by norm_num)
  have N2 : ¬ IsUp (n + 2) := fun hh => absurd ((h 2 (by norm_num)).1 hh) (by norm_num)
  have N3 : ¬ IsUp (n + 3) := fun hh => absurd ((h 3 (by norm_num)).1 hh) (by norm_num)
  have M4 : IsUp (n + 4) := (h 4 (by norm_num)).2 (by norm_num)
  have N5 : ¬ IsUp (n + 5) := fun hh => absurd ((h 5 (by norm_num)).1 hh) (by norm_num)
  have N6 : ¬ IsUp (n + 6) := fun hh => absurd ((h 6 (by norm_num)).1 hh) (by norm_num)
  have N7 : ¬ IsUp (n + 7) := fun hh => absurd ((h 7 (by norm_num)).1 hh) (by norm_num)
  have N8 : ¬ IsUp (n + 8) := fun hh => absurd ((h 8 (by norm_num)).1 hh) (by norm_num)
  have M9 : IsUp (n + 9) := (h 9 (by norm_num)).2 (by norm_num)
  have N10 : ¬ IsUp (n + 10) := fun hh => absurd ((h 10 (by norm_num)).1 hh) (by norm_num)
  have N11 : ¬ IsUp (n + 11) := fun hh => absurd ((h 11 (by norm_num)).1 hh) (by norm_num)
  have N12 : ¬ IsUp (n + 12) := fun hh => absurd ((h 12 (by norm_num)).1 hh) (by norm_num)
  have N13 : ¬ IsUp (n + 13) := fun hh => absurd ((h 13 (by norm_num)).1 hh) (by norm_num)
  have M14 : IsUp (n + 14) := (h 14 (by norm_num)).2 (by norm_num)
  exact core_U_4_5_5
    (δ n) (δ (n + 1)) (δ (n + 2)) (δ (n + 3)) (δ (n + 4)) (δ (n + 5)) (δ (n + 6)) (δ (n + 7)) (δ (n + 8)) (δ (n + 9)) (δ (n + 10)) (δ (n + 11)) (δ (n + 12)) (δ (n + 13)) (δ (n + 14))
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (by have := delta_add n 1 1 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 2 3 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 3 4 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 4 6 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 5 8 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 6 9 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 7 11 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 8 12 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 9 14 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 10 16 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 11 17 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 12 19 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 13 21 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 14 22 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    M0.lt_delta
    (isDown_of_not_isUp (by omega) N1).delta_lt
    (isDown_of_not_isUp (by omega) N2).delta_lt
    (isDown_of_not_isUp (by omega) N3).delta_lt
    M4.lt_delta
    (isDown_of_not_isUp (by omega) N5).delta_lt
    (isDown_of_not_isUp (by omega) N6).delta_lt
    (isDown_of_not_isUp (by omega) N7).delta_lt
    (isDown_of_not_isUp (by omega) N8).delta_lt
    M9.lt_delta
    (isDown_of_not_isUp (by omega) N10).delta_lt
    (isDown_of_not_isUp (by omega) N11).delta_lt
    (isDown_of_not_isUp (by omega) N12).delta_lt
    (isDown_of_not_isUp (by omega) N13).delta_lt
    M14.lt_delta
    (lt_of_not_ge fun hθ => N2 (by have hh := up_plus2 (N := n) (by omega) M0 hθ; rwa [show n + 2 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N5 (by have hh := up_plus5 (N := n) (by omega) M0 hθ; rwa [show n + 5 = n + 5 by omega] at hh))
    (lt_of_not_ge fun hθ => N3 (by have hh := up_minus1 (N := n + 4) (by omega) M4 hθ; rwa [show n + 4 - 1 = n + 3 by omega] at hh))
    (lt_of_not_ge fun hθ => N6 (by have hh := up_plus2 (N := n + 4) (by omega) M4 hθ; rwa [show n + 4 + 2 = n + 6 by omega] at hh))
    (lt_of_not_ge fun hθ => N1 (by have hh := up_minus3 (N := n + 4) (by omega) M4 hθ; rwa [show n + 4 - 3 = n + 1 by omega] at hh))
    (lt_of_not_ge fun hθ => N8 (by have hh := up_minus1 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 1 = n + 8 by omega] at hh))
    (lt_of_not_ge fun hθ => N11 (by have hh := up_plus2 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 + 2 = n + 11 by omega] at hh))
    (lt_of_not_ge fun hθ => N6 (by have hh := up_minus3 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 3 = n + 6 by omega] at hh))
    (lt_of_not_ge fun hθ => N1 (by have hh := up_minus8 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 8 = n + 1 by omega] at hh))
    (lt_of_not_ge fun hθ => N13 (by have hh := up_minus1 (N := n + 14) (by omega) M14 hθ; rwa [show n + 14 - 1 = n + 13 by omega] at hh))
    (lt_of_not_ge fun hθ => N11 (by have hh := up_minus3 (N := n + 14) (by omega) M14 hθ; rwa [show n + 14 - 3 = n + 11 by omega] at hh))
    (lt_of_not_ge fun hθ => N6 (by have hh := up_minus8 (N := n + 14) (by omega) M14 hθ; rwa [show n + 14 - 8 = n + 6 by omega] at hh))

/-- Real-arithmetic core of the up window `5_1_3`. -/
theorem core_U_5_1_3 (x d1 d2 d3 d4 d5 d6 d7 d8 d9 : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (e1 : d1 = x + (1 * φ - 1) ∨ d1 = x + (1 * φ - 1) - 1) (b1 : 0 ≤ d1 ∧ d1 < 1)
    (e2 : d2 = x + (2 * φ - 3) ∨ d2 = x + (2 * φ - 3) - 1) (b2 : 0 ≤ d2 ∧ d2 < 1)
    (e3 : d3 = x + (3 * φ - 4) ∨ d3 = x + (3 * φ - 4) - 1) (b3 : 0 ≤ d3 ∧ d3 < 1)
    (e4 : d4 = x + (4 * φ - 6) ∨ d4 = x + (4 * φ - 6) - 1) (b4 : 0 ≤ d4 ∧ d4 < 1)
    (e5 : d5 = x + (5 * φ - 8) ∨ d5 = x + (5 * φ - 8) - 1) (b5 : 0 ≤ d5 ∧ d5 < 1)
    (e6 : d6 = x + (6 * φ - 9) ∨ d6 = x + (6 * φ - 9) - 1) (b6 : 0 ≤ d6 ∧ d6 < 1)
    (e7 : d7 = x + (7 * φ - 11) ∨ d7 = x + (7 * φ - 11) - 1) (b7 : 0 ≤ d7 ∧ d7 < 1)
    (e8 : d8 = x + (8 * φ - 12) ∨ d8 = x + (8 * φ - 12) - 1) (b8 : 0 ≤ d8 ∧ d8 < 1)
    (e9 : d9 = x + (9 * φ - 14) ∨ d9 = x + (9 * φ - 14) - 1) (b9 : 0 ≤ d9 ∧ d9 < 1)
    (t0 : η < x)
    (t1 : d1 < ρ)
    (t2 : d2 < ρ)
    (t3 : d3 < ρ)
    (t4 : d4 < ρ)
    (t5 : η < d5)
    (t6 : η < d6)
    (t7 : d7 < ρ)
    (t8 : d8 < ρ)
    (t9 : η < d9)
    (s0_2 : 1 - θ₃ < x)
    (s5_4 : 1 - θ₂ < d5)
    (s5_7 : 1 - θ₃ < d5)
    (s5_2 : 1 - θ₄ < d5)
    (s6_8 : 1 - θ₃ < d6)
    (s6_3 : 1 - θ₄ < d6)
    (s9_8 : 1 - θ₂ < d9)
    (s9_1 : 1 - θ₆ < d9) : False := by
  have hp := phi_bounds
  simp only [ρ, η, θ₂, θ₃, θ₄, θ₅, θ₆] at *
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨b1l, b1r⟩ := b1
  obtain ⟨b2l, b2r⟩ := b2
  obtain ⟨b3l, b3r⟩ := b3
  obtain ⟨b4l, b4r⟩ := b4
  obtain ⟨b5l, b5r⟩ := b5
  obtain ⟨b6l, b6r⟩ := b6
  obtain ⟨b7l, b7r⟩ := b7
  obtain ⟨b8l, b8r⟩ := b8
  obtain ⟨b9l, b9r⟩ := b9
  rcases e1 with e1 | e1 <;> subst e1 <;> (try linarith) <;>
    rcases e2 with e2 | e2 <;> subst e2 <;> (try linarith) <;>
    rcases e3 with e3 | e3 <;> subst e3 <;> (try linarith) <;>
    rcases e4 with e4 | e4 <;> subst e4 <;> (try linarith) <;>
    rcases e5 with e5 | e5 <;> subst e5 <;> (try linarith) <;>
    rcases e6 with e6 | e6 <;> subst e6 <;> (try linarith) <;>
    rcases e7 with e7 | e7 <;> subst e7 <;> (try linarith) <;>
    rcases e8 with e8 | e8 <;> subst e8 <;> (try linarith) <;>
    rcases e9 with e9 | e9 <;> subst e9 <;> (try linarith)

/-- No window `[n, n + 9]`, `n ≥ 105`, has `IsUp`-pattern `5_1_3` (members at offsets [0, 5, 6, 9]). -/
theorem pat_U_5_1_3 (n : ℕ) (hn : 105 ≤ n)
    (h : ∀ j ≤ 9, (IsUp (n + j) ↔ j = 0 ∨ j = 5 ∨ j = 6 ∨ j = 9)) : False := by
  have hp := phi_bounds
  have M0 : IsUp n := by simpa using (h 0 (by norm_num)).2 (by norm_num)
  have N1 : ¬ IsUp (n + 1) := fun hh => absurd ((h 1 (by norm_num)).1 hh) (by norm_num)
  have N2 : ¬ IsUp (n + 2) := fun hh => absurd ((h 2 (by norm_num)).1 hh) (by norm_num)
  have N3 : ¬ IsUp (n + 3) := fun hh => absurd ((h 3 (by norm_num)).1 hh) (by norm_num)
  have N4 : ¬ IsUp (n + 4) := fun hh => absurd ((h 4 (by norm_num)).1 hh) (by norm_num)
  have M5 : IsUp (n + 5) := (h 5 (by norm_num)).2 (by norm_num)
  have M6 : IsUp (n + 6) := (h 6 (by norm_num)).2 (by norm_num)
  have N7 : ¬ IsUp (n + 7) := fun hh => absurd ((h 7 (by norm_num)).1 hh) (by norm_num)
  have N8 : ¬ IsUp (n + 8) := fun hh => absurd ((h 8 (by norm_num)).1 hh) (by norm_num)
  have M9 : IsUp (n + 9) := (h 9 (by norm_num)).2 (by norm_num)
  exact core_U_5_1_3
    (δ n) (δ (n + 1)) (δ (n + 2)) (δ (n + 3)) (δ (n + 4)) (δ (n + 5)) (δ (n + 6)) (δ (n + 7)) (δ (n + 8)) (δ (n + 9))
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (by have := delta_add n 1 1 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 2 3 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 3 4 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 4 6 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 5 8 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 6 9 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 7 11 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 8 12 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 9 14 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    M0.lt_delta
    (isDown_of_not_isUp (by omega) N1).delta_lt
    (isDown_of_not_isUp (by omega) N2).delta_lt
    (isDown_of_not_isUp (by omega) N3).delta_lt
    (isDown_of_not_isUp (by omega) N4).delta_lt
    M5.lt_delta
    M6.lt_delta
    (isDown_of_not_isUp (by omega) N7).delta_lt
    (isDown_of_not_isUp (by omega) N8).delta_lt
    M9.lt_delta
    (lt_of_not_ge fun hθ => N2 (by have hh := up_plus2 (N := n) (by omega) M0 hθ; rwa [show n + 2 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N4 (by have hh := up_minus1 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 1 = n + 4 by omega] at hh))
    (lt_of_not_ge fun hθ => N7 (by have hh := up_plus2 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 + 2 = n + 7 by omega] at hh))
    (lt_of_not_ge fun hθ => N2 (by have hh := up_minus3 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 3 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N8 (by have hh := up_plus2 (N := n + 6) (by omega) M6 hθ; rwa [show n + 6 + 2 = n + 8 by omega] at hh))
    (lt_of_not_ge fun hθ => N3 (by have hh := up_minus3 (N := n + 6) (by omega) M6 hθ; rwa [show n + 6 - 3 = n + 3 by omega] at hh))
    (lt_of_not_ge fun hθ => N8 (by have hh := up_minus1 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 1 = n + 8 by omega] at hh))
    (lt_of_not_ge fun hθ => N1 (by have hh := up_minus8 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 8 = n + 1 by omega] at hh))

/-- Real-arithmetic core of the up window `5_2_2`. -/
theorem core_U_5_2_2 (x d1 d2 d3 d4 d5 d6 d7 d8 d9 : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (e1 : d1 = x + (1 * φ - 1) ∨ d1 = x + (1 * φ - 1) - 1) (b1 : 0 ≤ d1 ∧ d1 < 1)
    (e2 : d2 = x + (2 * φ - 3) ∨ d2 = x + (2 * φ - 3) - 1) (b2 : 0 ≤ d2 ∧ d2 < 1)
    (e3 : d3 = x + (3 * φ - 4) ∨ d3 = x + (3 * φ - 4) - 1) (b3 : 0 ≤ d3 ∧ d3 < 1)
    (e4 : d4 = x + (4 * φ - 6) ∨ d4 = x + (4 * φ - 6) - 1) (b4 : 0 ≤ d4 ∧ d4 < 1)
    (e5 : d5 = x + (5 * φ - 8) ∨ d5 = x + (5 * φ - 8) - 1) (b5 : 0 ≤ d5 ∧ d5 < 1)
    (e6 : d6 = x + (6 * φ - 9) ∨ d6 = x + (6 * φ - 9) - 1) (b6 : 0 ≤ d6 ∧ d6 < 1)
    (e7 : d7 = x + (7 * φ - 11) ∨ d7 = x + (7 * φ - 11) - 1) (b7 : 0 ≤ d7 ∧ d7 < 1)
    (e8 : d8 = x + (8 * φ - 12) ∨ d8 = x + (8 * φ - 12) - 1) (b8 : 0 ≤ d8 ∧ d8 < 1)
    (e9 : d9 = x + (9 * φ - 14) ∨ d9 = x + (9 * φ - 14) - 1) (b9 : 0 ≤ d9 ∧ d9 < 1)
    (t0 : η < x)
    (t1 : d1 < ρ)
    (t2 : d2 < ρ)
    (t3 : d3 < ρ)
    (t4 : d4 < ρ)
    (t5 : η < d5)
    (t6 : d6 < ρ)
    (t7 : η < d7)
    (t8 : d8 < ρ)
    (t9 : η < d9)
    (s0_2 : 1 - θ₃ < x)
    (s5_4 : 1 - θ₂ < d5)
    (s5_2 : 1 - θ₄ < d5)
    (s7_6 : 1 - θ₂ < d7)
    (s7_4 : 1 - θ₄ < d7)
    (s9_8 : 1 - θ₂ < d9)
    (s9_6 : 1 - θ₄ < d9)
    (s9_1 : 1 - θ₆ < d9) : False := by
  have hp := phi_bounds
  simp only [ρ, η, θ₂, θ₃, θ₄, θ₅, θ₆] at *
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨b1l, b1r⟩ := b1
  obtain ⟨b2l, b2r⟩ := b2
  obtain ⟨b3l, b3r⟩ := b3
  obtain ⟨b4l, b4r⟩ := b4
  obtain ⟨b5l, b5r⟩ := b5
  obtain ⟨b6l, b6r⟩ := b6
  obtain ⟨b7l, b7r⟩ := b7
  obtain ⟨b8l, b8r⟩ := b8
  obtain ⟨b9l, b9r⟩ := b9
  rcases e1 with e1 | e1 <;> subst e1 <;> (try linarith) <;>
    rcases e2 with e2 | e2 <;> subst e2 <;> (try linarith) <;>
    rcases e3 with e3 | e3 <;> subst e3 <;> (try linarith) <;>
    rcases e4 with e4 | e4 <;> subst e4 <;> (try linarith) <;>
    rcases e5 with e5 | e5 <;> subst e5 <;> (try linarith) <;>
    rcases e6 with e6 | e6 <;> subst e6 <;> (try linarith) <;>
    rcases e7 with e7 | e7 <;> subst e7 <;> (try linarith) <;>
    rcases e8 with e8 | e8 <;> subst e8 <;> (try linarith) <;>
    rcases e9 with e9 | e9 <;> subst e9 <;> (try linarith)

/-- No window `[n, n + 9]`, `n ≥ 105`, has `IsUp`-pattern `5_2_2` (members at offsets [0, 5, 7, 9]). -/
theorem pat_U_5_2_2 (n : ℕ) (hn : 105 ≤ n)
    (h : ∀ j ≤ 9, (IsUp (n + j) ↔ j = 0 ∨ j = 5 ∨ j = 7 ∨ j = 9)) : False := by
  have hp := phi_bounds
  have M0 : IsUp n := by simpa using (h 0 (by norm_num)).2 (by norm_num)
  have N1 : ¬ IsUp (n + 1) := fun hh => absurd ((h 1 (by norm_num)).1 hh) (by norm_num)
  have N2 : ¬ IsUp (n + 2) := fun hh => absurd ((h 2 (by norm_num)).1 hh) (by norm_num)
  have N3 : ¬ IsUp (n + 3) := fun hh => absurd ((h 3 (by norm_num)).1 hh) (by norm_num)
  have N4 : ¬ IsUp (n + 4) := fun hh => absurd ((h 4 (by norm_num)).1 hh) (by norm_num)
  have M5 : IsUp (n + 5) := (h 5 (by norm_num)).2 (by norm_num)
  have N6 : ¬ IsUp (n + 6) := fun hh => absurd ((h 6 (by norm_num)).1 hh) (by norm_num)
  have M7 : IsUp (n + 7) := (h 7 (by norm_num)).2 (by norm_num)
  have N8 : ¬ IsUp (n + 8) := fun hh => absurd ((h 8 (by norm_num)).1 hh) (by norm_num)
  have M9 : IsUp (n + 9) := (h 9 (by norm_num)).2 (by norm_num)
  exact core_U_5_2_2
    (δ n) (δ (n + 1)) (δ (n + 2)) (δ (n + 3)) (δ (n + 4)) (δ (n + 5)) (δ (n + 6)) (δ (n + 7)) (δ (n + 8)) (δ (n + 9))
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (by have := delta_add n 1 1 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 2 3 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 3 4 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 4 6 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 5 8 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 6 9 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 7 11 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 8 12 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 9 14 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    M0.lt_delta
    (isDown_of_not_isUp (by omega) N1).delta_lt
    (isDown_of_not_isUp (by omega) N2).delta_lt
    (isDown_of_not_isUp (by omega) N3).delta_lt
    (isDown_of_not_isUp (by omega) N4).delta_lt
    M5.lt_delta
    (isDown_of_not_isUp (by omega) N6).delta_lt
    M7.lt_delta
    (isDown_of_not_isUp (by omega) N8).delta_lt
    M9.lt_delta
    (lt_of_not_ge fun hθ => N2 (by have hh := up_plus2 (N := n) (by omega) M0 hθ; rwa [show n + 2 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N4 (by have hh := up_minus1 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 1 = n + 4 by omega] at hh))
    (lt_of_not_ge fun hθ => N2 (by have hh := up_minus3 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 3 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N6 (by have hh := up_minus1 (N := n + 7) (by omega) M7 hθ; rwa [show n + 7 - 1 = n + 6 by omega] at hh))
    (lt_of_not_ge fun hθ => N4 (by have hh := up_minus3 (N := n + 7) (by omega) M7 hθ; rwa [show n + 7 - 3 = n + 4 by omega] at hh))
    (lt_of_not_ge fun hθ => N8 (by have hh := up_minus1 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 1 = n + 8 by omega] at hh))
    (lt_of_not_ge fun hθ => N6 (by have hh := up_minus3 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 3 = n + 6 by omega] at hh))
    (lt_of_not_ge fun hθ => N1 (by have hh := up_minus8 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 8 = n + 1 by omega] at hh))

/-- Real-arithmetic core of the up window `5_2_5`. -/
theorem core_U_5_2_5 (x d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (e1 : d1 = x + (1 * φ - 1) ∨ d1 = x + (1 * φ - 1) - 1) (b1 : 0 ≤ d1 ∧ d1 < 1)
    (e2 : d2 = x + (2 * φ - 3) ∨ d2 = x + (2 * φ - 3) - 1) (b2 : 0 ≤ d2 ∧ d2 < 1)
    (e3 : d3 = x + (3 * φ - 4) ∨ d3 = x + (3 * φ - 4) - 1) (b3 : 0 ≤ d3 ∧ d3 < 1)
    (e4 : d4 = x + (4 * φ - 6) ∨ d4 = x + (4 * φ - 6) - 1) (b4 : 0 ≤ d4 ∧ d4 < 1)
    (e5 : d5 = x + (5 * φ - 8) ∨ d5 = x + (5 * φ - 8) - 1) (b5 : 0 ≤ d5 ∧ d5 < 1)
    (e6 : d6 = x + (6 * φ - 9) ∨ d6 = x + (6 * φ - 9) - 1) (b6 : 0 ≤ d6 ∧ d6 < 1)
    (e7 : d7 = x + (7 * φ - 11) ∨ d7 = x + (7 * φ - 11) - 1) (b7 : 0 ≤ d7 ∧ d7 < 1)
    (e8 : d8 = x + (8 * φ - 12) ∨ d8 = x + (8 * φ - 12) - 1) (b8 : 0 ≤ d8 ∧ d8 < 1)
    (e9 : d9 = x + (9 * φ - 14) ∨ d9 = x + (9 * φ - 14) - 1) (b9 : 0 ≤ d9 ∧ d9 < 1)
    (e10 : d10 = x + (10 * φ - 16) ∨ d10 = x + (10 * φ - 16) - 1) (b10 : 0 ≤ d10 ∧ d10 < 1)
    (e11 : d11 = x + (11 * φ - 17) ∨ d11 = x + (11 * φ - 17) - 1) (b11 : 0 ≤ d11 ∧ d11 < 1)
    (e12 : d12 = x + (12 * φ - 19) ∨ d12 = x + (12 * φ - 19) - 1) (b12 : 0 ≤ d12 ∧ d12 < 1)
    (t0 : η < x)
    (t1 : d1 < ρ)
    (t2 : d2 < ρ)
    (t3 : d3 < ρ)
    (t4 : d4 < ρ)
    (t5 : η < d5)
    (t6 : d6 < ρ)
    (t7 : η < d7)
    (t8 : d8 < ρ)
    (t9 : d9 < ρ)
    (t10 : d10 < ρ)
    (t11 : d11 < ρ)
    (t12 : η < d12)
    (s0_2 : 1 - θ₃ < x)
    (s5_4 : 1 - θ₂ < d5)
    (s5_2 : 1 - θ₄ < d5)
    (s5_10 : 1 - θ₅ < d5)
    (s7_6 : 1 - θ₂ < d7)
    (s7_9 : 1 - θ₃ < d7)
    (s7_4 : 1 - θ₄ < d7)
    (s12_11 : 1 - θ₂ < d12)
    (s12_9 : 1 - θ₄ < d12)
    (s12_4 : 1 - θ₆ < d12) : False := by
  have hp := phi_bounds
  simp only [ρ, η, θ₂, θ₃, θ₄, θ₅, θ₆] at *
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨b1l, b1r⟩ := b1
  obtain ⟨b2l, b2r⟩ := b2
  obtain ⟨b3l, b3r⟩ := b3
  obtain ⟨b4l, b4r⟩ := b4
  obtain ⟨b5l, b5r⟩ := b5
  obtain ⟨b6l, b6r⟩ := b6
  obtain ⟨b7l, b7r⟩ := b7
  obtain ⟨b8l, b8r⟩ := b8
  obtain ⟨b9l, b9r⟩ := b9
  obtain ⟨b10l, b10r⟩ := b10
  obtain ⟨b11l, b11r⟩ := b11
  obtain ⟨b12l, b12r⟩ := b12
  rcases e1 with e1 | e1 <;> subst e1 <;> (try linarith) <;>
    rcases e2 with e2 | e2 <;> subst e2 <;> (try linarith) <;>
    rcases e3 with e3 | e3 <;> subst e3 <;> (try linarith) <;>
    rcases e4 with e4 | e4 <;> subst e4 <;> (try linarith) <;>
    rcases e5 with e5 | e5 <;> subst e5 <;> (try linarith) <;>
    rcases e6 with e6 | e6 <;> subst e6 <;> (try linarith) <;>
    rcases e7 with e7 | e7 <;> subst e7 <;> (try linarith) <;>
    rcases e8 with e8 | e8 <;> subst e8 <;> (try linarith) <;>
    rcases e9 with e9 | e9 <;> subst e9 <;> (try linarith) <;>
    rcases e10 with e10 | e10 <;> subst e10 <;> (try linarith) <;>
    rcases e11 with e11 | e11 <;> subst e11 <;> (try linarith) <;>
    rcases e12 with e12 | e12 <;> subst e12 <;> (try linarith)

/-- No window `[n, n + 12]`, `n ≥ 105`, has `IsUp`-pattern `5_2_5` (members at offsets [0, 5, 7, 12]). -/
theorem pat_U_5_2_5 (n : ℕ) (hn : 105 ≤ n)
    (h : ∀ j ≤ 12, (IsUp (n + j) ↔ j = 0 ∨ j = 5 ∨ j = 7 ∨ j = 12)) : False := by
  have hp := phi_bounds
  have M0 : IsUp n := by simpa using (h 0 (by norm_num)).2 (by norm_num)
  have N1 : ¬ IsUp (n + 1) := fun hh => absurd ((h 1 (by norm_num)).1 hh) (by norm_num)
  have N2 : ¬ IsUp (n + 2) := fun hh => absurd ((h 2 (by norm_num)).1 hh) (by norm_num)
  have N3 : ¬ IsUp (n + 3) := fun hh => absurd ((h 3 (by norm_num)).1 hh) (by norm_num)
  have N4 : ¬ IsUp (n + 4) := fun hh => absurd ((h 4 (by norm_num)).1 hh) (by norm_num)
  have M5 : IsUp (n + 5) := (h 5 (by norm_num)).2 (by norm_num)
  have N6 : ¬ IsUp (n + 6) := fun hh => absurd ((h 6 (by norm_num)).1 hh) (by norm_num)
  have M7 : IsUp (n + 7) := (h 7 (by norm_num)).2 (by norm_num)
  have N8 : ¬ IsUp (n + 8) := fun hh => absurd ((h 8 (by norm_num)).1 hh) (by norm_num)
  have N9 : ¬ IsUp (n + 9) := fun hh => absurd ((h 9 (by norm_num)).1 hh) (by norm_num)
  have N10 : ¬ IsUp (n + 10) := fun hh => absurd ((h 10 (by norm_num)).1 hh) (by norm_num)
  have N11 : ¬ IsUp (n + 11) := fun hh => absurd ((h 11 (by norm_num)).1 hh) (by norm_num)
  have M12 : IsUp (n + 12) := (h 12 (by norm_num)).2 (by norm_num)
  exact core_U_5_2_5
    (δ n) (δ (n + 1)) (δ (n + 2)) (δ (n + 3)) (δ (n + 4)) (δ (n + 5)) (δ (n + 6)) (δ (n + 7)) (δ (n + 8)) (δ (n + 9)) (δ (n + 10)) (δ (n + 11)) (δ (n + 12))
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (by have := delta_add n 1 1 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 2 3 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 3 4 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 4 6 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 5 8 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 6 9 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 7 11 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 8 12 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 9 14 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 10 16 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 11 17 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 12 19 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    M0.lt_delta
    (isDown_of_not_isUp (by omega) N1).delta_lt
    (isDown_of_not_isUp (by omega) N2).delta_lt
    (isDown_of_not_isUp (by omega) N3).delta_lt
    (isDown_of_not_isUp (by omega) N4).delta_lt
    M5.lt_delta
    (isDown_of_not_isUp (by omega) N6).delta_lt
    M7.lt_delta
    (isDown_of_not_isUp (by omega) N8).delta_lt
    (isDown_of_not_isUp (by omega) N9).delta_lt
    (isDown_of_not_isUp (by omega) N10).delta_lt
    (isDown_of_not_isUp (by omega) N11).delta_lt
    M12.lt_delta
    (lt_of_not_ge fun hθ => N2 (by have hh := up_plus2 (N := n) (by omega) M0 hθ; rwa [show n + 2 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N4 (by have hh := up_minus1 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 1 = n + 4 by omega] at hh))
    (lt_of_not_ge fun hθ => N2 (by have hh := up_minus3 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 3 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N10 (by have hh := up_plus5 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 + 5 = n + 10 by omega] at hh))
    (lt_of_not_ge fun hθ => N6 (by have hh := up_minus1 (N := n + 7) (by omega) M7 hθ; rwa [show n + 7 - 1 = n + 6 by omega] at hh))
    (lt_of_not_ge fun hθ => N9 (by have hh := up_plus2 (N := n + 7) (by omega) M7 hθ; rwa [show n + 7 + 2 = n + 9 by omega] at hh))
    (lt_of_not_ge fun hθ => N4 (by have hh := up_minus3 (N := n + 7) (by omega) M7 hθ; rwa [show n + 7 - 3 = n + 4 by omega] at hh))
    (lt_of_not_ge fun hθ => N11 (by have hh := up_minus1 (N := n + 12) (by omega) M12 hθ; rwa [show n + 12 - 1 = n + 11 by omega] at hh))
    (lt_of_not_ge fun hθ => N9 (by have hh := up_minus3 (N := n + 12) (by omega) M12 hθ; rwa [show n + 12 - 3 = n + 9 by omega] at hh))
    (lt_of_not_ge fun hθ => N4 (by have hh := up_minus8 (N := n + 12) (by omega) M12 hθ; rwa [show n + 12 - 8 = n + 4 by omega] at hh))

/-- Real-arithmetic core of the up window `5_3_1`. -/
theorem core_U_5_3_1 (x d1 d2 d3 d4 d5 d6 d7 d8 d9 : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (e1 : d1 = x + (1 * φ - 1) ∨ d1 = x + (1 * φ - 1) - 1) (b1 : 0 ≤ d1 ∧ d1 < 1)
    (e2 : d2 = x + (2 * φ - 3) ∨ d2 = x + (2 * φ - 3) - 1) (b2 : 0 ≤ d2 ∧ d2 < 1)
    (e3 : d3 = x + (3 * φ - 4) ∨ d3 = x + (3 * φ - 4) - 1) (b3 : 0 ≤ d3 ∧ d3 < 1)
    (e4 : d4 = x + (4 * φ - 6) ∨ d4 = x + (4 * φ - 6) - 1) (b4 : 0 ≤ d4 ∧ d4 < 1)
    (e5 : d5 = x + (5 * φ - 8) ∨ d5 = x + (5 * φ - 8) - 1) (b5 : 0 ≤ d5 ∧ d5 < 1)
    (e6 : d6 = x + (6 * φ - 9) ∨ d6 = x + (6 * φ - 9) - 1) (b6 : 0 ≤ d6 ∧ d6 < 1)
    (e7 : d7 = x + (7 * φ - 11) ∨ d7 = x + (7 * φ - 11) - 1) (b7 : 0 ≤ d7 ∧ d7 < 1)
    (e8 : d8 = x + (8 * φ - 12) ∨ d8 = x + (8 * φ - 12) - 1) (b8 : 0 ≤ d8 ∧ d8 < 1)
    (e9 : d9 = x + (9 * φ - 14) ∨ d9 = x + (9 * φ - 14) - 1) (b9 : 0 ≤ d9 ∧ d9 < 1)
    (t0 : η < x)
    (t1 : d1 < ρ)
    (t2 : d2 < ρ)
    (t3 : d3 < ρ)
    (t4 : d4 < ρ)
    (t5 : η < d5)
    (t6 : d6 < ρ)
    (t7 : d7 < ρ)
    (t8 : η < d8)
    (t9 : η < d9)
    (s0_2 : 1 - θ₃ < x)
    (s5_4 : 1 - θ₂ < d5)
    (s5_7 : 1 - θ₃ < d5)
    (s5_2 : 1 - θ₄ < d5)
    (s8_7 : 1 - θ₂ < d8)
    (s9_6 : 1 - θ₄ < d9)
    (s9_1 : 1 - θ₆ < d9) : False := by
  have hp := phi_bounds
  simp only [ρ, η, θ₂, θ₃, θ₄, θ₅, θ₆] at *
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨b1l, b1r⟩ := b1
  obtain ⟨b2l, b2r⟩ := b2
  obtain ⟨b3l, b3r⟩ := b3
  obtain ⟨b4l, b4r⟩ := b4
  obtain ⟨b5l, b5r⟩ := b5
  obtain ⟨b6l, b6r⟩ := b6
  obtain ⟨b7l, b7r⟩ := b7
  obtain ⟨b8l, b8r⟩ := b8
  obtain ⟨b9l, b9r⟩ := b9
  rcases e1 with e1 | e1 <;> subst e1 <;> (try linarith) <;>
    rcases e2 with e2 | e2 <;> subst e2 <;> (try linarith) <;>
    rcases e3 with e3 | e3 <;> subst e3 <;> (try linarith) <;>
    rcases e4 with e4 | e4 <;> subst e4 <;> (try linarith) <;>
    rcases e5 with e5 | e5 <;> subst e5 <;> (try linarith) <;>
    rcases e6 with e6 | e6 <;> subst e6 <;> (try linarith) <;>
    rcases e7 with e7 | e7 <;> subst e7 <;> (try linarith) <;>
    rcases e8 with e8 | e8 <;> subst e8 <;> (try linarith) <;>
    rcases e9 with e9 | e9 <;> subst e9 <;> (try linarith)

/-- No window `[n, n + 9]`, `n ≥ 105`, has `IsUp`-pattern `5_3_1` (members at offsets [0, 5, 8, 9]). -/
theorem pat_U_5_3_1 (n : ℕ) (hn : 105 ≤ n)
    (h : ∀ j ≤ 9, (IsUp (n + j) ↔ j = 0 ∨ j = 5 ∨ j = 8 ∨ j = 9)) : False := by
  have hp := phi_bounds
  have M0 : IsUp n := by simpa using (h 0 (by norm_num)).2 (by norm_num)
  have N1 : ¬ IsUp (n + 1) := fun hh => absurd ((h 1 (by norm_num)).1 hh) (by norm_num)
  have N2 : ¬ IsUp (n + 2) := fun hh => absurd ((h 2 (by norm_num)).1 hh) (by norm_num)
  have N3 : ¬ IsUp (n + 3) := fun hh => absurd ((h 3 (by norm_num)).1 hh) (by norm_num)
  have N4 : ¬ IsUp (n + 4) := fun hh => absurd ((h 4 (by norm_num)).1 hh) (by norm_num)
  have M5 : IsUp (n + 5) := (h 5 (by norm_num)).2 (by norm_num)
  have N6 : ¬ IsUp (n + 6) := fun hh => absurd ((h 6 (by norm_num)).1 hh) (by norm_num)
  have N7 : ¬ IsUp (n + 7) := fun hh => absurd ((h 7 (by norm_num)).1 hh) (by norm_num)
  have M8 : IsUp (n + 8) := (h 8 (by norm_num)).2 (by norm_num)
  have M9 : IsUp (n + 9) := (h 9 (by norm_num)).2 (by norm_num)
  exact core_U_5_3_1
    (δ n) (δ (n + 1)) (δ (n + 2)) (δ (n + 3)) (δ (n + 4)) (δ (n + 5)) (δ (n + 6)) (δ (n + 7)) (δ (n + 8)) (δ (n + 9))
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (by have := delta_add n 1 1 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 2 3 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 3 4 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 4 6 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 5 8 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 6 9 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 7 11 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 8 12 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 9 14 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    M0.lt_delta
    (isDown_of_not_isUp (by omega) N1).delta_lt
    (isDown_of_not_isUp (by omega) N2).delta_lt
    (isDown_of_not_isUp (by omega) N3).delta_lt
    (isDown_of_not_isUp (by omega) N4).delta_lt
    M5.lt_delta
    (isDown_of_not_isUp (by omega) N6).delta_lt
    (isDown_of_not_isUp (by omega) N7).delta_lt
    M8.lt_delta
    M9.lt_delta
    (lt_of_not_ge fun hθ => N2 (by have hh := up_plus2 (N := n) (by omega) M0 hθ; rwa [show n + 2 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N4 (by have hh := up_minus1 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 1 = n + 4 by omega] at hh))
    (lt_of_not_ge fun hθ => N7 (by have hh := up_plus2 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 + 2 = n + 7 by omega] at hh))
    (lt_of_not_ge fun hθ => N2 (by have hh := up_minus3 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 3 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N7 (by have hh := up_minus1 (N := n + 8) (by omega) M8 hθ; rwa [show n + 8 - 1 = n + 7 by omega] at hh))
    (lt_of_not_ge fun hθ => N6 (by have hh := up_minus3 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 3 = n + 6 by omega] at hh))
    (lt_of_not_ge fun hθ => N1 (by have hh := up_minus8 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 8 = n + 1 by omega] at hh))

/-- Real-arithmetic core of the up window `5_3_4`. -/
theorem core_U_5_3_4 (x d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (e1 : d1 = x + (1 * φ - 1) ∨ d1 = x + (1 * φ - 1) - 1) (b1 : 0 ≤ d1 ∧ d1 < 1)
    (e2 : d2 = x + (2 * φ - 3) ∨ d2 = x + (2 * φ - 3) - 1) (b2 : 0 ≤ d2 ∧ d2 < 1)
    (e3 : d3 = x + (3 * φ - 4) ∨ d3 = x + (3 * φ - 4) - 1) (b3 : 0 ≤ d3 ∧ d3 < 1)
    (e4 : d4 = x + (4 * φ - 6) ∨ d4 = x + (4 * φ - 6) - 1) (b4 : 0 ≤ d4 ∧ d4 < 1)
    (e5 : d5 = x + (5 * φ - 8) ∨ d5 = x + (5 * φ - 8) - 1) (b5 : 0 ≤ d5 ∧ d5 < 1)
    (e6 : d6 = x + (6 * φ - 9) ∨ d6 = x + (6 * φ - 9) - 1) (b6 : 0 ≤ d6 ∧ d6 < 1)
    (e7 : d7 = x + (7 * φ - 11) ∨ d7 = x + (7 * φ - 11) - 1) (b7 : 0 ≤ d7 ∧ d7 < 1)
    (e8 : d8 = x + (8 * φ - 12) ∨ d8 = x + (8 * φ - 12) - 1) (b8 : 0 ≤ d8 ∧ d8 < 1)
    (e9 : d9 = x + (9 * φ - 14) ∨ d9 = x + (9 * φ - 14) - 1) (b9 : 0 ≤ d9 ∧ d9 < 1)
    (e10 : d10 = x + (10 * φ - 16) ∨ d10 = x + (10 * φ - 16) - 1) (b10 : 0 ≤ d10 ∧ d10 < 1)
    (e11 : d11 = x + (11 * φ - 17) ∨ d11 = x + (11 * φ - 17) - 1) (b11 : 0 ≤ d11 ∧ d11 < 1)
    (e12 : d12 = x + (12 * φ - 19) ∨ d12 = x + (12 * φ - 19) - 1) (b12 : 0 ≤ d12 ∧ d12 < 1)
    (t0 : η < x)
    (t1 : d1 < ρ)
    (t2 : d2 < ρ)
    (t3 : d3 < ρ)
    (t4 : d4 < ρ)
    (t5 : η < d5)
    (t6 : d6 < ρ)
    (t7 : d7 < ρ)
    (t8 : η < d8)
    (t9 : d9 < ρ)
    (t10 : d10 < ρ)
    (t11 : d11 < ρ)
    (t12 : η < d12)
    (s0_2 : 1 - θ₃ < x)
    (s5_4 : 1 - θ₂ < d5)
    (s5_7 : 1 - θ₃ < d5)
    (s5_2 : 1 - θ₄ < d5)
    (s5_10 : 1 - θ₅ < d5)
    (s8_7 : 1 - θ₂ < d8)
    (s8_10 : 1 - θ₃ < d8)
    (s12_11 : 1 - θ₂ < d12)
    (s12_9 : 1 - θ₄ < d12)
    (s12_4 : 1 - θ₆ < d12) : False := by
  have hp := phi_bounds
  simp only [ρ, η, θ₂, θ₃, θ₄, θ₅, θ₆] at *
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨b1l, b1r⟩ := b1
  obtain ⟨b2l, b2r⟩ := b2
  obtain ⟨b3l, b3r⟩ := b3
  obtain ⟨b4l, b4r⟩ := b4
  obtain ⟨b5l, b5r⟩ := b5
  obtain ⟨b6l, b6r⟩ := b6
  obtain ⟨b7l, b7r⟩ := b7
  obtain ⟨b8l, b8r⟩ := b8
  obtain ⟨b9l, b9r⟩ := b9
  obtain ⟨b10l, b10r⟩ := b10
  obtain ⟨b11l, b11r⟩ := b11
  obtain ⟨b12l, b12r⟩ := b12
  rcases e1 with e1 | e1 <;> subst e1 <;> (try linarith) <;>
    rcases e2 with e2 | e2 <;> subst e2 <;> (try linarith) <;>
    rcases e3 with e3 | e3 <;> subst e3 <;> (try linarith) <;>
    rcases e4 with e4 | e4 <;> subst e4 <;> (try linarith) <;>
    rcases e5 with e5 | e5 <;> subst e5 <;> (try linarith) <;>
    rcases e6 with e6 | e6 <;> subst e6 <;> (try linarith) <;>
    rcases e7 with e7 | e7 <;> subst e7 <;> (try linarith) <;>
    rcases e8 with e8 | e8 <;> subst e8 <;> (try linarith) <;>
    rcases e9 with e9 | e9 <;> subst e9 <;> (try linarith) <;>
    rcases e10 with e10 | e10 <;> subst e10 <;> (try linarith) <;>
    rcases e11 with e11 | e11 <;> subst e11 <;> (try linarith) <;>
    rcases e12 with e12 | e12 <;> subst e12 <;> (try linarith)

/-- No window `[n, n + 12]`, `n ≥ 105`, has `IsUp`-pattern `5_3_4` (members at offsets [0, 5, 8, 12]). -/
theorem pat_U_5_3_4 (n : ℕ) (hn : 105 ≤ n)
    (h : ∀ j ≤ 12, (IsUp (n + j) ↔ j = 0 ∨ j = 5 ∨ j = 8 ∨ j = 12)) : False := by
  have hp := phi_bounds
  have M0 : IsUp n := by simpa using (h 0 (by norm_num)).2 (by norm_num)
  have N1 : ¬ IsUp (n + 1) := fun hh => absurd ((h 1 (by norm_num)).1 hh) (by norm_num)
  have N2 : ¬ IsUp (n + 2) := fun hh => absurd ((h 2 (by norm_num)).1 hh) (by norm_num)
  have N3 : ¬ IsUp (n + 3) := fun hh => absurd ((h 3 (by norm_num)).1 hh) (by norm_num)
  have N4 : ¬ IsUp (n + 4) := fun hh => absurd ((h 4 (by norm_num)).1 hh) (by norm_num)
  have M5 : IsUp (n + 5) := (h 5 (by norm_num)).2 (by norm_num)
  have N6 : ¬ IsUp (n + 6) := fun hh => absurd ((h 6 (by norm_num)).1 hh) (by norm_num)
  have N7 : ¬ IsUp (n + 7) := fun hh => absurd ((h 7 (by norm_num)).1 hh) (by norm_num)
  have M8 : IsUp (n + 8) := (h 8 (by norm_num)).2 (by norm_num)
  have N9 : ¬ IsUp (n + 9) := fun hh => absurd ((h 9 (by norm_num)).1 hh) (by norm_num)
  have N10 : ¬ IsUp (n + 10) := fun hh => absurd ((h 10 (by norm_num)).1 hh) (by norm_num)
  have N11 : ¬ IsUp (n + 11) := fun hh => absurd ((h 11 (by norm_num)).1 hh) (by norm_num)
  have M12 : IsUp (n + 12) := (h 12 (by norm_num)).2 (by norm_num)
  exact core_U_5_3_4
    (δ n) (δ (n + 1)) (δ (n + 2)) (δ (n + 3)) (δ (n + 4)) (δ (n + 5)) (δ (n + 6)) (δ (n + 7)) (δ (n + 8)) (δ (n + 9)) (δ (n + 10)) (δ (n + 11)) (δ (n + 12))
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (by have := delta_add n 1 1 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 2 3 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 3 4 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 4 6 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 5 8 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 6 9 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 7 11 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 8 12 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 9 14 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 10 16 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 11 17 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 12 19 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    M0.lt_delta
    (isDown_of_not_isUp (by omega) N1).delta_lt
    (isDown_of_not_isUp (by omega) N2).delta_lt
    (isDown_of_not_isUp (by omega) N3).delta_lt
    (isDown_of_not_isUp (by omega) N4).delta_lt
    M5.lt_delta
    (isDown_of_not_isUp (by omega) N6).delta_lt
    (isDown_of_not_isUp (by omega) N7).delta_lt
    M8.lt_delta
    (isDown_of_not_isUp (by omega) N9).delta_lt
    (isDown_of_not_isUp (by omega) N10).delta_lt
    (isDown_of_not_isUp (by omega) N11).delta_lt
    M12.lt_delta
    (lt_of_not_ge fun hθ => N2 (by have hh := up_plus2 (N := n) (by omega) M0 hθ; rwa [show n + 2 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N4 (by have hh := up_minus1 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 1 = n + 4 by omega] at hh))
    (lt_of_not_ge fun hθ => N7 (by have hh := up_plus2 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 + 2 = n + 7 by omega] at hh))
    (lt_of_not_ge fun hθ => N2 (by have hh := up_minus3 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 3 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N10 (by have hh := up_plus5 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 + 5 = n + 10 by omega] at hh))
    (lt_of_not_ge fun hθ => N7 (by have hh := up_minus1 (N := n + 8) (by omega) M8 hθ; rwa [show n + 8 - 1 = n + 7 by omega] at hh))
    (lt_of_not_ge fun hθ => N10 (by have hh := up_plus2 (N := n + 8) (by omega) M8 hθ; rwa [show n + 8 + 2 = n + 10 by omega] at hh))
    (lt_of_not_ge fun hθ => N11 (by have hh := up_minus1 (N := n + 12) (by omega) M12 hθ; rwa [show n + 12 - 1 = n + 11 by omega] at hh))
    (lt_of_not_ge fun hθ => N9 (by have hh := up_minus3 (N := n + 12) (by omega) M12 hθ; rwa [show n + 12 - 3 = n + 9 by omega] at hh))
    (lt_of_not_ge fun hθ => N4 (by have hh := up_minus8 (N := n + 12) (by omega) M12 hθ; rwa [show n + 12 - 8 = n + 4 by omega] at hh))

/-- Real-arithmetic core of the up window `5_4_3`. -/
theorem core_U_5_4_3 (x d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (e1 : d1 = x + (1 * φ - 1) ∨ d1 = x + (1 * φ - 1) - 1) (b1 : 0 ≤ d1 ∧ d1 < 1)
    (e2 : d2 = x + (2 * φ - 3) ∨ d2 = x + (2 * φ - 3) - 1) (b2 : 0 ≤ d2 ∧ d2 < 1)
    (e3 : d3 = x + (3 * φ - 4) ∨ d3 = x + (3 * φ - 4) - 1) (b3 : 0 ≤ d3 ∧ d3 < 1)
    (e4 : d4 = x + (4 * φ - 6) ∨ d4 = x + (4 * φ - 6) - 1) (b4 : 0 ≤ d4 ∧ d4 < 1)
    (e5 : d5 = x + (5 * φ - 8) ∨ d5 = x + (5 * φ - 8) - 1) (b5 : 0 ≤ d5 ∧ d5 < 1)
    (e6 : d6 = x + (6 * φ - 9) ∨ d6 = x + (6 * φ - 9) - 1) (b6 : 0 ≤ d6 ∧ d6 < 1)
    (e7 : d7 = x + (7 * φ - 11) ∨ d7 = x + (7 * φ - 11) - 1) (b7 : 0 ≤ d7 ∧ d7 < 1)
    (e8 : d8 = x + (8 * φ - 12) ∨ d8 = x + (8 * φ - 12) - 1) (b8 : 0 ≤ d8 ∧ d8 < 1)
    (e9 : d9 = x + (9 * φ - 14) ∨ d9 = x + (9 * φ - 14) - 1) (b9 : 0 ≤ d9 ∧ d9 < 1)
    (e10 : d10 = x + (10 * φ - 16) ∨ d10 = x + (10 * φ - 16) - 1) (b10 : 0 ≤ d10 ∧ d10 < 1)
    (e11 : d11 = x + (11 * φ - 17) ∨ d11 = x + (11 * φ - 17) - 1) (b11 : 0 ≤ d11 ∧ d11 < 1)
    (e12 : d12 = x + (12 * φ - 19) ∨ d12 = x + (12 * φ - 19) - 1) (b12 : 0 ≤ d12 ∧ d12 < 1)
    (t0 : η < x)
    (t1 : d1 < ρ)
    (t2 : d2 < ρ)
    (t3 : d3 < ρ)
    (t4 : d4 < ρ)
    (t5 : η < d5)
    (t6 : d6 < ρ)
    (t7 : d7 < ρ)
    (t8 : d8 < ρ)
    (t9 : η < d9)
    (t10 : d10 < ρ)
    (t11 : d11 < ρ)
    (t12 : η < d12)
    (s0_2 : 1 - θ₃ < x)
    (s5_4 : 1 - θ₂ < d5)
    (s5_7 : 1 - θ₃ < d5)
    (s5_2 : 1 - θ₄ < d5)
    (s5_10 : 1 - θ₅ < d5)
    (s9_8 : 1 - θ₂ < d9)
    (s9_11 : 1 - θ₃ < d9)
    (s9_6 : 1 - θ₄ < d9)
    (s9_1 : 1 - θ₆ < d9)
    (s12_11 : 1 - θ₂ < d12)
    (s12_4 : 1 - θ₆ < d12) : False := by
  have hp := phi_bounds
  simp only [ρ, η, θ₂, θ₃, θ₄, θ₅, θ₆] at *
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨b1l, b1r⟩ := b1
  obtain ⟨b2l, b2r⟩ := b2
  obtain ⟨b3l, b3r⟩ := b3
  obtain ⟨b4l, b4r⟩ := b4
  obtain ⟨b5l, b5r⟩ := b5
  obtain ⟨b6l, b6r⟩ := b6
  obtain ⟨b7l, b7r⟩ := b7
  obtain ⟨b8l, b8r⟩ := b8
  obtain ⟨b9l, b9r⟩ := b9
  obtain ⟨b10l, b10r⟩ := b10
  obtain ⟨b11l, b11r⟩ := b11
  obtain ⟨b12l, b12r⟩ := b12
  rcases e1 with e1 | e1 <;> subst e1 <;> (try linarith) <;>
    rcases e2 with e2 | e2 <;> subst e2 <;> (try linarith) <;>
    rcases e3 with e3 | e3 <;> subst e3 <;> (try linarith) <;>
    rcases e4 with e4 | e4 <;> subst e4 <;> (try linarith) <;>
    rcases e5 with e5 | e5 <;> subst e5 <;> (try linarith) <;>
    rcases e6 with e6 | e6 <;> subst e6 <;> (try linarith) <;>
    rcases e7 with e7 | e7 <;> subst e7 <;> (try linarith) <;>
    rcases e8 with e8 | e8 <;> subst e8 <;> (try linarith) <;>
    rcases e9 with e9 | e9 <;> subst e9 <;> (try linarith) <;>
    rcases e10 with e10 | e10 <;> subst e10 <;> (try linarith) <;>
    rcases e11 with e11 | e11 <;> subst e11 <;> (try linarith) <;>
    rcases e12 with e12 | e12 <;> subst e12 <;> (try linarith)

/-- No window `[n, n + 12]`, `n ≥ 105`, has `IsUp`-pattern `5_4_3` (members at offsets [0, 5, 9, 12]). -/
theorem pat_U_5_4_3 (n : ℕ) (hn : 105 ≤ n)
    (h : ∀ j ≤ 12, (IsUp (n + j) ↔ j = 0 ∨ j = 5 ∨ j = 9 ∨ j = 12)) : False := by
  have hp := phi_bounds
  have M0 : IsUp n := by simpa using (h 0 (by norm_num)).2 (by norm_num)
  have N1 : ¬ IsUp (n + 1) := fun hh => absurd ((h 1 (by norm_num)).1 hh) (by norm_num)
  have N2 : ¬ IsUp (n + 2) := fun hh => absurd ((h 2 (by norm_num)).1 hh) (by norm_num)
  have N3 : ¬ IsUp (n + 3) := fun hh => absurd ((h 3 (by norm_num)).1 hh) (by norm_num)
  have N4 : ¬ IsUp (n + 4) := fun hh => absurd ((h 4 (by norm_num)).1 hh) (by norm_num)
  have M5 : IsUp (n + 5) := (h 5 (by norm_num)).2 (by norm_num)
  have N6 : ¬ IsUp (n + 6) := fun hh => absurd ((h 6 (by norm_num)).1 hh) (by norm_num)
  have N7 : ¬ IsUp (n + 7) := fun hh => absurd ((h 7 (by norm_num)).1 hh) (by norm_num)
  have N8 : ¬ IsUp (n + 8) := fun hh => absurd ((h 8 (by norm_num)).1 hh) (by norm_num)
  have M9 : IsUp (n + 9) := (h 9 (by norm_num)).2 (by norm_num)
  have N10 : ¬ IsUp (n + 10) := fun hh => absurd ((h 10 (by norm_num)).1 hh) (by norm_num)
  have N11 : ¬ IsUp (n + 11) := fun hh => absurd ((h 11 (by norm_num)).1 hh) (by norm_num)
  have M12 : IsUp (n + 12) := (h 12 (by norm_num)).2 (by norm_num)
  exact core_U_5_4_3
    (δ n) (δ (n + 1)) (δ (n + 2)) (δ (n + 3)) (δ (n + 4)) (δ (n + 5)) (δ (n + 6)) (δ (n + 7)) (δ (n + 8)) (δ (n + 9)) (δ (n + 10)) (δ (n + 11)) (δ (n + 12))
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (by have := delta_add n 1 1 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 2 3 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 3 4 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 4 6 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 5 8 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 6 9 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 7 11 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 8 12 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 9 14 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 10 16 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 11 17 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 12 19 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    M0.lt_delta
    (isDown_of_not_isUp (by omega) N1).delta_lt
    (isDown_of_not_isUp (by omega) N2).delta_lt
    (isDown_of_not_isUp (by omega) N3).delta_lt
    (isDown_of_not_isUp (by omega) N4).delta_lt
    M5.lt_delta
    (isDown_of_not_isUp (by omega) N6).delta_lt
    (isDown_of_not_isUp (by omega) N7).delta_lt
    (isDown_of_not_isUp (by omega) N8).delta_lt
    M9.lt_delta
    (isDown_of_not_isUp (by omega) N10).delta_lt
    (isDown_of_not_isUp (by omega) N11).delta_lt
    M12.lt_delta
    (lt_of_not_ge fun hθ => N2 (by have hh := up_plus2 (N := n) (by omega) M0 hθ; rwa [show n + 2 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N4 (by have hh := up_minus1 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 1 = n + 4 by omega] at hh))
    (lt_of_not_ge fun hθ => N7 (by have hh := up_plus2 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 + 2 = n + 7 by omega] at hh))
    (lt_of_not_ge fun hθ => N2 (by have hh := up_minus3 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 3 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N10 (by have hh := up_plus5 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 + 5 = n + 10 by omega] at hh))
    (lt_of_not_ge fun hθ => N8 (by have hh := up_minus1 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 1 = n + 8 by omega] at hh))
    (lt_of_not_ge fun hθ => N11 (by have hh := up_plus2 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 + 2 = n + 11 by omega] at hh))
    (lt_of_not_ge fun hθ => N6 (by have hh := up_minus3 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 3 = n + 6 by omega] at hh))
    (lt_of_not_ge fun hθ => N1 (by have hh := up_minus8 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 8 = n + 1 by omega] at hh))
    (lt_of_not_ge fun hθ => N11 (by have hh := up_minus1 (N := n + 12) (by omega) M12 hθ; rwa [show n + 12 - 1 = n + 11 by omega] at hh))
    (lt_of_not_ge fun hθ => N4 (by have hh := up_minus8 (N := n + 12) (by omega) M12 hθ; rwa [show n + 12 - 8 = n + 4 by omega] at hh))

/-- Real-arithmetic core of the up window `5_4_5`. -/
theorem core_U_5_4_5 (x d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (e1 : d1 = x + (1 * φ - 1) ∨ d1 = x + (1 * φ - 1) - 1) (b1 : 0 ≤ d1 ∧ d1 < 1)
    (e2 : d2 = x + (2 * φ - 3) ∨ d2 = x + (2 * φ - 3) - 1) (b2 : 0 ≤ d2 ∧ d2 < 1)
    (e3 : d3 = x + (3 * φ - 4) ∨ d3 = x + (3 * φ - 4) - 1) (b3 : 0 ≤ d3 ∧ d3 < 1)
    (e4 : d4 = x + (4 * φ - 6) ∨ d4 = x + (4 * φ - 6) - 1) (b4 : 0 ≤ d4 ∧ d4 < 1)
    (e5 : d5 = x + (5 * φ - 8) ∨ d5 = x + (5 * φ - 8) - 1) (b5 : 0 ≤ d5 ∧ d5 < 1)
    (e6 : d6 = x + (6 * φ - 9) ∨ d6 = x + (6 * φ - 9) - 1) (b6 : 0 ≤ d6 ∧ d6 < 1)
    (e7 : d7 = x + (7 * φ - 11) ∨ d7 = x + (7 * φ - 11) - 1) (b7 : 0 ≤ d7 ∧ d7 < 1)
    (e8 : d8 = x + (8 * φ - 12) ∨ d8 = x + (8 * φ - 12) - 1) (b8 : 0 ≤ d8 ∧ d8 < 1)
    (e9 : d9 = x + (9 * φ - 14) ∨ d9 = x + (9 * φ - 14) - 1) (b9 : 0 ≤ d9 ∧ d9 < 1)
    (e10 : d10 = x + (10 * φ - 16) ∨ d10 = x + (10 * φ - 16) - 1) (b10 : 0 ≤ d10 ∧ d10 < 1)
    (e11 : d11 = x + (11 * φ - 17) ∨ d11 = x + (11 * φ - 17) - 1) (b11 : 0 ≤ d11 ∧ d11 < 1)
    (e12 : d12 = x + (12 * φ - 19) ∨ d12 = x + (12 * φ - 19) - 1) (b12 : 0 ≤ d12 ∧ d12 < 1)
    (e13 : d13 = x + (13 * φ - 21) ∨ d13 = x + (13 * φ - 21) - 1) (b13 : 0 ≤ d13 ∧ d13 < 1)
    (e14 : d14 = x + (14 * φ - 22) ∨ d14 = x + (14 * φ - 22) - 1) (b14 : 0 ≤ d14 ∧ d14 < 1)
    (t0 : η < x)
    (t1 : d1 < ρ)
    (t2 : d2 < ρ)
    (t3 : d3 < ρ)
    (t4 : d4 < ρ)
    (t5 : η < d5)
    (t6 : d6 < ρ)
    (t7 : d7 < ρ)
    (t8 : d8 < ρ)
    (t9 : η < d9)
    (t10 : d10 < ρ)
    (t11 : d11 < ρ)
    (t12 : d12 < ρ)
    (t13 : d13 < ρ)
    (t14 : η < d14)
    (s0_2 : 1 - θ₃ < x)
    (s5_4 : 1 - θ₂ < d5)
    (s5_7 : 1 - θ₃ < d5)
    (s5_2 : 1 - θ₄ < d5)
    (s5_10 : 1 - θ₅ < d5)
    (s9_8 : 1 - θ₂ < d9)
    (s9_11 : 1 - θ₃ < d9)
    (s9_6 : 1 - θ₄ < d9)
    (s9_1 : 1 - θ₆ < d9)
    (s14_13 : 1 - θ₂ < d14)
    (s14_11 : 1 - θ₄ < d14)
    (s14_6 : 1 - θ₆ < d14) : False := by
  have hp := phi_bounds
  simp only [ρ, η, θ₂, θ₃, θ₄, θ₅, θ₆] at *
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨b1l, b1r⟩ := b1
  obtain ⟨b2l, b2r⟩ := b2
  obtain ⟨b3l, b3r⟩ := b3
  obtain ⟨b4l, b4r⟩ := b4
  obtain ⟨b5l, b5r⟩ := b5
  obtain ⟨b6l, b6r⟩ := b6
  obtain ⟨b7l, b7r⟩ := b7
  obtain ⟨b8l, b8r⟩ := b8
  obtain ⟨b9l, b9r⟩ := b9
  obtain ⟨b10l, b10r⟩ := b10
  obtain ⟨b11l, b11r⟩ := b11
  obtain ⟨b12l, b12r⟩ := b12
  obtain ⟨b13l, b13r⟩ := b13
  obtain ⟨b14l, b14r⟩ := b14
  rcases e1 with e1 | e1 <;> subst e1 <;> (try linarith) <;>
    rcases e2 with e2 | e2 <;> subst e2 <;> (try linarith) <;>
    rcases e3 with e3 | e3 <;> subst e3 <;> (try linarith) <;>
    rcases e4 with e4 | e4 <;> subst e4 <;> (try linarith) <;>
    rcases e5 with e5 | e5 <;> subst e5 <;> (try linarith) <;>
    rcases e6 with e6 | e6 <;> subst e6 <;> (try linarith) <;>
    rcases e7 with e7 | e7 <;> subst e7 <;> (try linarith) <;>
    rcases e8 with e8 | e8 <;> subst e8 <;> (try linarith) <;>
    rcases e9 with e9 | e9 <;> subst e9 <;> (try linarith) <;>
    rcases e10 with e10 | e10 <;> subst e10 <;> (try linarith) <;>
    rcases e11 with e11 | e11 <;> subst e11 <;> (try linarith) <;>
    rcases e12 with e12 | e12 <;> subst e12 <;> (try linarith) <;>
    rcases e13 with e13 | e13 <;> subst e13 <;> (try linarith) <;>
    rcases e14 with e14 | e14 <;> subst e14 <;> (try linarith)

/-- No window `[n, n + 14]`, `n ≥ 105`, has `IsUp`-pattern `5_4_5` (members at offsets [0, 5, 9, 14]). -/
theorem pat_U_5_4_5 (n : ℕ) (hn : 105 ≤ n)
    (h : ∀ j ≤ 14, (IsUp (n + j) ↔ j = 0 ∨ j = 5 ∨ j = 9 ∨ j = 14)) : False := by
  have hp := phi_bounds
  have M0 : IsUp n := by simpa using (h 0 (by norm_num)).2 (by norm_num)
  have N1 : ¬ IsUp (n + 1) := fun hh => absurd ((h 1 (by norm_num)).1 hh) (by norm_num)
  have N2 : ¬ IsUp (n + 2) := fun hh => absurd ((h 2 (by norm_num)).1 hh) (by norm_num)
  have N3 : ¬ IsUp (n + 3) := fun hh => absurd ((h 3 (by norm_num)).1 hh) (by norm_num)
  have N4 : ¬ IsUp (n + 4) := fun hh => absurd ((h 4 (by norm_num)).1 hh) (by norm_num)
  have M5 : IsUp (n + 5) := (h 5 (by norm_num)).2 (by norm_num)
  have N6 : ¬ IsUp (n + 6) := fun hh => absurd ((h 6 (by norm_num)).1 hh) (by norm_num)
  have N7 : ¬ IsUp (n + 7) := fun hh => absurd ((h 7 (by norm_num)).1 hh) (by norm_num)
  have N8 : ¬ IsUp (n + 8) := fun hh => absurd ((h 8 (by norm_num)).1 hh) (by norm_num)
  have M9 : IsUp (n + 9) := (h 9 (by norm_num)).2 (by norm_num)
  have N10 : ¬ IsUp (n + 10) := fun hh => absurd ((h 10 (by norm_num)).1 hh) (by norm_num)
  have N11 : ¬ IsUp (n + 11) := fun hh => absurd ((h 11 (by norm_num)).1 hh) (by norm_num)
  have N12 : ¬ IsUp (n + 12) := fun hh => absurd ((h 12 (by norm_num)).1 hh) (by norm_num)
  have N13 : ¬ IsUp (n + 13) := fun hh => absurd ((h 13 (by norm_num)).1 hh) (by norm_num)
  have M14 : IsUp (n + 14) := (h 14 (by norm_num)).2 (by norm_num)
  exact core_U_5_4_5
    (δ n) (δ (n + 1)) (δ (n + 2)) (δ (n + 3)) (δ (n + 4)) (δ (n + 5)) (δ (n + 6)) (δ (n + 7)) (δ (n + 8)) (δ (n + 9)) (δ (n + 10)) (δ (n + 11)) (δ (n + 12)) (δ (n + 13)) (δ (n + 14))
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (by have := delta_add n 1 1 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 2 3 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 3 4 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 4 6 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 5 8 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 6 9 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 7 11 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 8 12 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 9 14 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 10 16 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 11 17 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 12 19 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 13 21 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 14 22 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    M0.lt_delta
    (isDown_of_not_isUp (by omega) N1).delta_lt
    (isDown_of_not_isUp (by omega) N2).delta_lt
    (isDown_of_not_isUp (by omega) N3).delta_lt
    (isDown_of_not_isUp (by omega) N4).delta_lt
    M5.lt_delta
    (isDown_of_not_isUp (by omega) N6).delta_lt
    (isDown_of_not_isUp (by omega) N7).delta_lt
    (isDown_of_not_isUp (by omega) N8).delta_lt
    M9.lt_delta
    (isDown_of_not_isUp (by omega) N10).delta_lt
    (isDown_of_not_isUp (by omega) N11).delta_lt
    (isDown_of_not_isUp (by omega) N12).delta_lt
    (isDown_of_not_isUp (by omega) N13).delta_lt
    M14.lt_delta
    (lt_of_not_ge fun hθ => N2 (by have hh := up_plus2 (N := n) (by omega) M0 hθ; rwa [show n + 2 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N4 (by have hh := up_minus1 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 1 = n + 4 by omega] at hh))
    (lt_of_not_ge fun hθ => N7 (by have hh := up_plus2 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 + 2 = n + 7 by omega] at hh))
    (lt_of_not_ge fun hθ => N2 (by have hh := up_minus3 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 3 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N10 (by have hh := up_plus5 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 + 5 = n + 10 by omega] at hh))
    (lt_of_not_ge fun hθ => N8 (by have hh := up_minus1 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 1 = n + 8 by omega] at hh))
    (lt_of_not_ge fun hθ => N11 (by have hh := up_plus2 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 + 2 = n + 11 by omega] at hh))
    (lt_of_not_ge fun hθ => N6 (by have hh := up_minus3 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 3 = n + 6 by omega] at hh))
    (lt_of_not_ge fun hθ => N1 (by have hh := up_minus8 (N := n + 9) (by omega) M9 hθ; rwa [show n + 9 - 8 = n + 1 by omega] at hh))
    (lt_of_not_ge fun hθ => N13 (by have hh := up_minus1 (N := n + 14) (by omega) M14 hθ; rwa [show n + 14 - 1 = n + 13 by omega] at hh))
    (lt_of_not_ge fun hθ => N11 (by have hh := up_minus3 (N := n + 14) (by omega) M14 hθ; rwa [show n + 14 - 3 = n + 11 by omega] at hh))
    (lt_of_not_ge fun hθ => N6 (by have hh := up_minus8 (N := n + 14) (by omega) M14 hθ; rwa [show n + 14 - 8 = n + 6 by omega] at hh))

/-- Real-arithmetic core of the up window `5_5_2`. -/
theorem core_U_5_5_2 (x d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (e1 : d1 = x + (1 * φ - 1) ∨ d1 = x + (1 * φ - 1) - 1) (b1 : 0 ≤ d1 ∧ d1 < 1)
    (e2 : d2 = x + (2 * φ - 3) ∨ d2 = x + (2 * φ - 3) - 1) (b2 : 0 ≤ d2 ∧ d2 < 1)
    (e3 : d3 = x + (3 * φ - 4) ∨ d3 = x + (3 * φ - 4) - 1) (b3 : 0 ≤ d3 ∧ d3 < 1)
    (e4 : d4 = x + (4 * φ - 6) ∨ d4 = x + (4 * φ - 6) - 1) (b4 : 0 ≤ d4 ∧ d4 < 1)
    (e5 : d5 = x + (5 * φ - 8) ∨ d5 = x + (5 * φ - 8) - 1) (b5 : 0 ≤ d5 ∧ d5 < 1)
    (e6 : d6 = x + (6 * φ - 9) ∨ d6 = x + (6 * φ - 9) - 1) (b6 : 0 ≤ d6 ∧ d6 < 1)
    (e7 : d7 = x + (7 * φ - 11) ∨ d7 = x + (7 * φ - 11) - 1) (b7 : 0 ≤ d7 ∧ d7 < 1)
    (e8 : d8 = x + (8 * φ - 12) ∨ d8 = x + (8 * φ - 12) - 1) (b8 : 0 ≤ d8 ∧ d8 < 1)
    (e9 : d9 = x + (9 * φ - 14) ∨ d9 = x + (9 * φ - 14) - 1) (b9 : 0 ≤ d9 ∧ d9 < 1)
    (e10 : d10 = x + (10 * φ - 16) ∨ d10 = x + (10 * φ - 16) - 1) (b10 : 0 ≤ d10 ∧ d10 < 1)
    (e11 : d11 = x + (11 * φ - 17) ∨ d11 = x + (11 * φ - 17) - 1) (b11 : 0 ≤ d11 ∧ d11 < 1)
    (e12 : d12 = x + (12 * φ - 19) ∨ d12 = x + (12 * φ - 19) - 1) (b12 : 0 ≤ d12 ∧ d12 < 1)
    (t0 : η < x)
    (t1 : d1 < ρ)
    (t2 : d2 < ρ)
    (t3 : d3 < ρ)
    (t4 : d4 < ρ)
    (t5 : η < d5)
    (t6 : d6 < ρ)
    (t7 : d7 < ρ)
    (t8 : d8 < ρ)
    (t9 : d9 < ρ)
    (t10 : η < d10)
    (t11 : d11 < ρ)
    (t12 : η < d12)
    (s0_2 : 1 - θ₃ < x)
    (s5_4 : 1 - θ₂ < d5)
    (s5_7 : 1 - θ₃ < d5)
    (s5_2 : 1 - θ₄ < d5)
    (s10_9 : 1 - θ₂ < d10)
    (s10_7 : 1 - θ₄ < d10)
    (s10_2 : 1 - θ₆ < d10)
    (s12_11 : 1 - θ₂ < d12)
    (s12_9 : 1 - θ₄ < d12)
    (s12_4 : 1 - θ₆ < d12) : False := by
  have hp := phi_bounds
  simp only [ρ, η, θ₂, θ₃, θ₄, θ₅, θ₆] at *
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨b1l, b1r⟩ := b1
  obtain ⟨b2l, b2r⟩ := b2
  obtain ⟨b3l, b3r⟩ := b3
  obtain ⟨b4l, b4r⟩ := b4
  obtain ⟨b5l, b5r⟩ := b5
  obtain ⟨b6l, b6r⟩ := b6
  obtain ⟨b7l, b7r⟩ := b7
  obtain ⟨b8l, b8r⟩ := b8
  obtain ⟨b9l, b9r⟩ := b9
  obtain ⟨b10l, b10r⟩ := b10
  obtain ⟨b11l, b11r⟩ := b11
  obtain ⟨b12l, b12r⟩ := b12
  rcases e1 with e1 | e1 <;> subst e1 <;> (try linarith) <;>
    rcases e2 with e2 | e2 <;> subst e2 <;> (try linarith) <;>
    rcases e3 with e3 | e3 <;> subst e3 <;> (try linarith) <;>
    rcases e4 with e4 | e4 <;> subst e4 <;> (try linarith) <;>
    rcases e5 with e5 | e5 <;> subst e5 <;> (try linarith) <;>
    rcases e6 with e6 | e6 <;> subst e6 <;> (try linarith) <;>
    rcases e7 with e7 | e7 <;> subst e7 <;> (try linarith) <;>
    rcases e8 with e8 | e8 <;> subst e8 <;> (try linarith) <;>
    rcases e9 with e9 | e9 <;> subst e9 <;> (try linarith) <;>
    rcases e10 with e10 | e10 <;> subst e10 <;> (try linarith) <;>
    rcases e11 with e11 | e11 <;> subst e11 <;> (try linarith) <;>
    rcases e12 with e12 | e12 <;> subst e12 <;> (try linarith)

/-- No window `[n, n + 12]`, `n ≥ 105`, has `IsUp`-pattern `5_5_2` (members at offsets [0, 5, 10, 12]). -/
theorem pat_U_5_5_2 (n : ℕ) (hn : 105 ≤ n)
    (h : ∀ j ≤ 12, (IsUp (n + j) ↔ j = 0 ∨ j = 5 ∨ j = 10 ∨ j = 12)) : False := by
  have hp := phi_bounds
  have M0 : IsUp n := by simpa using (h 0 (by norm_num)).2 (by norm_num)
  have N1 : ¬ IsUp (n + 1) := fun hh => absurd ((h 1 (by norm_num)).1 hh) (by norm_num)
  have N2 : ¬ IsUp (n + 2) := fun hh => absurd ((h 2 (by norm_num)).1 hh) (by norm_num)
  have N3 : ¬ IsUp (n + 3) := fun hh => absurd ((h 3 (by norm_num)).1 hh) (by norm_num)
  have N4 : ¬ IsUp (n + 4) := fun hh => absurd ((h 4 (by norm_num)).1 hh) (by norm_num)
  have M5 : IsUp (n + 5) := (h 5 (by norm_num)).2 (by norm_num)
  have N6 : ¬ IsUp (n + 6) := fun hh => absurd ((h 6 (by norm_num)).1 hh) (by norm_num)
  have N7 : ¬ IsUp (n + 7) := fun hh => absurd ((h 7 (by norm_num)).1 hh) (by norm_num)
  have N8 : ¬ IsUp (n + 8) := fun hh => absurd ((h 8 (by norm_num)).1 hh) (by norm_num)
  have N9 : ¬ IsUp (n + 9) := fun hh => absurd ((h 9 (by norm_num)).1 hh) (by norm_num)
  have M10 : IsUp (n + 10) := (h 10 (by norm_num)).2 (by norm_num)
  have N11 : ¬ IsUp (n + 11) := fun hh => absurd ((h 11 (by norm_num)).1 hh) (by norm_num)
  have M12 : IsUp (n + 12) := (h 12 (by norm_num)).2 (by norm_num)
  exact core_U_5_5_2
    (δ n) (δ (n + 1)) (δ (n + 2)) (δ (n + 3)) (δ (n + 4)) (δ (n + 5)) (δ (n + 6)) (δ (n + 7)) (δ (n + 8)) (δ (n + 9)) (δ (n + 10)) (δ (n + 11)) (δ (n + 12))
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (by have := delta_add n 1 1 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 2 3 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 3 4 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 4 6 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 5 8 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 6 9 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 7 11 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 8 12 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 9 14 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 10 16 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 11 17 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 12 19 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    M0.lt_delta
    (isDown_of_not_isUp (by omega) N1).delta_lt
    (isDown_of_not_isUp (by omega) N2).delta_lt
    (isDown_of_not_isUp (by omega) N3).delta_lt
    (isDown_of_not_isUp (by omega) N4).delta_lt
    M5.lt_delta
    (isDown_of_not_isUp (by omega) N6).delta_lt
    (isDown_of_not_isUp (by omega) N7).delta_lt
    (isDown_of_not_isUp (by omega) N8).delta_lt
    (isDown_of_not_isUp (by omega) N9).delta_lt
    M10.lt_delta
    (isDown_of_not_isUp (by omega) N11).delta_lt
    M12.lt_delta
    (lt_of_not_ge fun hθ => N2 (by have hh := up_plus2 (N := n) (by omega) M0 hθ; rwa [show n + 2 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N4 (by have hh := up_minus1 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 1 = n + 4 by omega] at hh))
    (lt_of_not_ge fun hθ => N7 (by have hh := up_plus2 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 + 2 = n + 7 by omega] at hh))
    (lt_of_not_ge fun hθ => N2 (by have hh := up_minus3 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 3 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N9 (by have hh := up_minus1 (N := n + 10) (by omega) M10 hθ; rwa [show n + 10 - 1 = n + 9 by omega] at hh))
    (lt_of_not_ge fun hθ => N7 (by have hh := up_minus3 (N := n + 10) (by omega) M10 hθ; rwa [show n + 10 - 3 = n + 7 by omega] at hh))
    (lt_of_not_ge fun hθ => N2 (by have hh := up_minus8 (N := n + 10) (by omega) M10 hθ; rwa [show n + 10 - 8 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N11 (by have hh := up_minus1 (N := n + 12) (by omega) M12 hθ; rwa [show n + 12 - 1 = n + 11 by omega] at hh))
    (lt_of_not_ge fun hθ => N9 (by have hh := up_minus3 (N := n + 12) (by omega) M12 hθ; rwa [show n + 12 - 3 = n + 9 by omega] at hh))
    (lt_of_not_ge fun hθ => N4 (by have hh := up_minus8 (N := n + 12) (by omega) M12 hθ; rwa [show n + 12 - 8 = n + 4 by omega] at hh))

/-- Real-arithmetic core of the up window `5_5_4`. -/
theorem core_U_5_5_4 (x d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (e1 : d1 = x + (1 * φ - 1) ∨ d1 = x + (1 * φ - 1) - 1) (b1 : 0 ≤ d1 ∧ d1 < 1)
    (e2 : d2 = x + (2 * φ - 3) ∨ d2 = x + (2 * φ - 3) - 1) (b2 : 0 ≤ d2 ∧ d2 < 1)
    (e3 : d3 = x + (3 * φ - 4) ∨ d3 = x + (3 * φ - 4) - 1) (b3 : 0 ≤ d3 ∧ d3 < 1)
    (e4 : d4 = x + (4 * φ - 6) ∨ d4 = x + (4 * φ - 6) - 1) (b4 : 0 ≤ d4 ∧ d4 < 1)
    (e5 : d5 = x + (5 * φ - 8) ∨ d5 = x + (5 * φ - 8) - 1) (b5 : 0 ≤ d5 ∧ d5 < 1)
    (e6 : d6 = x + (6 * φ - 9) ∨ d6 = x + (6 * φ - 9) - 1) (b6 : 0 ≤ d6 ∧ d6 < 1)
    (e7 : d7 = x + (7 * φ - 11) ∨ d7 = x + (7 * φ - 11) - 1) (b7 : 0 ≤ d7 ∧ d7 < 1)
    (e8 : d8 = x + (8 * φ - 12) ∨ d8 = x + (8 * φ - 12) - 1) (b8 : 0 ≤ d8 ∧ d8 < 1)
    (e9 : d9 = x + (9 * φ - 14) ∨ d9 = x + (9 * φ - 14) - 1) (b9 : 0 ≤ d9 ∧ d9 < 1)
    (e10 : d10 = x + (10 * φ - 16) ∨ d10 = x + (10 * φ - 16) - 1) (b10 : 0 ≤ d10 ∧ d10 < 1)
    (e11 : d11 = x + (11 * φ - 17) ∨ d11 = x + (11 * φ - 17) - 1) (b11 : 0 ≤ d11 ∧ d11 < 1)
    (e12 : d12 = x + (12 * φ - 19) ∨ d12 = x + (12 * φ - 19) - 1) (b12 : 0 ≤ d12 ∧ d12 < 1)
    (e13 : d13 = x + (13 * φ - 21) ∨ d13 = x + (13 * φ - 21) - 1) (b13 : 0 ≤ d13 ∧ d13 < 1)
    (e14 : d14 = x + (14 * φ - 22) ∨ d14 = x + (14 * φ - 22) - 1) (b14 : 0 ≤ d14 ∧ d14 < 1)
    (t0 : η < x)
    (t1 : d1 < ρ)
    (t2 : d2 < ρ)
    (t3 : d3 < ρ)
    (t4 : d4 < ρ)
    (t5 : η < d5)
    (t6 : d6 < ρ)
    (t7 : d7 < ρ)
    (t8 : d8 < ρ)
    (t9 : d9 < ρ)
    (t10 : η < d10)
    (t11 : d11 < ρ)
    (t12 : d12 < ρ)
    (t13 : d13 < ρ)
    (t14 : η < d14)
    (s0_2 : 1 - θ₃ < x)
    (s5_4 : 1 - θ₂ < d5)
    (s5_7 : 1 - θ₃ < d5)
    (s5_2 : 1 - θ₄ < d5)
    (s10_9 : 1 - θ₂ < d10)
    (s10_12 : 1 - θ₃ < d10)
    (s10_7 : 1 - θ₄ < d10)
    (s10_2 : 1 - θ₆ < d10)
    (s14_13 : 1 - θ₂ < d14)
    (s14_11 : 1 - θ₄ < d14)
    (s14_6 : 1 - θ₆ < d14) : False := by
  have hp := phi_bounds
  simp only [ρ, η, θ₂, θ₃, θ₄, θ₅, θ₆] at *
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨b1l, b1r⟩ := b1
  obtain ⟨b2l, b2r⟩ := b2
  obtain ⟨b3l, b3r⟩ := b3
  obtain ⟨b4l, b4r⟩ := b4
  obtain ⟨b5l, b5r⟩ := b5
  obtain ⟨b6l, b6r⟩ := b6
  obtain ⟨b7l, b7r⟩ := b7
  obtain ⟨b8l, b8r⟩ := b8
  obtain ⟨b9l, b9r⟩ := b9
  obtain ⟨b10l, b10r⟩ := b10
  obtain ⟨b11l, b11r⟩ := b11
  obtain ⟨b12l, b12r⟩ := b12
  obtain ⟨b13l, b13r⟩ := b13
  obtain ⟨b14l, b14r⟩ := b14
  rcases e1 with e1 | e1 <;> subst e1 <;> (try linarith) <;>
    rcases e2 with e2 | e2 <;> subst e2 <;> (try linarith) <;>
    rcases e3 with e3 | e3 <;> subst e3 <;> (try linarith) <;>
    rcases e4 with e4 | e4 <;> subst e4 <;> (try linarith) <;>
    rcases e5 with e5 | e5 <;> subst e5 <;> (try linarith) <;>
    rcases e6 with e6 | e6 <;> subst e6 <;> (try linarith) <;>
    rcases e7 with e7 | e7 <;> subst e7 <;> (try linarith) <;>
    rcases e8 with e8 | e8 <;> subst e8 <;> (try linarith) <;>
    rcases e9 with e9 | e9 <;> subst e9 <;> (try linarith) <;>
    rcases e10 with e10 | e10 <;> subst e10 <;> (try linarith) <;>
    rcases e11 with e11 | e11 <;> subst e11 <;> (try linarith) <;>
    rcases e12 with e12 | e12 <;> subst e12 <;> (try linarith) <;>
    rcases e13 with e13 | e13 <;> subst e13 <;> (try linarith) <;>
    rcases e14 with e14 | e14 <;> subst e14 <;> (try linarith)

/-- No window `[n, n + 14]`, `n ≥ 105`, has `IsUp`-pattern `5_5_4` (members at offsets [0, 5, 10, 14]). -/
theorem pat_U_5_5_4 (n : ℕ) (hn : 105 ≤ n)
    (h : ∀ j ≤ 14, (IsUp (n + j) ↔ j = 0 ∨ j = 5 ∨ j = 10 ∨ j = 14)) : False := by
  have hp := phi_bounds
  have M0 : IsUp n := by simpa using (h 0 (by norm_num)).2 (by norm_num)
  have N1 : ¬ IsUp (n + 1) := fun hh => absurd ((h 1 (by norm_num)).1 hh) (by norm_num)
  have N2 : ¬ IsUp (n + 2) := fun hh => absurd ((h 2 (by norm_num)).1 hh) (by norm_num)
  have N3 : ¬ IsUp (n + 3) := fun hh => absurd ((h 3 (by norm_num)).1 hh) (by norm_num)
  have N4 : ¬ IsUp (n + 4) := fun hh => absurd ((h 4 (by norm_num)).1 hh) (by norm_num)
  have M5 : IsUp (n + 5) := (h 5 (by norm_num)).2 (by norm_num)
  have N6 : ¬ IsUp (n + 6) := fun hh => absurd ((h 6 (by norm_num)).1 hh) (by norm_num)
  have N7 : ¬ IsUp (n + 7) := fun hh => absurd ((h 7 (by norm_num)).1 hh) (by norm_num)
  have N8 : ¬ IsUp (n + 8) := fun hh => absurd ((h 8 (by norm_num)).1 hh) (by norm_num)
  have N9 : ¬ IsUp (n + 9) := fun hh => absurd ((h 9 (by norm_num)).1 hh) (by norm_num)
  have M10 : IsUp (n + 10) := (h 10 (by norm_num)).2 (by norm_num)
  have N11 : ¬ IsUp (n + 11) := fun hh => absurd ((h 11 (by norm_num)).1 hh) (by norm_num)
  have N12 : ¬ IsUp (n + 12) := fun hh => absurd ((h 12 (by norm_num)).1 hh) (by norm_num)
  have N13 : ¬ IsUp (n + 13) := fun hh => absurd ((h 13 (by norm_num)).1 hh) (by norm_num)
  have M14 : IsUp (n + 14) := (h 14 (by norm_num)).2 (by norm_num)
  exact core_U_5_5_4
    (δ n) (δ (n + 1)) (δ (n + 2)) (δ (n + 3)) (δ (n + 4)) (δ (n + 5)) (δ (n + 6)) (δ (n + 7)) (δ (n + 8)) (δ (n + 9)) (δ (n + 10)) (δ (n + 11)) (δ (n + 12)) (δ (n + 13)) (δ (n + 14))
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (by have := delta_add n 1 1 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 2 3 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 3 4 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 4 6 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 5 8 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 6 9 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 7 11 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 8 12 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 9 14 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 10 16 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 11 17 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 12 19 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 13 21 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 14 22 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    M0.lt_delta
    (isDown_of_not_isUp (by omega) N1).delta_lt
    (isDown_of_not_isUp (by omega) N2).delta_lt
    (isDown_of_not_isUp (by omega) N3).delta_lt
    (isDown_of_not_isUp (by omega) N4).delta_lt
    M5.lt_delta
    (isDown_of_not_isUp (by omega) N6).delta_lt
    (isDown_of_not_isUp (by omega) N7).delta_lt
    (isDown_of_not_isUp (by omega) N8).delta_lt
    (isDown_of_not_isUp (by omega) N9).delta_lt
    M10.lt_delta
    (isDown_of_not_isUp (by omega) N11).delta_lt
    (isDown_of_not_isUp (by omega) N12).delta_lt
    (isDown_of_not_isUp (by omega) N13).delta_lt
    M14.lt_delta
    (lt_of_not_ge fun hθ => N2 (by have hh := up_plus2 (N := n) (by omega) M0 hθ; rwa [show n + 2 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N4 (by have hh := up_minus1 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 1 = n + 4 by omega] at hh))
    (lt_of_not_ge fun hθ => N7 (by have hh := up_plus2 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 + 2 = n + 7 by omega] at hh))
    (lt_of_not_ge fun hθ => N2 (by have hh := up_minus3 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 3 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N9 (by have hh := up_minus1 (N := n + 10) (by omega) M10 hθ; rwa [show n + 10 - 1 = n + 9 by omega] at hh))
    (lt_of_not_ge fun hθ => N12 (by have hh := up_plus2 (N := n + 10) (by omega) M10 hθ; rwa [show n + 10 + 2 = n + 12 by omega] at hh))
    (lt_of_not_ge fun hθ => N7 (by have hh := up_minus3 (N := n + 10) (by omega) M10 hθ; rwa [show n + 10 - 3 = n + 7 by omega] at hh))
    (lt_of_not_ge fun hθ => N2 (by have hh := up_minus8 (N := n + 10) (by omega) M10 hθ; rwa [show n + 10 - 8 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N13 (by have hh := up_minus1 (N := n + 14) (by omega) M14 hθ; rwa [show n + 14 - 1 = n + 13 by omega] at hh))
    (lt_of_not_ge fun hθ => N11 (by have hh := up_minus3 (N := n + 14) (by omega) M14 hθ; rwa [show n + 14 - 3 = n + 11 by omega] at hh))
    (lt_of_not_ge fun hθ => N6 (by have hh := up_minus8 (N := n + 14) (by omega) M14 hθ; rwa [show n + 14 - 8 = n + 6 by omega] at hh))

/-- Real-arithmetic core of the up window `5_5_5`. -/
theorem core_U_5_5_5 (x d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (e1 : d1 = x + (1 * φ - 1) ∨ d1 = x + (1 * φ - 1) - 1) (b1 : 0 ≤ d1 ∧ d1 < 1)
    (e2 : d2 = x + (2 * φ - 3) ∨ d2 = x + (2 * φ - 3) - 1) (b2 : 0 ≤ d2 ∧ d2 < 1)
    (e3 : d3 = x + (3 * φ - 4) ∨ d3 = x + (3 * φ - 4) - 1) (b3 : 0 ≤ d3 ∧ d3 < 1)
    (e4 : d4 = x + (4 * φ - 6) ∨ d4 = x + (4 * φ - 6) - 1) (b4 : 0 ≤ d4 ∧ d4 < 1)
    (e5 : d5 = x + (5 * φ - 8) ∨ d5 = x + (5 * φ - 8) - 1) (b5 : 0 ≤ d5 ∧ d5 < 1)
    (e6 : d6 = x + (6 * φ - 9) ∨ d6 = x + (6 * φ - 9) - 1) (b6 : 0 ≤ d6 ∧ d6 < 1)
    (e7 : d7 = x + (7 * φ - 11) ∨ d7 = x + (7 * φ - 11) - 1) (b7 : 0 ≤ d7 ∧ d7 < 1)
    (e8 : d8 = x + (8 * φ - 12) ∨ d8 = x + (8 * φ - 12) - 1) (b8 : 0 ≤ d8 ∧ d8 < 1)
    (e9 : d9 = x + (9 * φ - 14) ∨ d9 = x + (9 * φ - 14) - 1) (b9 : 0 ≤ d9 ∧ d9 < 1)
    (e10 : d10 = x + (10 * φ - 16) ∨ d10 = x + (10 * φ - 16) - 1) (b10 : 0 ≤ d10 ∧ d10 < 1)
    (e11 : d11 = x + (11 * φ - 17) ∨ d11 = x + (11 * φ - 17) - 1) (b11 : 0 ≤ d11 ∧ d11 < 1)
    (e12 : d12 = x + (12 * φ - 19) ∨ d12 = x + (12 * φ - 19) - 1) (b12 : 0 ≤ d12 ∧ d12 < 1)
    (e13 : d13 = x + (13 * φ - 21) ∨ d13 = x + (13 * φ - 21) - 1) (b13 : 0 ≤ d13 ∧ d13 < 1)
    (e14 : d14 = x + (14 * φ - 22) ∨ d14 = x + (14 * φ - 22) - 1) (b14 : 0 ≤ d14 ∧ d14 < 1)
    (e15 : d15 = x + (15 * φ - 24) ∨ d15 = x + (15 * φ - 24) - 1) (b15 : 0 ≤ d15 ∧ d15 < 1)
    (t0 : η < x)
    (t1 : d1 < ρ)
    (t2 : d2 < ρ)
    (t3 : d3 < ρ)
    (t4 : d4 < ρ)
    (t5 : η < d5)
    (t6 : d6 < ρ)
    (t7 : d7 < ρ)
    (t8 : d8 < ρ)
    (t9 : d9 < ρ)
    (t10 : η < d10)
    (t11 : d11 < ρ)
    (t12 : d12 < ρ)
    (t13 : d13 < ρ)
    (t14 : d14 < ρ)
    (t15 : η < d15)
    (s0_2 : 1 - θ₃ < x)
    (s5_4 : 1 - θ₂ < d5)
    (s5_7 : 1 - θ₃ < d5)
    (s5_2 : 1 - θ₄ < d5)
    (s10_9 : 1 - θ₂ < d10)
    (s10_12 : 1 - θ₃ < d10)
    (s10_7 : 1 - θ₄ < d10)
    (s10_2 : 1 - θ₆ < d10)
    (s15_14 : 1 - θ₂ < d15)
    (s15_12 : 1 - θ₄ < d15)
    (s15_7 : 1 - θ₆ < d15) : False := by
  have hp := phi_bounds
  simp only [ρ, η, θ₂, θ₃, θ₄, θ₅, θ₆] at *
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨b1l, b1r⟩ := b1
  obtain ⟨b2l, b2r⟩ := b2
  obtain ⟨b3l, b3r⟩ := b3
  obtain ⟨b4l, b4r⟩ := b4
  obtain ⟨b5l, b5r⟩ := b5
  obtain ⟨b6l, b6r⟩ := b6
  obtain ⟨b7l, b7r⟩ := b7
  obtain ⟨b8l, b8r⟩ := b8
  obtain ⟨b9l, b9r⟩ := b9
  obtain ⟨b10l, b10r⟩ := b10
  obtain ⟨b11l, b11r⟩ := b11
  obtain ⟨b12l, b12r⟩ := b12
  obtain ⟨b13l, b13r⟩ := b13
  obtain ⟨b14l, b14r⟩ := b14
  obtain ⟨b15l, b15r⟩ := b15
  rcases e1 with e1 | e1 <;> subst e1 <;> (try linarith) <;>
    rcases e2 with e2 | e2 <;> subst e2 <;> (try linarith) <;>
    rcases e3 with e3 | e3 <;> subst e3 <;> (try linarith) <;>
    rcases e4 with e4 | e4 <;> subst e4 <;> (try linarith) <;>
    rcases e5 with e5 | e5 <;> subst e5 <;> (try linarith) <;>
    rcases e6 with e6 | e6 <;> subst e6 <;> (try linarith) <;>
    rcases e7 with e7 | e7 <;> subst e7 <;> (try linarith) <;>
    rcases e8 with e8 | e8 <;> subst e8 <;> (try linarith) <;>
    rcases e9 with e9 | e9 <;> subst e9 <;> (try linarith) <;>
    rcases e10 with e10 | e10 <;> subst e10 <;> (try linarith) <;>
    rcases e11 with e11 | e11 <;> subst e11 <;> (try linarith) <;>
    rcases e12 with e12 | e12 <;> subst e12 <;> (try linarith) <;>
    rcases e13 with e13 | e13 <;> subst e13 <;> (try linarith) <;>
    rcases e14 with e14 | e14 <;> subst e14 <;> (try linarith) <;>
    rcases e15 with e15 | e15 <;> subst e15 <;> (try linarith)

/-- No window `[n, n + 15]`, `n ≥ 105`, has `IsUp`-pattern `5_5_5` (members at offsets [0, 5, 10, 15]). -/
theorem pat_U_5_5_5 (n : ℕ) (hn : 105 ≤ n)
    (h : ∀ j ≤ 15, (IsUp (n + j) ↔ j = 0 ∨ j = 5 ∨ j = 10 ∨ j = 15)) : False := by
  have hp := phi_bounds
  have M0 : IsUp n := by simpa using (h 0 (by norm_num)).2 (by norm_num)
  have N1 : ¬ IsUp (n + 1) := fun hh => absurd ((h 1 (by norm_num)).1 hh) (by norm_num)
  have N2 : ¬ IsUp (n + 2) := fun hh => absurd ((h 2 (by norm_num)).1 hh) (by norm_num)
  have N3 : ¬ IsUp (n + 3) := fun hh => absurd ((h 3 (by norm_num)).1 hh) (by norm_num)
  have N4 : ¬ IsUp (n + 4) := fun hh => absurd ((h 4 (by norm_num)).1 hh) (by norm_num)
  have M5 : IsUp (n + 5) := (h 5 (by norm_num)).2 (by norm_num)
  have N6 : ¬ IsUp (n + 6) := fun hh => absurd ((h 6 (by norm_num)).1 hh) (by norm_num)
  have N7 : ¬ IsUp (n + 7) := fun hh => absurd ((h 7 (by norm_num)).1 hh) (by norm_num)
  have N8 : ¬ IsUp (n + 8) := fun hh => absurd ((h 8 (by norm_num)).1 hh) (by norm_num)
  have N9 : ¬ IsUp (n + 9) := fun hh => absurd ((h 9 (by norm_num)).1 hh) (by norm_num)
  have M10 : IsUp (n + 10) := (h 10 (by norm_num)).2 (by norm_num)
  have N11 : ¬ IsUp (n + 11) := fun hh => absurd ((h 11 (by norm_num)).1 hh) (by norm_num)
  have N12 : ¬ IsUp (n + 12) := fun hh => absurd ((h 12 (by norm_num)).1 hh) (by norm_num)
  have N13 : ¬ IsUp (n + 13) := fun hh => absurd ((h 13 (by norm_num)).1 hh) (by norm_num)
  have N14 : ¬ IsUp (n + 14) := fun hh => absurd ((h 14 (by norm_num)).1 hh) (by norm_num)
  have M15 : IsUp (n + 15) := (h 15 (by norm_num)).2 (by norm_num)
  exact core_U_5_5_5
    (δ n) (δ (n + 1)) (δ (n + 2)) (δ (n + 3)) (δ (n + 4)) (δ (n + 5)) (δ (n + 6)) (δ (n + 7)) (δ (n + 8)) (δ (n + 9)) (δ (n + 10)) (δ (n + 11)) (δ (n + 12)) (δ (n + 13)) (δ (n + 14)) (δ (n + 15))
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (by have := delta_add n 1 1 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 2 3 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 3 4 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 4 6 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 5 8 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 6 9 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 7 11 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 8 12 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 9 14 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 10 16 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 11 17 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 12 19 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 13 21 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 14 22 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by have := delta_add n 15 24 (by norm_num; linarith) (by norm_num; linarith); push_cast at this; exact this)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    M0.lt_delta
    (isDown_of_not_isUp (by omega) N1).delta_lt
    (isDown_of_not_isUp (by omega) N2).delta_lt
    (isDown_of_not_isUp (by omega) N3).delta_lt
    (isDown_of_not_isUp (by omega) N4).delta_lt
    M5.lt_delta
    (isDown_of_not_isUp (by omega) N6).delta_lt
    (isDown_of_not_isUp (by omega) N7).delta_lt
    (isDown_of_not_isUp (by omega) N8).delta_lt
    (isDown_of_not_isUp (by omega) N9).delta_lt
    M10.lt_delta
    (isDown_of_not_isUp (by omega) N11).delta_lt
    (isDown_of_not_isUp (by omega) N12).delta_lt
    (isDown_of_not_isUp (by omega) N13).delta_lt
    (isDown_of_not_isUp (by omega) N14).delta_lt
    M15.lt_delta
    (lt_of_not_ge fun hθ => N2 (by have hh := up_plus2 (N := n) (by omega) M0 hθ; rwa [show n + 2 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N4 (by have hh := up_minus1 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 1 = n + 4 by omega] at hh))
    (lt_of_not_ge fun hθ => N7 (by have hh := up_plus2 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 + 2 = n + 7 by omega] at hh))
    (lt_of_not_ge fun hθ => N2 (by have hh := up_minus3 (N := n + 5) (by omega) M5 hθ; rwa [show n + 5 - 3 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N9 (by have hh := up_minus1 (N := n + 10) (by omega) M10 hθ; rwa [show n + 10 - 1 = n + 9 by omega] at hh))
    (lt_of_not_ge fun hθ => N12 (by have hh := up_plus2 (N := n + 10) (by omega) M10 hθ; rwa [show n + 10 + 2 = n + 12 by omega] at hh))
    (lt_of_not_ge fun hθ => N7 (by have hh := up_minus3 (N := n + 10) (by omega) M10 hθ; rwa [show n + 10 - 3 = n + 7 by omega] at hh))
    (lt_of_not_ge fun hθ => N2 (by have hh := up_minus8 (N := n + 10) (by omega) M10 hθ; rwa [show n + 10 - 8 = n + 2 by omega] at hh))
    (lt_of_not_ge fun hθ => N14 (by have hh := up_minus1 (N := n + 15) (by omega) M15 hθ; rwa [show n + 15 - 1 = n + 14 by omega] at hh))
    (lt_of_not_ge fun hθ => N12 (by have hh := up_minus3 (N := n + 15) (by omega) M15 hθ; rwa [show n + 15 - 3 = n + 12 by omega] at hh))
    (lt_of_not_ge fun hθ => N7 (by have hh := up_minus8 (N := n + 15) (by omega) M15 hθ; rwa [show n + 15 - 8 = n + 7 by omega] at hh))

end OpenProblemsLab.FibWalk
