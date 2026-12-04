import Lab.HenningYeoW.P2Tab

/-!
# (P2): from a table entry to a contradiction

`finishW`: a labelled local picture (gadget edges `Lm`, the three edges at `x` with traces
`s0, s1, s2`) whose table entry passes `okCfg` contradicts minimality.
-/

namespace OpenProblemsLab.HYW

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α]

namespace Bit

/-- Encode a label set. -/
def enc {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  (List.finRange n).foldr (fun i acc => if i ∈ S then 2 ^ (i : ℕ) ||| acc else acc) 0

lemma testBit_foldr {n : ℕ} (S : Finset (Fin n)) (l : List (Fin n)) (k : ℕ) :
    (l.foldr (fun i acc => if i ∈ S then 2 ^ (i : ℕ) ||| acc else acc) 0).testBit k = true ↔
      ∃ i ∈ l, i ∈ S ∧ (i : ℕ) = k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons]
    split_ifs with ha
    · rw [Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_iff]
      constructor
      · rintro (h | ⟨i, hi, hiS, rfl⟩)
        · exact ⟨a, Or.inl rfl, ha, h⟩
        · exact ⟨i, Or.inr hi, hiS, rfl⟩
      · rintro ⟨i, (rfl | hi), hiS, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨i, hi, hiS, rfl⟩
    · rw [ih]
      constructor
      · rintro ⟨i, hi, hiS, rfl⟩; exact ⟨i, Or.inr hi, hiS, rfl⟩
      · rintro ⟨i, (rfl | hi), hiS, rfl⟩
        · exact absurd hiS ha
        · exact ⟨i, hi, hiS, rfl⟩

lemma testBit_enc {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    (enc S).testBit k = true ↔ ∃ i ∈ S, (i : ℕ) = k := by
  unfold enc
  rw [testBit_foldr]
  simp

@[simp] lemma dec_enc {n : ℕ} (S : Finset (Fin n)) : dec n (enc S) = S := by
  ext i
  rw [mem_dec, testBit_enc]
  constructor
  · rintro ⟨j, hj, hji⟩; rwa [Fin.ext hji] at hj
  · intro hi; exact ⟨i, hi, rfl⟩

lemma enc_lt {n : ℕ} (S : Finset (Fin n)) : enc S < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  by_contra hb
  rw [Bool.not_eq_false, testBit_enc] at hb
  obtain ⟨i, -, rfl⟩ := hb
  exact absurd i.isLt (by omega)

end Bit

open Bit

/-- The end of every (P2) case. -/
theorem finishW {E : Finset (Finset α)} (h : MinCex E) (hleaf : ∀ v, deg E v ≠ 1) {n : ℕ}
    (φ : Fin n → α) (hφ : Function.Injective φ) {Lm : List ℕ} (hnd : Lm.Nodup)
    (hlt : ∀ a ∈ Lm, a < 2 ^ n) {s0 s1 s2 fm wb : ℕ} (hfm : fm < 1024)
    (o : Fin 3 → Finset α) (hL : ∀ e ∈ decL n Lm, e.image φ ∈ E) (ho : ∀ j, o j ∈ E)
    (hoL : ∀ j, ∀ e ∈ decL n Lm, o j ≠ e.image φ) (hoinj : Function.Injective o)
    (hs : ∀ j i, φ i ∈ o j ↔ i ∈ decS n s0 s1 s2 j)
    (hout : ∀ f ∈ E, (∀ e ∈ decL n Lm, f ≠ e.image φ) → (∀ j, f ≠ o j) → ∀ i, φ i ∈ f →
      i ∈ dec n (fm ||| wb))
    (hpos : ∀ i ∈ dec n wb, ∃ f ∈ E, (∀ e ∈ decL n Lm, f ≠ e.image φ) ∧ (∀ j, f ≠ o j) ∧ φ i ∈ f)
    {ent : List ℕ} (hent : okCfg n Lm s0 s1 s2 fm wb ent = true) : False := by
  rcases okCfg_spec hent with ⟨Q, X, hc⟩ | hsplit
  · let P : LocPicW E n := ⟨φ, hφ, decL n Lm, decS n s0 s1 s2, o, dec n (fm ||| wb), dec n wb,
      hL, ho, hoL, hoinj, hs, hout, hpos⟩
    exact P.no_localW h hleaf _ _ (checkB_sound hnd hlt hc)
  · set Ps := (dec n fm).filter (fun i => ∃ f ∈ E, (∀ e ∈ decL n Lm, f ≠ e.image φ) ∧
      (∀ j, f ≠ o j) ∧ φ i ∈ f) with hPs
    have hand : enc Ps &&& fm = enc Ps := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_land]
      cases hk : (enc Ps).testBit k
      · rfl
      · obtain ⟨i, hi, rfl⟩ := (testBit_enc Ps _).1 hk
        have := (Finset.mem_filter.1 hi).1
        rw [mem_dec] at this
        rw [this]; rfl
    have hmem : enc Ps ∈ subs fm := by
      unfold subs
      rw [List.mem_filter, List.mem_range, beq_iff_eq]
      refine ⟨?_, hand⟩
      have hfm' : fm < 2 ^ 10 := by norm_num; exact hfm
      have := Nat.and_lt_two_pow (enc Ps) hfm'
      rw [hand] at this; norm_num at this; exact this
    obtain ⟨Q, X, hc⟩ := hsplit _ hmem
    let P : LocPicW E n := ⟨φ, hφ, decL n Lm, decS n s0 s1 s2, o, dec n (enc Ps ||| wb),
      dec n (enc Ps ||| wb), hL, ho, hoL, hoinj, hs, ?_, ?_⟩
    · exact P.no_localW h hleaf _ _ (checkB_sound hnd hlt hc)
    · intro f hf hfL hfo i hi
      have := hout f hf hfL hfo i hi
      rw [mem_dec_lor] at this ⊢
      rcases this with h1 | h1
      · left; rw [dec_enc]; exact Finset.mem_filter.2 ⟨h1, f, hf, hfL, hfo, hi⟩
      · right; exact h1
    · intro i hi
      rw [mem_dec_lor, dec_enc] at hi
      rcases hi with h1 | h1
      · exact (Finset.mem_filter.1 h1).2
      · exact hpos i h1

end OpenProblemsLab.HYW
