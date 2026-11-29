import Lab.RonjomSandrib.Apn_111

/-!
# RS-2: the disproof

Transfers the coordinate certificates of `Lab.RonjomSandrib.Basic` to the quotient rings
`(ZMod 4)[X]/(X^5+X^2+1)` and `(ZMod 2)[X]/(X^5+X^2+1)`, and refutes `Conjecture`.
-/

open Polynomial

namespace OpenProblemsLab.RonjomSandrib

lemma FC4_cert : ∀ a0 a1 a2 a3 a4 : ZMod 4,
    dec 4 (T4.getD (enc (FC ![a0, a1, a2, a3, a4])) 0) = ![a0, a1, a2, a3, a4] := by
  intro a0 a1
  have h4 : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases h4 a0 with rfl | rfl | rfl | rfl <;> rcases h4 a1 with rfl | rfl | rfl | rfl
  exacts [FC4_cert_00, FC4_cert_01, FC4_cert_02, FC4_cert_03, FC4_cert_10, FC4_cert_11,
    FC4_cert_12, FC4_cert_13, FC4_cert_20, FC4_cert_21, FC4_cert_22, FC4_cert_23, FC4_cert_30,
    FC4_cert_31, FC4_cert_32, FC4_cert_33]

lemma apn_cert (a x z : Fin 5 → ZMod 2) (ha : a ≠ 0)
    (hd : FC (z + a) - FC z = FC (x + a) - FC x) : z = x ∨ z = x + a := by
  rw [vec_eta a, vec_eta x, vec_eta z] at *
  have h2 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  generalize a 0 = a0, a 1 = a1, a 2 = a2 at *
  rcases h2 a0 with rfl | rfl <;> rcases h2 a1 with rfl | rfl <;> rcases h2 a2 with rfl | rfl
  exacts [apn_cert_000 _ _ _ _ _ _ _ _ _ _ _ _ ha hd, apn_cert_001 _ _ _ _ _ _ _ _ _ _ _ _ ha hd,
    apn_cert_010 _ _ _ _ _ _ _ _ _ _ _ _ ha hd, apn_cert_011 _ _ _ _ _ _ _ _ _ _ _ _ ha hd,
    apn_cert_100 _ _ _ _ _ _ _ _ _ _ _ _ ha hd, apn_cert_101 _ _ _ _ _ _ _ _ _ _ _ _ ha hd,
    apn_cert_110 _ _ _ _ _ _ _ _ _ _ _ _ ha hd, apn_cert_111 _ _ _ _ _ _ _ _ _ _ _ _ ha hd]

lemma FC4_injective : Function.Injective (FC : (Fin 5 → ZMod 4) → Fin 5 → ZMod 4) := by
  intro a b hab
  rw [vec_eta a, vec_eta b, ← FC4_cert (a 0), ← FC4_cert (b 0), ← vec_eta a, ← vec_eta b, hab]

/-! ## Transfer to the quotient rings and the disproof -/

section Transfer

lemma map_h {S T : Type*} [CommRing S] [CommRing T] (c : S →+* T) :
    (X ^ 5 + X ^ 2 + 1 : S[X]).map c = X ^ 5 + X ^ 2 + 1 := by
  simp [Polynomial.map_add, Polynomial.map_pow]

variable {R : Type*} [CommRing R] [Nontrivial R] [Finite R] {h : R[X]} (hh : h = X ^ 5 + X ^ 2 + 1)
include hh

/-- If `FC` is injective on coordinates, `F` permutes `R[X]/(h)`. -/
lemma Fpoly_bijective_of (hinj : Function.Injective (FC : (Fin 5 → R) → Fin 5 → R)) :
    Function.Bijective (fun x : AdjoinRoot h => (Fpoly _).eval x) := by
  have hφ := φ_bijective hh
  have : Finite (AdjoinRoot h) := Finite.of_surjective _ hφ.2
  rw [← Finite.injective_iff_bijective]
  intro x y hxy
  obtain ⟨a, rfl⟩ := hφ.2 x
  obtain ⟨b, rfl⟩ := hφ.2 y
  simp only [← φ_FC hh] at hxy
  rw [hinj (hφ.1 hxy)]

end Transfer

section F32

variable {h : (ZMod 2)[X]} (hh : h = X ^ 5 + X ^ 2 + 1)
include hh

lemma irreducible_h : Irreducible h := by
  have hφ := φ_bijective hh
  have hne : h ≠ 0 := by
    rw [hh]; exact (by monicity! : (X ^ 5 + X ^ 2 + 1 : (ZMod 2)[X]).Monic).ne_zero
  have : NoZeroDivisors (AdjoinRoot h) := by
    constructor
    intro x y hxy
    obtain ⟨a, rfl⟩ := hφ.2 x
    obtain ⟨b, rfl⟩ := hφ.2 y
    rw [← φ_mul hh] at hxy
    have h0 : φ h (0 : Fin 5 → ZMod 2) = 0 := by simp [φ]
    rw [← h0] at hxy ⊢
    have hab := hφ.1 hxy
    rw [vec_eta a, vec_eta b] at hab ⊢
    rcases mulC2_noZeroDiv _ _ _ _ _ _ _ _ _ _ hab with h1 | h1
    · left; rw [h1]
    · right; rw [h1]
  have : Nontrivial (AdjoinRoot h) := by
    refine ⟨⟨φ h ![1, 0, 0, 0, 0], φ h 0, fun he => ?_⟩⟩
    have := congrFun (hφ.1 he) 0
    exact absurd this (by decide)
  have : IsDomain (AdjoinRoot h) := NoZeroDivisors.to_isDomain _
  have hprime : (Ideal.span {h} : Ideal (ZMod 2)[X]).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).1 (inferInstanceAs (IsDomain (AdjoinRoot h)))
  exact ((Ideal.span_singleton_prime hne).1 hprime).irreducible

lemma Fpoly_apn : IsAPN (fun x : AdjoinRoot h => (Fpoly _).eval x) := by
  have hφ := φ_bijective hh
  intro x hx y
  obtain ⟨a, rfl⟩ := hφ.2 x
  obtain ⟨b, rfl⟩ := hφ.2 y
  have ha : a ≠ 0 := by
    rintro rfl; exact hx (by simp [φ])
  have hset : {z : AdjoinRoot h | (Fpoly _).eval (z + φ h a) - (Fpoly _).eval z = φ h b} =
      φ h '' {v | FC (v + a) - FC v = b} := by
    ext z
    obtain ⟨v, rfl⟩ := hφ.2 z
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    rw [← φ_add, ← φ_FC hh, ← φ_FC hh, ← φ_sub]
    constructor
    · intro hv; exact ⟨v, hφ.1 hv, rfl⟩
    · rintro ⟨w, hw, hwv⟩
      rw [← hφ.1 hwv, hw]
  rw [hset, Set.ncard_image_of_injective _ hφ.1]
  rcases Set.eq_empty_or_nonempty {v | FC (v + a) - FC v = b} with he | ⟨x, hx⟩
  · rw [he, Set.ncard_empty]; omega
  · have hsub : {v | FC (v + a) - FC v = b} ⊆ ({x, x + a} : Set (Fin 5 → ZMod 2)) := by
      intro z hz
      rcases apn_cert a x z ha (hz.trans hx.symm) with hzx | hzx <;> simp [hzx]
    calc _ ≤ ({x, x + a} : Set (Fin 5 → ZMod 2)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)

end F32

/-- **RS-2.** The Rønjom–Sandrib Galois-ring lifting conjecture is false:
`F = X + X^2 + X^3 + X^9 + X^10 + X^18 + X^24` permutes `GR(4,5) = (ZMod 4)[X]/(X^5+X^2+1)`,
and its reduction mod 2 is an APN permutation of `𝔽_32`. -/
theorem not_conjecture : ¬ Conjecture := by
  intro hC
  have : Fact (1 < 2 ^ 2) := ⟨by norm_num⟩
  have : NeZero (2 ^ 2) := ⟨by norm_num⟩
  have hh4 : (X ^ 5 + X ^ 2 + 1 : (ZMod 4)[X]) = X ^ 5 + X ^ 2 + 1 := rfl
  have hm : (X ^ 5 + X ^ 2 + 1 : (ZMod 4)[X]).Monic := by monicity!
  have hd : (X ^ 5 + X ^ 2 + 1 : (ZMod 4)[X]).natDegree = 5 := by compute_degree!
  have key := hC 5 2 le_rfl (X ^ 5 + X ^ 2 + 1 : (ZMod 4)[X]) hm hd
    (irreducible_h (map_h _)) (Fpoly _)
  simp only [map_Fpoly] at key
  exact key (Fpoly_bijective_of (map_h _) FC2_injective) (Fpoly_apn (map_h _))
    (Fpoly_bijective_of hh4 FC4_injective)

end OpenProblemsLab.RonjomSandrib
