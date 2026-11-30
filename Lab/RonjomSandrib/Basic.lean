import Mathlib

/-!
# RS-2: the Rønjom–Sandrib Galois-ring lifting conjecture is false

Rønjom and Sandrib (Cryptogr. Commun. 18 (2026), Conjecture 2) conjectured that an APN
permutation polynomial over `𝔽_{2^m}` cannot be lifted (coefficientwise) to a permutation
polynomial of the Galois ring `GR(2^k, m)` for `k > 1`.

Bartoli and Stănică (arXiv:2608.30808) disproved it.  We check one explicit counterexample
directly, without the Hensel-type permutation criterion: with
`GR(4,5) = (ZMod 4)[X]/(X^5 + X^2 + 1)` and
`F = X + X^2 + X^3 + X^9 + X^10 + X^18 + X^24` (the reduction of `(x + x^8 + x^16)^3`),
the polynomial `F` permutes all 1024 elements of `GR(4,5)`, while its reduction `f` is an
APN permutation of `𝔽_32 = (ZMod 2)[X]/(X^5 + X^2 + 1)`.

All finite checks run in the kernel (`decide +kernel`) on coordinate vectors with respect to
the power basis `1, θ, …, θ^4`.
-/

open Polynomial

namespace OpenProblemsLab.RonjomSandrib

/-! ## The statement -/

/-- `g` is almost perfect nonlinear: every equation `g (x + a) - g x = b` with `a ≠ 0` has at
most two solutions. -/
def IsAPN {K : Type*} [AddCommGroup K] (g : K → K) : Prop :=
  ∀ a : K, a ≠ 0 → ∀ b : K, {x : K | g (x + a) - g x = b}.ncard ≤ 2

/-- Rønjom–Sandrib, Conjecture 2.  `GR(2^k, m)` is presented as `(ZMod (2^k))[X]/(h)` with `h`
monic of degree `m` whose reduction `h̄` mod 2 is irreducible, so `𝔽_{2^m} = (ZMod 2)[X]/(h̄)`.
A coefficientwise lift of `f ∈ 𝔽_{2^m}[x]` is any `F ∈ GR(2^k, m)[x]` reducing to `f`.
The conjecture: if `f` is an APN permutation of `𝔽_{2^m}` then no lift `F` permutes
`GR(2^k, m)` when `k ≥ 2`. -/
def Conjecture : Prop :=
  ∀ (m k : ℕ) (hk : 2 ≤ k) (h : (ZMod (2 ^ k))[X]), h.Monic → h.natDegree = m →
    Irreducible (h.map (ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2))) →
    ∀ F : (AdjoinRoot h)[X],
      Function.Bijective (fun x => (F.map (AdjoinRoot.map
          (ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)) h
          (h.map (ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2))) dvd_rfl)).eval x) →
      IsAPN (fun x => (F.map (AdjoinRoot.map
          (ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)) h
          (h.map (ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2))) dvd_rfl)).eval x) →
      ¬ Function.Bijective (fun x => F.eval x)

/-! ## Coordinates in `R[X]/(X^5 + X^2 + 1)` -/

section Generic

variable {R : Type*} [CommRing R]

/-- Multiplication of coordinate vectors modulo `θ^5 = -θ^2 - 1`. -/
def mulC (a b : Fin 5 → R) : Fin 5 → R :=
  let c0 := a 0 * b 0
  let c1 := a 0 * b 1 + a 1 * b 0
  let c2 := a 0 * b 2 + a 1 * b 1 + a 2 * b 0
  let c3 := a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0
  let c4 := a 0 * b 4 + a 1 * b 3 + a 2 * b 2 + a 3 * b 1 + a 4 * b 0
  let c5 := a 1 * b 4 + a 2 * b 3 + a 3 * b 2 + a 4 * b 1
  let c6 := a 2 * b 4 + a 3 * b 3 + a 4 * b 2
  let c7 := a 3 * b 4 + a 4 * b 3
  let c8 := a 4 * b 4
  ![c0 - c5 + c8, c1 - c6, c2 - c5 - c7 + c8, c3 - c6 - c8, c4 - c7]

/-- `F(a) = a + a^2 + a^3 + a^9 + a^10 + a^18 + a^24` in coordinates. -/
def FC (a : Fin 5 → R) : Fin 5 → R :=
  let p2 := mulC a a
  let p3 := mulC p2 a
  let p6 := mulC p3 p3
  let p9 := mulC p6 p3
  let p10 := mulC p9 a
  let p18 := mulC p9 p9
  let p24 := mulC p18 p6
  a + p2 + p3 + p9 + p10 + p18 + p24

/-- The polynomial `X + X^2 + X^3 + X^9 + X^10 + X^18 + X^24`. -/
noncomputable def Fpoly (S : Type*) [CommRing S] : S[X] :=
  X + X ^ 2 + X ^ 3 + X ^ 9 + X ^ 10 + X ^ 18 + X ^ 24

lemma map_Fpoly {S T : Type*} [CommRing S] [CommRing T] (π : S →+* T) :
    (Fpoly S).map π = Fpoly T := by
  simp [Fpoly, Polynomial.map_add, Polynomial.map_pow]

lemma eval_Fpoly {S : Type*} [CommRing S] (x : S) :
    (Fpoly S).eval x = x + x ^ 2 + x ^ 3 + x ^ 9 + x ^ 10 + x ^ 18 + x ^ 24 := by
  simp [Fpoly]

variable (h : R[X])

/-- The element of `R[X]/(h)` with coordinates `a` in the basis `1, θ, …, θ^4`. -/
noncomputable def φ (a : Fin 5 → R) : AdjoinRoot h :=
  ∑ i : Fin 5, AdjoinRoot.of h (a i) * AdjoinRoot.root h ^ (i : ℕ)

variable {h} (hh : h = X ^ 5 + X ^ 2 + 1)
include hh

lemma root_rel : AdjoinRoot.root h ^ 5 + AdjoinRoot.root h ^ 2 + 1 = 0 := by
  have h0 : aeval (AdjoinRoot.root h) (X ^ 5 + X ^ 2 + 1 : R[X]) = 0 := by
    rw [← hh, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simpa using h0

lemma φ_mul (a b : Fin 5 → R) : φ h (mulC a b) = φ h a * φ h b := by
  have hr := root_rel hh
  simp only [φ, Fin.sum_univ_five, mulC]
  simp
  set x0 := AdjoinRoot.of h (a 0); set x1 := AdjoinRoot.of h (a 1)
  set x2 := AdjoinRoot.of h (a 2); set x3 := AdjoinRoot.of h (a 3)
  set x4 := AdjoinRoot.of h (a 4); set y0 := AdjoinRoot.of h (b 0)
  set y1 := AdjoinRoot.of h (b 1); set y2 := AdjoinRoot.of h (b 2)
  set y3 := AdjoinRoot.of h (b 3); set y4 := AdjoinRoot.of h (b 4)
  set r := AdjoinRoot.root h
  linear_combination -((x1 * y4 + x2 * y3 + x3 * y2 + x4 * y1 - x4 * y4) +
    (x2 * y4 + x3 * y3 + x4 * y2) * r + (x3 * y4 + x4 * y3) * r ^ 2 + x4 * y4 * r ^ 3) * hr

omit hh in
lemma φ_add (a b : Fin 5 → R) : φ h (a + b) = φ h a + φ h b := by
  simp only [φ, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

omit hh in
lemma φ_sub (a b : Fin 5 → R) : φ h (a - b) = φ h a - φ h b := by
  simp only [φ, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

lemma φ_FC (a : Fin 5 → R) : φ h (FC a) = (Fpoly _).eval (φ h a) := by
  have h2 := φ_mul hh a a
  have h3 := φ_mul hh (mulC a a) a
  have h6 := φ_mul hh (mulC (mulC a a) a) (mulC (mulC a a) a)
  have h9 := φ_mul hh (mulC (mulC (mulC a a) a) (mulC (mulC a a) a)) (mulC (mulC a a) a)
  set p9 := mulC (mulC (mulC (mulC a a) a) (mulC (mulC a a) a)) (mulC (mulC a a) a)
  have h10 := φ_mul hh p9 a
  have h18 := φ_mul hh p9 p9
  have h24 := φ_mul hh (mulC p9 p9) (mulC (mulC (mulC a a) a) (mulC (mulC a a) a))
  rw [eval_Fpoly]
  show φ h (a + mulC a a + mulC (mulC a a) a + p9 + mulC p9 a + mulC p9 p9 +
    mulC (mulC p9 p9) (mulC (mulC (mulC a a) a) (mulC (mulC a a) a))) = _
  rw [φ_add, φ_add, φ_add, φ_add, φ_add, φ_add, h24, h18, h10, h9, h6, h3, h2]
  ring

lemma φ_bijective [Nontrivial R] : Function.Bijective (φ h) := by
  have hm : h.Monic := by rw [hh]; monicity!
  have hd : h.natDegree = 5 := by rw [hh]; compute_degree!
  let pb := AdjoinRoot.powerBasis' hm
  let B := pb.basis.reindex (finCongr hd)
  have hB : ∀ i : Fin 5, B i = AdjoinRoot.root h ^ (i : ℕ) := by
    intro i
    simp [B, pb, Module.Basis.reindex_apply]
    rfl
  have : φ h = B.equivFun.symm := by
    funext a
    simp [φ, Module.Basis.equivFun_symm_apply, hB, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  rw [this]
  exact B.equivFun.symm.bijective

end Generic

/-! ## Finite certificates -/

section Certificates

/-- Base-`n` code of a coordinate vector. -/
def enc {n : ℕ} (v : Fin 5 → ZMod n) : ℕ :=
  (v 0).val + n * ((v 1).val + n * ((v 2).val + n * ((v 3).val + n * (v 4).val)))

/-- Decode a base-`n` code. -/
def dec (n : ℕ) (k : ℕ) : Fin 5 → ZMod n :=
  ![(k : ZMod n), ((k / n : ℕ) : ZMod n), ((k / n ^ 2 : ℕ) : ZMod n),
    ((k / n ^ 3 : ℕ) : ZMod n), ((k / n ^ 4 : ℕ) : ZMod n)]

/-- Inverse table of `FC` on `(ZMod 2)^5`. -/
def T2 : List ℕ := [0, 1, 12, 21, 26, 28, 20, 4, 18, 14, 9, 30, 24, 5, 11, 19, 3, 23, 10, 31, 29, 16, 25, 27, 2, 6, 7, 17, 13, 22, 15, 8]

lemma vec_eta {α : Type*} (v : Fin 5 → α) : v = ![v 0, v 1, v 2, v 3, v 4] := by
  funext i; fin_cases i <;> rfl

lemma FC2_cert : ∀ a0 a1 a2 a3 a4 : ZMod 2,
    dec 2 (T2.getD (enc (FC ![a0, a1, a2, a3, a4])) 0) = ![a0, a1, a2, a3, a4] := by
  decide +kernel

lemma FC2_injective : Function.Injective (FC : (Fin 5 → ZMod 2) → Fin 5 → ZMod 2) := by
  intro a b hab
  rw [vec_eta a, vec_eta b, ← FC2_cert (a 0), ← FC2_cert (b 0), ← vec_eta a, ← vec_eta b, hab]

lemma mulC2_noZeroDiv : ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ZMod 2,
    mulC ![a0, a1, a2, a3, a4] ![b0, b1, b2, b3, b4] = 0 →
      ![a0, a1, a2, a3, a4] = 0 ∨ ![b0, b1, b2, b3, b4] = 0 := by
  decide +kernel

end Certificates

end OpenProblemsLab.RonjomSandrib
