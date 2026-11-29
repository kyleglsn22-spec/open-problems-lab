import Lab.AlonCoupon.K3

/-! Alon's coupon-collector conjecture is false: see `Basic.lean` for the definitions. -/

namespace OpenProblemsLab.AlonCoupon

open Finset

/-! ## The counterexample -/

/-- **Alon's coupon-collector conjecture is false**: `cc(C₄ ⊔ C₅) > cc(3K₃)`. -/
theorem not_alonConjecture : ¬ AlonConjecture := by
  intro h
  have := h 2 9 C45 (by norm_num) (by norm_num) C45_regular
  rw [cc_C45, cc_3K3] at this
  norm_num at this

end OpenProblemsLab.AlonCoupon
