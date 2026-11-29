import Lab.RonjomSandrib.Cert4_03

/-! RS-2: inverse-table check of `FC` on `(ZMod 4)^5` for first coordinates `(1, 0)` (one file
per pair keeps kernel replay memory low). -/

open Polynomial

namespace OpenProblemsLab.RonjomSandrib

lemma FC4_cert_10 : ∀ a2 a3 a4 : ZMod 4,
    dec 4 (T4.getD (enc (FC ![1, 0, a2, a3, a4])) 0) = ![1, 0, a2, a3, a4] := by
  decide +kernel

end OpenProblemsLab.RonjomSandrib
