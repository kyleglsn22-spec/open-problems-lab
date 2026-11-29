import Lab.RonjomSandrib.Cert4_20

/-! RS-2: inverse-table check of `FC` on `(ZMod 4)^5` for first coordinates `(2, 1)` (one file
per pair keeps kernel replay memory low). -/

open Polynomial

namespace OpenProblemsLab.RonjomSandrib

lemma FC4_cert_21 : ∀ a2 a3 a4 : ZMod 4,
    dec 4 (T4.getD (enc (FC ![2, 1, a2, a3, a4])) 0) = ![2, 1, a2, a3, a4] := by
  decide +kernel

end OpenProblemsLab.RonjomSandrib
