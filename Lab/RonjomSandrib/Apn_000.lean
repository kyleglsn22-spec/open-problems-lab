import Lab.RonjomSandrib.Cert4_33

/-! RS-2: APN certificate on `(ZMod 2)^5` for direction coordinates `(0, 0, 0, _, _)`: each
derivative `D_a(v) = FC (v + a) - FC v` is two-to-one, its fibres being `{x, x + a}`. -/

open Polynomial

namespace OpenProblemsLab.RonjomSandrib

lemma apn_cert_000 : ∀ a3 a4 x0 x1 x2 x3 x4 z0 z1 z2 z3 z4 : ZMod 2,
    ![0, 0, 0, a3, a4] ≠ 0 →
    FC (![z0, z1, z2, z3, z4] + ![0, 0, 0, a3, a4]) - FC ![z0, z1, z2, z3, z4] =
      FC (![x0, x1, x2, x3, x4] + ![0, 0, 0, a3, a4]) - FC ![x0, x1, x2, x3, x4] →
    ![z0, z1, z2, z3, z4] = ![x0, x1, x2, x3, x4] ∨
      ![z0, z1, z2, z3, z4] = ![x0, x1, x2, x3, x4] + ![0, 0, 0, a3, a4] := by
  decide +kernel

end OpenProblemsLab.RonjomSandrib
