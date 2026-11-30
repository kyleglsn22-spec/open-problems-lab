import Lab.Sportiello.Transfer

/-! `A`-enumeration, first value `1` (kernel evaluation). -/

namespace OpenProblemsLab.Sportiello

set_option maxRecDepth 100000 in
theorem pcountA_1 : pcount okA gA 6 [1] = 109 := by decide +kernel

end OpenProblemsLab.Sportiello
