import Lab.Sportiello.Transfer

/-! `A`-enumeration, first value `0` (kernel evaluation). -/

namespace OpenProblemsLab.Sportiello

set_option maxRecDepth 100000 in
theorem pcountA_0 : pcount okA gA 6 [0] = 108 := by decide +kernel

end OpenProblemsLab.Sportiello
