import Lab.Sportiello.Transfer

/-! `A`-enumeration, first value `2` (kernel evaluation). -/

namespace OpenProblemsLab.Sportiello

set_option maxRecDepth 100000 in
theorem pcountA_2 : pcount okA gA 6 [2] = 109 := by decide +kernel

end OpenProblemsLab.Sportiello
