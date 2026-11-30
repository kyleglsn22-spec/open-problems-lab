import Lab.Sportiello.Transfer

/-! `A`-enumeration, first value `4` (kernel evaluation). -/

namespace OpenProblemsLab.Sportiello

set_option maxRecDepth 100000 in
theorem pcountA_4 : pcount okA gA 6 [4] = 105 := by decide +kernel

end OpenProblemsLab.Sportiello
