import Lab.Sportiello.Transfer

/-! `A`-enumeration, first value `3` (kernel evaluation). -/

namespace OpenProblemsLab.Sportiello

set_option maxRecDepth 100000 in
theorem pcountA_3 : pcount okA gA 6 [3] = 105 := by decide +kernel

end OpenProblemsLab.Sportiello
