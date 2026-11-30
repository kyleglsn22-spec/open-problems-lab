import Lab.Sportiello.Transfer

/-! `B`-enumeration, first entry value `0`, colour blue (kernel evaluation). -/

namespace OpenProblemsLab.Sportiello

set_option maxRecDepth 100000 in
theorem pcountB_0_false : pcount okJ gJ 6 [(0, false)] = 35 := by decide +kernel

end OpenProblemsLab.Sportiello
