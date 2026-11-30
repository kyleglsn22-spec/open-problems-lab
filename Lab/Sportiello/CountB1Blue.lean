import Lab.Sportiello.Transfer

/-! `B`-enumeration, first entry value `1`, colour blue (kernel evaluation). -/

namespace OpenProblemsLab.Sportiello

set_option maxRecDepth 100000 in
theorem pcountB_1_false : pcount okJ gJ 6 [(1, false)] = 45 := by decide +kernel

end OpenProblemsLab.Sportiello
