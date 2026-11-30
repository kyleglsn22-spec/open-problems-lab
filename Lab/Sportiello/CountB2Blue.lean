import Lab.Sportiello.Transfer

/-! `B`-enumeration, first entry value `2`, colour blue (kernel evaluation). -/

namespace OpenProblemsLab.Sportiello

set_option maxRecDepth 100000 in
theorem pcountB_2_false : pcount okJ gJ 6 [(2, false)] = 30 := by decide +kernel

end OpenProblemsLab.Sportiello
