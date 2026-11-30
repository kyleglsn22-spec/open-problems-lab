import Lab.Sportiello.Transfer

/-! `B`-enumeration, first entry value `4`, colour blue (kernel evaluation). -/

namespace OpenProblemsLab.Sportiello

set_option maxRecDepth 100000 in
theorem pcountB_4_false : pcount okJ gJ 6 [(4, false)] = 35 := by decide +kernel

end OpenProblemsLab.Sportiello
