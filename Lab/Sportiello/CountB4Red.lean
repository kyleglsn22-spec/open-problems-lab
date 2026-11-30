import Lab.Sportiello.Transfer

/-! `B`-enumeration, first entry value `4`, colour red (kernel evaluation). -/

namespace OpenProblemsLab.Sportiello

set_option maxRecDepth 100000 in
theorem pcountB_4_true : pcount okJ gJ 6 [(4, true)] = 166 := by decide +kernel

end OpenProblemsLab.Sportiello
