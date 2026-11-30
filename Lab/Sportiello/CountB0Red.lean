import Lab.Sportiello.Transfer

/-! `B`-enumeration, first entry value `0`, colour red (kernel evaluation). -/

namespace OpenProblemsLab.Sportiello

set_option maxRecDepth 100000 in
theorem pcountB_0_true : pcount okJ gJ 6 [(0, true)] = 21 := by decide +kernel

end OpenProblemsLab.Sportiello
