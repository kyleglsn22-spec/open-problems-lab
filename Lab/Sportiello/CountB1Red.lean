import Lab.Sportiello.Transfer

/-! `B`-enumeration, first entry value `1`, colour red (kernel evaluation). -/

namespace OpenProblemsLab.Sportiello

set_option maxRecDepth 100000 in
theorem pcountB_1_true : pcount okJ gJ 6 [(1, true)] = 31 := by decide +kernel

end OpenProblemsLab.Sportiello
