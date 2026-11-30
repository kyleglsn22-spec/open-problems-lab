import Lab.Sportiello.Transfer

/-! `B`-enumeration, first entry value `2`, colour red (kernel evaluation). -/

namespace OpenProblemsLab.Sportiello

set_option maxRecDepth 100000 in
theorem pcountB_2_true : pcount okJ gJ 6 [(2, true)] = 51 := by decide +kernel

end OpenProblemsLab.Sportiello
