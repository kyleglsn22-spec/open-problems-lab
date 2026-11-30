import Lab.Sportiello.Transfer

/-! `B`-enumeration, first entry value `3`, colour red (kernel evaluation). -/

namespace OpenProblemsLab.Sportiello

set_option maxRecDepth 100000 in
theorem pcountB_3_true : pcount okJ gJ 6 [(3, true)] = 91 := by decide +kernel

end OpenProblemsLab.Sportiello
