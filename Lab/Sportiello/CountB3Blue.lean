import Lab.Sportiello.Transfer

/-! `B`-enumeration, first entry value `3`, colour blue (kernel evaluation). -/

namespace OpenProblemsLab.Sportiello

set_option maxRecDepth 100000 in
theorem pcountB_3_false : pcount okJ gJ 6 [(3, false)] = 10 := by decide +kernel

end OpenProblemsLab.Sportiello
