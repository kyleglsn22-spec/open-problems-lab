import Lab.OkTutte.Graph

/-! Kernel checks for OK-1 (see `Main.lean`): connectivity and looplessness. -/

namespace OpenProblemsLab.OkTutte

theorem loopless_G : Loopless G := by decide
theorem connected_G : Connected G := by decide +kernel
theorem connected_G_del : Connected (G.eraseIdx 0) := by decide +kernel

end OpenProblemsLab.OkTutte
