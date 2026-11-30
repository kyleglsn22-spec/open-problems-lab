import Lab.OkTutte.Graph

/-! Kernel count for OK-1 (see `Main.lean`). -/

namespace OpenProblemsLab.OkTutte

theorem tau_G_del : tau (G.eraseIdx 0) = 20 := by decide +kernel

end OpenProblemsLab.OkTutte
