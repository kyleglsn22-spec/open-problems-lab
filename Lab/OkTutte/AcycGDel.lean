import Lab.OkTutte.Graph

/-! Kernel count for OK-1 (see `Main.lean`). -/

namespace OpenProblemsLab.OkTutte

theorem acyc_G_del : acyc (G.eraseIdx 0) = 4 := by decide +kernel

end OpenProblemsLab.OkTutte
