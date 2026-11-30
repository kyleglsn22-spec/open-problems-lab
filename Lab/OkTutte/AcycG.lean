import Lab.OkTutte.Graph

/-! Kernel count for OK-1 (see `Main.lean`). -/

namespace OpenProblemsLab.OkTutte

theorem acyc_G : acyc G = 6 := by decide +kernel

end OpenProblemsLab.OkTutte
