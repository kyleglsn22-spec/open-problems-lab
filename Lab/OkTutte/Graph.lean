import Lab.OkTutte.Defs

/-! The graph of OK-1 (see `Main.lean`). -/

namespace OpenProblemsLab.OkTutte

/-- `e = uv` (index 0), four parallel `uw` edges, five parallel `vw` edges. -/
def G : List (Fin 3 × Fin 3) :=
  [(0, 1), (0, 2), (0, 2), (0, 2), (0, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2)]

end OpenProblemsLab.OkTutte
