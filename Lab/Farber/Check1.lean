import Lab.Farber.Circuits

/-! Part 2 of 8 of the kernel check: the first three indicator bits are false, false, true. -/

namespace OpenProblemsLab.Farber

theorem check1 : ∀ b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 : Bool,
    goodB false false true b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 = true := by
  decide +kernel

end OpenProblemsLab.Farber
