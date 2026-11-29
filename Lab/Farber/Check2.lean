import Lab.Farber.Circuits

/-! Part 3 of 8 of the kernel check: the first three indicator bits are false, true, false. -/

namespace OpenProblemsLab.Farber

theorem check2 : ∀ b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 : Bool,
    goodB false true false b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 = true := by
  decide +kernel

end OpenProblemsLab.Farber
