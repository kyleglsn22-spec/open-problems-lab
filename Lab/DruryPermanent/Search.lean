import Lab.DruryPermanent.Basic
/-!
# DR-1 (kernel part): the permanents needed for Chalmers' matrix

Part of claim DR-1, see `Lab/DruryPermanent/Main.lean`. Each statement is checked by the
kernel (`decide +kernel`); one `7 × 7` permanent per theorem keeps memory low.
-/

namespace OpenProblemsLab.DruryPermanent

/-- Permanent of `B` (delete row and column `0` of `A`). -/
theorem perB : perRec 7 (fun a b => Az a.succ b.succ) = 1193136480 := by decide +kernel

/-- Permanent of the minor of `A` at row 1, column 0. -/
theorem perMinor1 :
    perRec 7 (fun a b => Az ((1 : Fin 8).succAbove a) b.succ) = 0 := by
  decide +kernel

/-- Permanent of the minor of `A` at row 2, column 0. -/
theorem perMinor2 :
    perRec 7 (fun a b => Az ((2 : Fin 8).succAbove a) b.succ) = 3061584 := by
  decide +kernel

/-- Permanent of the minor of `A` at row 3, column 0. -/
theorem perMinor3 :
    perRec 7 (fun a b => Az ((3 : Fin 8).succAbove a) b.succ) = -3061584 := by
  decide +kernel

/-- Permanent of the minor of `A` at row 4, column 0. -/
theorem perMinor4 :
    perRec 7 (fun a b => Az ((4 : Fin 8).succAbove a) b.succ) = 1370400 := by
  decide +kernel

/-- Permanent of the minor of `A` at row 5, column 0. -/
theorem perMinor5 :
    perRec 7 (fun a b => Az ((5 : Fin 8).succAbove a) b.succ) = -1370400 := by
  decide +kernel

/-- Permanent of the minor of `A` at row 6, column 0. -/
theorem perMinor6 :
    perRec 7 (fun a b => Az ((6 : Fin 8).succAbove a) b.succ) = 1370400 := by
  decide +kernel

/-- Permanent of the minor of `A` at row 7, column 0. -/
theorem perMinor7 :
    perRec 7 (fun a b => Az ((7 : Fin 8).succAbove a) b.succ) = 1370400 := by
  decide +kernel

/-- Permanent of `B` with its row and column 0 deleted. -/
theorem perBjj0 :
    perRec 6 (fun a b => Az ((0 : Fin 7).succAbove a).succ ((0 : Fin 7).succAbove b).succ) =
      337220864 := by
  decide +kernel

/-- Permanent of `B` with its row and column 1 deleted. -/
theorem perBjj1 :
    perRec 6 (fun a b => Az ((1 : Fin 7).succAbove a).succ ((1 : Fin 7).succAbove b).succ) =
      38965032 := by
  decide +kernel

/-- Permanent of `B` with its row and column 2 deleted. -/
theorem perBjj2 :
    perRec 6 (fun a b => Az ((2 : Fin 7).succAbove a).succ ((2 : Fin 7).succAbove b).succ) =
      38965032 := by
  decide +kernel

/-- Permanent of `B` with its row and column 3 deleted. -/
theorem perBjj3 :
    perRec 6 (fun a b => Az ((3 : Fin 7).succAbove a).succ ((3 : Fin 7).succAbove b).succ) =
      23155580 := by
  decide +kernel

/-- Permanent of `B` with its row and column 4 deleted. -/
theorem perBjj4 :
    perRec 6 (fun a b => Az ((4 : Fin 7).succAbove a).succ ((4 : Fin 7).succAbove b).succ) =
      23155580 := by
  decide +kernel

/-- Permanent of `B` with its row and column 5 deleted. -/
theorem perBjj5 :
    perRec 6 (fun a b => Az ((5 : Fin 7).succAbove a).succ ((5 : Fin 7).succAbove b).succ) =
      23155580 := by
  decide +kernel

/-- Permanent of `B` with its row and column 6 deleted. -/
theorem perBjj6 :
    perRec 6 (fun a b => Az ((6 : Fin 7).succAbove a).succ ((6 : Fin 7).succAbove b).succ) =
      23155580 := by
  decide +kernel

end OpenProblemsLab.DruryPermanent
