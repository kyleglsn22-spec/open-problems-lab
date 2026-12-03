import Lab

/-!
Full transitive axiom audit (slow, ~8 minutes; not run in CI).

Collects the axioms of EVERY theorem declared in a `Lab.*` module (including auxiliary ones)
with `Lean.collectAxioms`, and lists any that use something other than `propext`,
`Classical.choice` and `Quot.sound`. Run: `lake env lean scripts/AuditAllAxioms.lean`.
-/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut n := 0
  let mut bad : Array (Name × Array Name) := #[]
  let std : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for (nm, ci) in env.constants.toList do
    let some mi := env.getModuleIdxFor? nm | continue
    let modName := env.header.moduleNames[mi.toNat]!
    unless (`Lab).isPrefixOf modName do continue
    unless ci matches .thmInfo _ do continue
    n := n + 1
    let axs ← liftCoreM <| Lean.collectAxioms nm
    let nonstd := axs.filter (fun a => !std.contains a)
    if nonstd.size > 0 then bad := bad.push (nm, nonstd)
  logInfo m!"checked {n} theorems from Lab modules; non-standard: {bad.size}"
  for (nm, a) in bad.toList.take 50 do logInfo m!"{nm}: {a}"
  unless bad.isEmpty do throwError "non-standard axioms found"
