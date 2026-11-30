import Lab.OkTutte.AcycG
import Lab.OkTutte.AcycGDel
import Lab.OkTutte.TauG
import Lab.OkTutte.TauGDel
import Lab.OkTutte.Conn

/-!
# OK-1: Ok's Conjecture 7.2.1 is false

Chen (hexagonmath 2610.00431, §1) gives the smallest-to-state counterexample: three vertices `u, v, w`
(here `0, 1, 2`), one edge `e = uv`, four parallel edges `uw` and five parallel edges `vw`.
Then `a(G) = 6`, `τ(G) = 4·5 + 4 + 5 = 29`, `a(G − e) = 4`, `τ(G − e) = 20`, so
`ρ(G) = 6/29 > 4/20 = ρ(G − e)` (cross-multiplied: `120 > 116`). All counts are by kernel evaluation of the
definitions in `Defs.lean` (`decide +kernel`).
-/

namespace OpenProblemsLab.OkTutte

/-- Deleting the non-bridge edge `e` lowers `a/τ` from `6/29` to `4/20`. -/
theorem ratio_drops : acyc (G.eraseIdx 0) * tau G < acyc G * tau (G.eraseIdx 0) := by
  rw [acyc_G, acyc_G_del, tau_G, tau_G_del]; decide

/-- Ok's Conjecture 7.2.1 is false. -/
theorem not_conjecture721 : ¬ Conjecture721 := by
  intro h
  have e0 : ((⟨0, by decide⟩ : Fin G.length) : ℕ) = 0 := rfl
  have hc : Connected (G.eraseIdx ((⟨0, by decide⟩ : Fin G.length) : ℕ)) := by
    rw [e0]; exact connected_G_del
  have h' := h 3 G ⟨0, by decide⟩ loopless_G connected_G hc
  rw [e0] at h'
  exact absurd h' (not_le.2 ratio_drops)

end OpenProblemsLab.OkTutte
