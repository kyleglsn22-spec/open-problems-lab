"""Two edits that are valid for any weight: after Claim 4 the minimal counterexample is of type 1
(not Good), so Claim 5 and Claim 7.6 only need a *good* reduction, not a favorable one.
The original proof used the favorable versions because they had room to spare.
Run after mkcopy.sh, from the repository root."""
s = open('Lab/HYd/Claim5.lean').read()
s = s.replace("  refine h.no_fav_del (X := {v}) (R := {v}) (D := hit E {v}) (hE (del E {v}))",
              "  refine h.no_good_del (X := {v}) (R := {v}) (D := hit E {v}) (hE (del E {v}))")
open('Lab/HYd/Claim5.lean', 'w').write(s)
s = open('Lab/HYd/Star5.lean').read()
anchor = "/-- An `F₇` in `H' = Hf + S₀`"
lem = '''namespace MinCex
variable {E : Finset (Finset α)}
/-- Type-1 version of `no_plus`: a good reduction is impossible. -/
lemma no_plus_good (h : MinCex E) {E' : Finset (Finset α)} (k : ℕ) (hs : sz E' < sz E)
    (hL : IsL3 E') (hF : F7Free E')
    (hT : ∀ T, IsTransversal E' T → ∃ T₀ : Finset α, T₀.card ≤ T.card + k ∧ IsTransversal E T₀)
    (hw : wt E' + 17000 * k ≤ wt E) : False := by
  obtain ⟨T, hT', hTw⟩ := (h.ih E' hs hL hF).1
  obtain ⟨T₀, hc, hT₀⟩ := hT T hT'
  exact h.not_good ⟨T₀, hT₀, by omega⟩
end MinCex

'''
s = s.replace(anchor, lem + anchor, 1)
s = s.replace("  refine h.no_plus 3 ?_ ((h.L.mono (del_subset _ _)).insert hc hlin) hF ?_ ?_",
              "  refine h.no_plus_good 3 ?_ ((h.L.mono (del_subset _ _)).insert hc hlin) hF ?_ ?_")
open('Lab/HYd/Star5.lean', 'w').write(s)
