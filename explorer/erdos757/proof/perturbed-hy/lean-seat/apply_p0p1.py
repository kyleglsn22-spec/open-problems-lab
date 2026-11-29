"""Apply P0 + P1 to a scratch Lab/HYd made by `mkcopy.sh 4009 3990 983 1021` + `fixes.py`.
P1: HasExc also counts an inner vertex of a pendant gadget (IsPendant); patches IsClosed.hasExc,
Claim45 (Or.inl) and claim6 (third case, discharged by the open stub `MinCex.p2`).
P0: copies Pendant.lean + PendT0..4.lean and imports Pendant from Theorem6.
Run from the repo root."""
import shutil, os
here = os.path.dirname(os.path.abspath(__file__))
def patch(p, old, new):
    s = open(p).read(); assert s.count(old) == 1, (p, old[:60]); open(p, 'w').write(s.replace(old, new))
F = 'Lab/HYd/Framework.lean'
patch(F, """/-- An exceptional vertex: a vertex of degree 1 in an isolated edge or in a component that is a
copy of `H₁₀` or `H₁₀'`. -/
def HasExc (E : Finset (Finset α)) : Prop :=
  ∃ x, deg E x = 1 ∧ (x ∈ verts (isoEdges E) ∨
    ∃ F, IsClosed E F ∧ x ∈ verts F ∧ IsGadget F)""",
"""/-- A pendant gadget: a copy `F ⊆ E` of `H₁₀`/`H₁₀'` attached through its edge `f`: no edge of
`E` outside `F` meets an inner vertex (a vertex of `F` not on `f`). -/
def IsPendant (E F : Finset (Finset α)) (f : Finset α) : Prop :=
  F ⊆ E ∧ IsGadget F ∧ f ∈ F ∧ ∀ e ∈ E, e ∉ F → Disjoint e (verts F \\ f)

/-- An exceptional vertex: a vertex of degree 1 in an isolated edge, in a component that is a
copy of `H₁₀` or `H₁₀'`, or an inner vertex of a pendant gadget. -/
def HasExc (E : Finset (Finset α)) : Prop :=
  ∃ x, deg E x = 1 ∧ (x ∈ verts (isoEdges E) ∨
    (∃ F, IsClosed E F ∧ x ∈ verts F ∧ IsGadget F) ∨
    ∃ F f, IsPendant E F f ∧ x ∈ verts F ∧ x ∉ f)""")
patch(F, """    rcases hx with hx | ⟨G, hG, hxG, _⟩
    · exact verts_mono (isoEdges_subset F) hx
    · exact verts_mono hG.1 hxG
  refine ⟨x, (hF.deg_eq hxF) ▸ hx1, ?_⟩
  rcases hx with hx | ⟨G, hG, hxG, hc⟩
  · left; rw [hF.isoEdges]; exact verts_mono Finset.subset_union_left hx
  · exact Or.inr ⟨G, hF.trans hG, hxG, hc⟩""",
"""    rcases hx with hx | ⟨G, hG, hxG, _⟩ | ⟨G, f, hP, hxG, _⟩
    · exact verts_mono (isoEdges_subset F) hx
    · exact verts_mono hG.1 hxG
    · exact verts_mono hP.1 hxG
  refine ⟨x, (hF.deg_eq hxF) ▸ hx1, ?_⟩
  rcases hx with hx | ⟨G, hG, hxG, hc⟩ | ⟨G, f, ⟨hGF, hgad, hfG, hout⟩, hxG, hxf⟩
  · left; rw [hF.isoEdges]; exact verts_mono Finset.subset_union_left hx
  · exact Or.inr (Or.inl ⟨G, hF.trans hG, hxG, hc⟩)
  · refine Or.inr (Or.inr ⟨G, f, ⟨hGF.trans hF.1, hgad, hfG, fun e he heG => ?_⟩, hxG, hxf⟩)
    by_cases heF : e ∈ F
    · exact hout e heF heG
    · have hd : Disjoint e (verts F) := by
        by_contra hd; exact heF (hF.2 e he hd)
      exact Finset.disjoint_of_subset_right
        (Finset.sdiff_subset.trans (verts_mono hGF)) hd""")
patch('Lab/HYd/Claim45.lean', "Or.inr ⟨E, ⟨subset_rfl, fun f hf _ => hf⟩,\n    L.x_verts, l, a', b', ha', hb', hab', ext10 g x v₁ v₂, hinj, hEq⟩⟩",
      "Or.inr (Or.inl ⟨E, ⟨subset_rfl, fun f hf _ => hf⟩,\n    L.x_verts, l, a', b', ha', hb', hab', ext10 g x v₁ v₂, hinj, hEq⟩)⟩")
C = 'Lab/HYd/Claim5.lean'
patch(C, "    rintro ⟨z, -, hz⟩\n    rcases hz with hz | ⟨F, hF, hzF, hgad⟩",
      "    rintro ⟨z, hz1, hz⟩\n    rcases hz with hz | ⟨F, hF, hzF, hgad⟩ | ⟨F, f', hP, hzF, hzf⟩")
patch(C, "      exact hno ⟨F, hK, hyK, hgad⟩\n",
      "      exact hno ⟨F, hK, hyK, hgad⟩\n    · exact h.p2 hx hy he hxe hye h0 hK hyK hP hz1 hzF hzf\n")
patch(C, "/-- **Claim 6**", '''/-- **(P2)** (stub, open): in Claim 6, the component `K` of `H - x` through `y` has no pendant
gadget whose leaf is inner. -/
lemma p2 (h : MinCex E) {x y : α} (hx : deg E x = 3) (hy : deg E y = 2) {e : Finset α}
    (he : e ∈ E) (hxe : x ∈ e) (hye : y ∈ e) (h0 : hE (del E {x}) = 0)
    {K : Finset (Finset α)} (hK : IsClosed (del E {x}) K) (hyK : y ∈ verts K)
    {F : Finset (Finset α)} {f : Finset α} (hP : IsPendant K F f) {z : α} (hz : deg K z = 1)
    (hzF : z ∈ verts F) (hzf : z ∉ f) : False := by
  sorry

/-- **Claim 6**''')
for n in ['Pendant'] + [f'PendT{k}' for k in range(5)]:
    shutil.copy(os.path.join(here, n + '.lean'), f'Lab/HYd/{n}.lean')
patch('Lab/HYd/Theorem6.lean', 'import Lab.HYd.Claim15b\n', 'import Lab.HYd.Claim15b\nimport Lab.HYd.Pendant\n')
