import Lab.HenningYeoW.BitCheck

/-!
# (P2) case tables: generic part

A configuration of (P2), up to the isomorphism class of the pendant gadget: the attaching line
`f` (mask `fm`), the gadget edges (masks `Lm`), and the traces on the gadget of `x`'s two other
edges (`a₁, a₂ ∈ TN`, where `TN` lists every possible trace) and of the edge `{x, z, w}` through
the leaf `z = 7`. Labels: gadget `0 … 9`, `x = 10`, and `w = 11` when `w` is not a gadget vertex.

`okCfg` checks one configuration: either one deletion works when every vertex of `f` may have
unknown edges (`out = f ∪ {w}`, `pos = {w}`), or for every set `P ⊆ f` of vertices with unknown
edges some deletion works (`out = pos = P ∪ {w}`).
-/

namespace OpenProblemsLab.HYW

open OpenProblemsLab.HY

namespace Bit

/-- Possible traces of an `x`-edge on the gadget: avoid the leaf `7`, at most two vertices, at
most one on each gadget edge. -/
def condB (Lm : List ℕ) (a : ℕ) : Bool :=
  (a &&& 128 == 0) && decide (pc 10 a ≤ 2) && Lm.all (fun e => decide (pc 10 (a &&& e) ≤ 1))

/-- Sub-masks of `f`. -/
def subs (f : ℕ) : List ℕ := (List.range 1024).filter (fun P => P &&& f == P)

/-- One configuration with its witness list. -/
def okCfg (n : ℕ) (L : List ℕ) (s0 s1 s2 f wb : ℕ) (ent : List ℕ) : Bool :=
  match ent with
  | [c] => checkB n L s0 s1 s2 (f ||| wb) wb (c / 65536) (c % 65536)
  | l => (l.length == (subs f).length) &&
      ((subs f).zip l).all (fun pc' => checkB n L s0 s1 s2 (pc'.1 ||| wb) (pc'.1 ||| wb)
        (pc'.2 / 65536) (pc'.2 % 65536))

lemma exists_zip_of_mem {β : Type*} {l : List ℕ} {r : List β} (hlen : l.length = r.length) {a : ℕ}
    (ha : a ∈ l) : ∃ b, (a, b) ∈ l.zip r := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hi' : i < r.length := hlen ▸ hi
  refine ⟨r[i], List.mem_iff_getElem.2 ⟨i, ?_, ?_⟩⟩
  · simp only [List.length_zip]; omega
  · simp only [List.getElem_zip]

lemma okCfg_spec {n : ℕ} {L : List ℕ} {s0 s1 s2 f wb : ℕ} {ent : List ℕ}
    (h : okCfg n L s0 s1 s2 f wb ent = true) :
    (∃ Q X, checkB n L s0 s1 s2 (f ||| wb) wb Q X = true) ∨
      ∀ P ∈ subs f, ∃ Q X, checkB n L s0 s1 s2 (P ||| wb) (P ||| wb) Q X = true := by
  unfold okCfg at h
  split at h
  · exact Or.inl ⟨_, _, h⟩
  · right
    intro P hP
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨hlen, hall⟩ := h
    obtain ⟨c, hm⟩ := exists_zip_of_mem hlen.symm hP
    exact ⟨_, _, hall (P, c) hm⟩

/-- A table of witness rows aligned with `TN × TN`. -/
def okAll (TN : List ℕ) (rows : List (List (List ℕ))) (p : ℕ → ℕ → List ℕ → Bool) : Bool :=
  (TN.length == rows.length) && (TN.zip rows).all (fun ar => (TN.length == ar.2.length) &&
    (TN.zip ar.2).all (fun be => p ar.1 be.1 be.2))

lemma okAll_spec {TN : List ℕ} {rows : List (List (List ℕ))} {p : ℕ → ℕ → List ℕ → Bool}
    (h : okAll TN rows p = true) {a₁ a₂ : ℕ} (h₁ : a₁ ∈ TN) (h₂ : a₂ ∈ TN) :
    ∃ ent, p a₁ a₂ ent = true := by
  unfold okAll at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  obtain ⟨row, hrow⟩ := exists_zip_of_mem hlen h₁
  obtain ⟨hlen2, hall2⟩ := hall _ hrow
  obtain ⟨ent, hent⟩ := exists_zip_of_mem hlen2 h₂
  exact ⟨ent, hall2 _ hent⟩

end Bit

end OpenProblemsLab.HYW
