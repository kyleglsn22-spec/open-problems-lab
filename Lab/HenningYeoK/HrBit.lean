import Lab.HenningYeoK.P2Fin

/-!
# Claim 4.6 failing sub-case: bitmask tables

The local pictures of the failing sub-case of Claim 4.6 (`hrL`: four lines of `F₇`, the edge
`{x, v₁, v₂}` and the edges `e₁ = {v₁} ∪ A₁`, `e₂ = {v₂} ∪ A₂`) and a bitmask version `checkA`
of `LocalCheck` with its soundness. A table `okHr` lists one witness `(Q, X₀)` (coded
`Q·65536 + X₀`) per configuration; `hr_gen` turns a checked table into `LocalCheck` facts.
-/

namespace OpenProblemsLab.HYK

open OpenProblemsLab.HY

/-- `Fin 7 ↪ Fin 11`. -/
def emb11 : Fin 7 → Fin 11 := Fin.castLE (by norm_num)

/-- The other non-centre line. -/
def Mp (k : Fin 5) : Finset (Fin 7) := if k = 3 then F7L 4 else F7L 3

/-- Local edges: lines `j ≠ l`, `{x, v₁, v₂} = {a, b, c}`, `e₁ = {b} ∪ A₁`, `e₂ = {c} ∪ A₂`. -/
def hrL {n : ℕ} (emb : Fin 7 → Fin n) (a b c : Fin n) (l : Fin 5) (A₁ A₂ : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  ((Finset.univ.erase l).image (fun j => (F7L j).image emb)) ∪ {{a, b, c}, insert b A₁, insert c A₂}

/-- Valid configurations, `|S| = 3` (labels `Fin 10`). -/
def HrValid10 (k l : Fin 5) (A₁ A₂ pos : Finset (Fin 10)) : Prop :=
  (F7L l).image emb7 ⊆ A₁ ∪ A₂ ∧ (A₁ ∩ A₂).card ≤ 1 ∧ l ≠ k ∧ pos ⊆ (Mp k).image emb7 ∧
    (pos ∩ (Mp k).image emb7).Nonempty

/-- Valid configurations, `|S| = 4` (labels `Fin 11`, `z = 10`). -/
def HrValid11 (k l : Fin 5) (A₁ A₂ pos : Finset (Fin 11)) : Prop :=
  (F7L l).image emb11 ⊆ A₁ ∪ A₂ ∧ (A₁ ∩ A₂).card ≤ 1 ∧ (10 : Fin 11) ∈ A₁ ∪ A₂ ∧
    pos ⊆ insert 10 ((Mp k).image emb11) ∧ (pos ∩ (Mp k).image emb11).Nonempty

namespace Bit

/-! ### `checkA`: a bitmask `LocalCheck` -/

/-- Reduce masks to `n` bits and remove duplicates. -/
def nrm (n : ℕ) (L : List ℕ) : List ℕ := (L.map (· % 2 ^ n)).dedup

lemma dec_mod (n a : ℕ) : dec n (a % 2 ^ n) = dec n a := by
  ext i
  simp only [mem_dec, Nat.testBit_mod_two_pow, i.isLt, decide_true, Bool.true_and]

lemma decL_nrm (n : ℕ) (L : List ℕ) : decL n (nrm n L) = decL n L := by
  ext e
  simp only [mem_decL, nrm, List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, (dec_mod n a).symm⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, dec_mod n a⟩

lemma nrm_lt (n : ℕ) (L : List ℕ) : ∀ a ∈ nrm n L, a < 2 ^ n := by
  intro a ha
  simp only [nrm, List.mem_dedup, List.mem_map] at ha
  obtain ⟨b, -, rfl⟩ := ha
  exact Nat.mod_lt _ (by positivity)

/-- The bitmask local check, on duplicate-free `n`-bit masks. -/
def checkA0 (n : ℕ) (L : List ℕ) (out pos Q X : ℕ) : Bool :=
  let F := full n
  let survL := L.filter (fun e => disj n e X)
  let hitL := L.filter (fun e => !disj n e X)
  let sL := bAll survL
  let nX := F ^^^ X
  let gone := nX &&& (F ^^^ out) &&& bAll L &&& (F ^^^ sL)
  let iso := survL.filter (fun e => survL.all (fun e' => e' == e || disj n e' e))
  let risk := nX &&& bAll hitL &&& (bAll iso ||| (out &&& (F ^^^ sL)))
  let colocal := (List.range n).all (fun i => (List.range n).all (fun j =>
    !(Q.testBit i && Q.testBit j && i != j) || L.any (fun e => e.testBit i && e.testBit j)))
  disj n X (F ^^^ bAll L) && (hitL.length != 0) && disj n Q (F ^^^ (X &&& pos)) && colocal &&
    decide (34000 * pc n X + 983 * pc n risk + 2042 ≤
      8018 * (pc n X + pc n gone) + 7980 * hitL.length + 6014 * pc n Q)

/-- The bitmask local check. -/
def checkA (n : ℕ) (L : List ℕ) (out pos Q X : ℕ) : Bool := checkA0 n (nrm n L) out pos Q X

section SoundA

variable {n : ℕ} {L : List ℕ} {out pos Q X : ℕ}

lemma goneL_eq : goneL (decL n L) (dec n out) (dec n X) =
    dec n ((full n ^^^ X) &&& (full n ^^^ out) &&& bAll L &&&
      (full n ^^^ bAll (L.filter (fun e => disj n e X)))) := by
  ext i
  unfold goneL
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_dec_land,
    mem_dec_compl, mem_known_L, allHit_iff]
  tauto

lemma mem_isoL_iff (hlt : ∀ a ∈ L, a < 2 ^ n) {i : Fin n} :
    (∃ e ∈ isoL (decL n L) (dec n X), i ∈ e) ↔
    i ∈ dec n (bAll ((L.filter (fun e => disj n e X)).filter (fun e =>
      (L.filter (fun e => disj n e X)).all (fun e' => e' == e || disj n e' e)))) := by
  rw [mem_dec_bAll]
  have hsurv : ∀ e, e ∈ survL (decL n L) (dec n X) ↔ ∃ a ∈ L, disj n a X = true ∧ dec n a = e := by
    intro e
    unfold survL
    simp only [Finset.mem_filter, mem_decL]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hd⟩; exact ⟨a, ha, disj_iff.2 hd, rfl⟩
    · rintro ⟨a, ha, hd, rfl⟩; exact ⟨⟨a, ha, rfl⟩, disj_iff.1 hd⟩
  unfold isoL
  simp only [Finset.mem_filter, List.mem_filter, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, ⟨hes, hall⟩, hi⟩
    obtain ⟨a, ha, hda, rfl⟩ := (hsurv e).1 hes
    refine ⟨a, ⟨⟨ha, hda⟩, fun b hb => ?_⟩, hi⟩
    obtain ⟨hbL, hbd⟩ := hb
    by_cases hba : b = a
    · left; exact hba
    · right
      have := hall (dec n b) ((hsurv _).2 ⟨b, hbL, hbd, rfl⟩)
        (fun h => hba (dec_inj (hlt b hbL) (hlt a ha) h))
      exact disj_iff.2 this.symm
  · rintro ⟨a, ⟨⟨ha, hda⟩, hall⟩, hi⟩
    refine ⟨dec n a, ⟨(hsurv _).2 ⟨a, ha, hda, rfl⟩, fun e' he' hne => ?_⟩, hi⟩
    obtain ⟨b, hbL, hbd, rfl⟩ := (hsurv e').1 he'
    rcases hall b ⟨hbL, hbd⟩ with hba | hdb
    · exact absurd (by rw [hba]) hne
    · exact (disj_iff.1 hdb).symm

lemma riskL_eq (hlt : ∀ a ∈ L, a < 2 ^ n) :
    riskL (decL n L) (dec n out) (dec n X) =
    dec n ((full n ^^^ X) &&& bAll (L.filter (fun e => !disj n e X)) &&&
      (bAll ((L.filter (fun e => disj n e X)).filter (fun e =>
        (L.filter (fun e => disj n e X)).all (fun e' => e' == e || disj n e' e))) |||
        (out &&& (full n ^^^ bAll (L.filter (fun e => disj n e X)))))) := by
  ext i
  unfold riskL
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_dec_land,
    mem_dec_compl, mem_dec_lor, hitL_some, mem_isoL_iff hlt, allHit_iff]
  tauto

theorem checkA0_sound (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < 2 ^ n)
    (h : checkA0 n L out pos Q X = true) :
    LocalCheck (decL n L) (dec n out) (dec n pos) (dec n Q) (dec n X) := by
  unfold checkA0 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hXk, hne⟩, hQ⟩, hcol⟩, hineq⟩ := h
  have hcardL : (hitL (decL n L) (dec n X)).card = (L.filter (fun e => !disj n e X)).length := by
    unfold hitL
    rw [card_filter_decL hnd hlt]
    congr 1
    refine List.filter_congr fun a _ => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true', ← Bool.not_eq_true, disj_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := Finset.disjoint_left.1 (disj_iff.1 hXk) hi
    rw [mem_dec_compl, ← mem_known_L, not_not] at this
    exact this
  · rw [bne_iff_ne, ne_eq] at hne
    rw [← Finset.card_pos, hcardL]
    omega
  · intro i hi
    have := Finset.disjoint_left.1 (disj_iff.1 hQ) hi
    rw [mem_dec_compl, not_not, mem_dec_land] at this
    exact Finset.mem_inter.2 this
  · intro i hi j hj hij
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, List.any_eq_true, Bool.and_eq_true] at hcol
    rcases hcol i i.isLt j j.isLt with ((h1 | h1) | h1) | ⟨e, he, h1, h2⟩
    · rw [mem_dec] at hi; rw [hi] at h1; exact absurd h1 (by simp)
    · rw [mem_dec] at hj; rw [hj] at h1; exact absurd h1 (by simp)
    · simp only [bne_eq_false_iff_eq] at h1; exact absurd (Fin.ext h1) hij
    · exact ⟨dec n e, mem_decL.2 ⟨e, he, rfl⟩, mem_dec.2 h1, mem_dec.2 h2⟩
  · rw [riskL_eq hlt, goneL_eq, hcardL, card_dec, card_dec, card_dec, card_dec]
    exact hineq

theorem checkA_sound (h : checkA n L out pos Q X = true) :
    LocalCheck (decL n L) (dec n out) (dec n pos) (dec n Q) (dec n X) := by
  rw [← decL_nrm n L]
  exact checkA0_sound (List.nodup_dedup _) (nrm_lt n L) h

end SoundA

/-! ### Tables -/

/-- Sub-masks of `m` below `2 ^ n`. -/
def subsN (n m : ℕ) : List ℕ := (List.range (2 ^ n)).filter (fun P => P &&& m == P)

lemma enc_mem_subsN {n m : ℕ} {S : Finset (Fin n)} (h : S ⊆ dec n m) : enc S ∈ subsN n m := by
  unfold subsN
  rw [List.mem_filter, List.mem_range, beq_iff_eq]
  refine ⟨enc_lt S, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_land]
  cases hk : (enc S).testBit k
  · rfl
  · obtain ⟨i, hi, rfl⟩ := (testBit_enc S _).1 hk
    rw [mem_dec.1 (h hi)]; rfl

/-- `f a b` for every `a ∈ l`, with `b` read from the aligned list `r`. -/
def zipAll {β : Type} (l : List ℕ) (r : List β) (f : ℕ → β → Bool) : Bool :=
  (l.length == r.length) && (l.zip r).all (fun x => f x.1 x.2)

lemma zipAll_spec {β : Type} {l : List ℕ} {r : List β} {f : ℕ → β → Bool}
    (h : zipAll l r f = true) {a : ℕ} (ha : a ∈ l) : ∃ b, f a b = true := by
  unfold zipAll at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨b, hb⟩ := exists_zip_of_mem h.1 ha
  exact ⟨b, h.2 _ hb⟩

/-- The masks of the lines of `F₇`. -/
def hrLm : Fin 5 → ℕ := ![7, 25, 97, 42, 84]

/-- The local edges as masks. -/
def hrM (l : Fin 5) (a1 a2 : ℕ) : List ℕ :=
  ((List.finRange 5).filter (fun j => j != l)).map hrLm ++ [896, a1 ||| 256, a2 ||| 512]

/-- One table: for each `a₁ ∈ A`, `a₂ ∈ A`, `p ∈ P` with `V a₁ a₂ p`, a witness. -/
def okHr (n : ℕ) (l : Fin 5) (A P : List ℕ) (V : ℕ → ℕ → ℕ → Bool) (T : List (List (List ℕ))) :
    Bool :=
  zipAll A T (fun a1 r1 => zipAll A r1 (fun a2 r2 => zipAll P r2 (fun p c =>
    !V a1 a2 p || checkA n (hrM l a1 a2) p p (c / 65536) (c % 65536))))

lemma dec_lor_single {n a b : ℕ} {i : Fin n} (hb : dec n b = {i}) : dec n (a ||| b) = insert i (dec n a) := by
  ext j
  rw [mem_dec_lor, hb, Finset.mem_insert, Finset.mem_singleton]
  tauto

lemma hrL_dec {n : ℕ} (emb : Fin 7 → Fin n) (a b c : Fin n)
    (hemb : ∀ j, dec n (hrLm j) = (F7L j).image emb) (h789 : dec n 896 = {a, b, c})
    (h8 : dec n 256 = {b}) (h9 : dec n 512 = {c}) (l : Fin 5) (a1 a2 : ℕ) :
    hrL emb a b c l (dec n a1) (dec n a2) = decL n (hrM l a1 a2) := by
  ext e
  simp only [hrL, mem_decL, hrM, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
    Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false,
    bne_iff_ne, ne_eq]
  constructor
  · rintro (⟨j, hj, rfl⟩ | rfl | rfl | rfl)
    · exact ⟨hrLm j, Or.inl ⟨j, hj, rfl⟩, hemb j⟩
    · exact ⟨896, Or.inr (Or.inl rfl), h789⟩
    · exact ⟨a1 ||| 256, Or.inr (Or.inr (Or.inl rfl)), dec_lor_single h8⟩
    · exact ⟨a2 ||| 512, Or.inr (Or.inr (Or.inr rfl)), dec_lor_single h9⟩
  · rintro ⟨m, (⟨j, hj, rfl⟩ | rfl | rfl | rfl), rfl⟩
    · exact Or.inl ⟨j, hj, (hemb j).symm⟩
    · exact Or.inr (Or.inl h789)
    · exact Or.inr (Or.inr (Or.inl (dec_lor_single h8)))
    · exact Or.inr (Or.inr (Or.inr (dec_lor_single h9)))

/-- A checked table gives the local checks. -/
theorem hr_gen {n : ℕ} (emb : Fin 7 → Fin n) (a b c : Fin n)
    (hemb : ∀ j, dec n (hrLm j) = (F7L j).image emb) (h789 : dec n 896 = {a, b, c})
    (h8 : dec n 256 = {b}) (h9 : dec n 512 = {c}) (l : Fin 5) {lmk pmk : ℕ} {A P : List ℕ}
    (hA : subsN n lmk = A) (hP : subsN n pmk = P) {V : ℕ → ℕ → ℕ → Bool}
    {T : List (List (List ℕ))} (hT : okHr n l A P V T = true)
    {A₁ A₂ pos : Finset (Fin n)} (h1 : A₁ ⊆ dec n lmk) (h2 : A₂ ⊆ dec n lmk) (hp : pos ⊆ dec n pmk)
    (hv : V (enc A₁) (enc A₂) (enc pos) = true) :
    ∃ Q X₀, LocalCheck (hrL emb a b c l A₁ A₂) pos pos Q X₀ := by
  subst hA hP
  obtain ⟨r1, hr1⟩ := zipAll_spec hT (enc_mem_subsN h1)
  obtain ⟨r2, hr2⟩ := zipAll_spec hr1 (enc_mem_subsN h2)
  obtain ⟨c', hc⟩ := zipAll_spec hr2 (enc_mem_subsN hp)
  rw [hv, Bool.not_true, Bool.false_or] at hc
  have := checkA_sound hc
  rw [← hrL_dec emb a b c hemb h789 h8 h9] at this
  simp only [dec_enc] at this
  exact ⟨_, _, this⟩

/-! ### Validity as bits -/

/-- The index of `Mp k`. -/
def mpI (k : Fin 5) : Fin 5 := if k = 3 then 4 else 3

lemma Mp_eq (k : Fin 5) : Mp k = F7L (mpI k) := by
  unfold Mp mpI; split_ifs <;> rfl

/-- `HrValid10` in bits (with `|A₁| = |A₂| = 2`). -/
def valid10 (k l : Fin 5) (a1 a2 p : ℕ) : Bool :=
  (pc 10 a1 == 2) && (pc 10 a2 == 2) && disj 10 (hrLm l) (full 10 ^^^ (a1 ||| a2)) &&
    decide (pc 10 (a1 &&& a2) ≤ 1) && (l != k) && !disj 10 p (hrLm (mpI k))

/-- `HrValid11` in bits (with `|A₁| = |A₂| = 2`). -/
def valid11 (k l : Fin 5) (a1 a2 p : ℕ) : Bool :=
  (pc 11 a1 == 2) && (pc 11 a2 == 2) && disj 11 (hrLm l) (full 11 ^^^ (a1 ||| a2)) &&
    decide (pc 11 (a1 &&& a2) ≤ 1) && (a1 ||| a2).testBit 10 && !disj 11 p (hrLm (mpI k))

lemma pc_enc {n : ℕ} (S : Finset (Fin n)) : pc n (enc S) = S.card := by
  rw [← card_dec, dec_enc]

lemma dec_land_eq {n a b : ℕ} : dec n (a &&& b) = dec n a ∩ dec n b := by
  ext i; rw [mem_dec_land, Finset.mem_inter]

lemma disj_cover {n : ℕ} {m : ℕ} {A₁ A₂ : Finset (Fin n)} (h : dec n m ⊆ A₁ ∪ A₂) :
    disj n m (full n ^^^ (enc A₁ ||| enc A₂)) = true := by
  rw [disj_iff, Finset.disjoint_left]
  intro i hi
  rw [mem_dec_compl, mem_dec_lor, dec_enc, dec_enc, ← Finset.mem_union, not_not]
  exact h hi

lemma not_disj_of {n : ℕ} {m : ℕ} {S : Finset (Fin n)} (h : (S ∩ dec n m).Nonempty) :
    (!disj n (enc S) m) = true := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, disj_iff, dec_enc, Finset.not_disjoint_iff_nonempty_inter]
  exact h

lemma hrLm_dec10 : ∀ j : Fin 5, dec 10 (hrLm j) = (F7L j).image emb7 := by decide

lemma hrLm_dec11 : ∀ j : Fin 5, dec 11 (hrLm j) = (F7L j).image emb11 := by decide

lemma valid10_of {k l : Fin 5} {A₁ A₂ pos : Finset (Fin 10)} (h1 : A₁.card = 2) (h2 : A₂.card = 2)
    (hv : HrValid10 k l A₁ A₂ pos) : valid10 k l (enc A₁) (enc A₂) (enc pos) = true := by
  obtain ⟨hc, hi, hlk, -, hne⟩ := hv
  unfold valid10
  simp only [Bool.and_eq_true, beq_iff_eq, pc_enc, h1, h2, decide_eq_true_eq, bne_iff_ne, ne_eq,
    true_and]
  refine ⟨⟨⟨disj_cover (by rw [hrLm_dec10]; exact hc), ?_⟩, hlk⟩, not_disj_of ?_⟩
  · rw [← card_dec, dec_land_eq, dec_enc, dec_enc]; exact hi
  · rw [hrLm_dec10, ← Mp_eq]; exact hne

lemma valid11_of {k l : Fin 5} {A₁ A₂ pos : Finset (Fin 11)} (h1 : A₁.card = 2) (h2 : A₂.card = 2)
    (hv : HrValid11 k l A₁ A₂ pos) : valid11 k l (enc A₁) (enc A₂) (enc pos) = true := by
  obtain ⟨hc, hi, h10, -, hne⟩ := hv
  unfold valid11
  simp only [Bool.and_eq_true, beq_iff_eq, pc_enc, h1, h2, decide_eq_true_eq, true_and]
  refine ⟨⟨⟨disj_cover (by rw [hrLm_dec11]; exact hc), ?_⟩, ?_⟩, not_disj_of ?_⟩
  · rw [← card_dec, dec_land_eq, dec_enc, dec_enc]; exact hi
  · have : (10 : Fin 11) ∈ dec 11 (enc A₁ ||| enc A₂) := by
      rw [mem_dec_lor, dec_enc, dec_enc, ← Finset.mem_union]; exact h10
    exact mem_dec.1 this
  · rw [hrLm_dec11, ← Mp_eq]; exact hne

end Bit

end OpenProblemsLab.HYK
