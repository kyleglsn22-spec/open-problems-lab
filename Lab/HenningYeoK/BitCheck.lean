import Lab.HenningYeoK.LocalDelW

/-!
# A bitmask version of `LocalCheckW`

Label sets are encoded as natural numbers (bit `i` = label `i`). `checkB` computes the
leafless local check with `Nat` bit operations only, which the kernel evaluates quickly;
`checkB_sound` shows that `checkB … = true` gives `LocalCheckW` for the decoded sets.
-/

namespace OpenProblemsLab.HYK

open OpenProblemsLab.HY

namespace Bit

/-- Decode a mask. -/
def dec (n m : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => m.testBit i = true)

@[simp] lemma mem_dec {n m : ℕ} {i : Fin n} : i ∈ dec n m ↔ m.testBit i = true := by
  simp [dec]

/-- Bitwise or of a list. -/
def bAll (l : List ℕ) : ℕ := l.foldr (· ||| ·) 0

lemma testBit_bAll (l : List ℕ) (i : ℕ) : (bAll l).testBit i = true ↔ ∃ e ∈ l, e.testBit i = true := by
  induction l with
  | nil => simp [bAll]
  | cons a l ih =>
    simp only [bAll, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_lor, Bool.or_eq_true, ih]
    simp

/-- Popcount of the low `n` bits. -/
def pc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => m % 2 + pc k (m / 2)

lemma card_dec (n m : ℕ) : (dec n m).card = pc n m := by
  induction n generalizing m with
  | zero => simp [dec, pc]
  | succ k ih =>
    unfold dec
    rw [Fin.card_filter_univ_succ']
    have h1 : (Finset.univ.filter (fun x : Fin k => m.testBit (Fin.succ x : ℕ) = true)) = dec k (m / 2) := by
      ext x; simp [Nat.testBit_succ]
    rw [h1, ih, pc]
    congr 1
    simp only [Fin.val_zero, Nat.testBit_zero, decide_eq_true_eq]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

/-- The low-`n`-bit mask. -/
def full (n : ℕ) : ℕ := 2 ^ n - 1

lemma testBit_full {n i : ℕ} : (full n).testBit i = decide (i < n) := Nat.testBit_two_pow_sub_one n i

@[simp] lemma mem_dec_land {n a b : ℕ} {i : Fin n} : i ∈ dec n (a &&& b) ↔ i ∈ dec n a ∧ i ∈ dec n b := by
  simp

@[simp] lemma mem_dec_lor {n a b : ℕ} {i : Fin n} : i ∈ dec n (a ||| b) ↔ i ∈ dec n a ∨ i ∈ dec n b := by
  simp

@[simp] lemma mem_dec_compl {n a : ℕ} {i : Fin n} : i ∈ dec n (full n ^^^ a) ↔ i ∉ dec n a := by
  simp [Nat.testBit_xor, testBit_full, i.isLt]

@[simp] lemma mem_dec_bAll {n : ℕ} {l : List ℕ} {i : Fin n} : i ∈ dec n (bAll l) ↔ ∃ e ∈ l, i ∈ dec n e := by
  simp only [mem_dec]; exact testBit_bAll l i

/-- Disjointness test. -/
def disj (n a b : ℕ) : Bool := a &&& b &&& full n == 0

lemma disj_iff {n a b : ℕ} : disj n a b = true ↔ Disjoint (dec n a) (dec n b) := by
  unfold disj
  rw [beq_iff_eq, Finset.disjoint_left]
  constructor
  · intro h i ha hb
    have := congrArg (fun m => m.testBit i) h
    simp only [Nat.testBit_land, Nat.zero_testBit, testBit_full] at this
    simp only [mem_dec] at ha hb
    simp [ha, hb, i.isLt] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_land, Nat.zero_testBit, testBit_full]
    by_cases hi : i < n
    · have := h (a := ⟨i, hi⟩)
      simp only [mem_dec] at this
      cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
    · simp [hi]

lemma dec_inj {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : dec n a = dec n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have := congrArg (fun s => (⟨i, hi⟩ : Fin n) ∈ s) h
    simp only [mem_dec, eq_iff_iff] at this
    cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- Decoded local edges. -/
def decL (n : ℕ) (L : List ℕ) : Finset (Finset (Fin n)) := (L.map (dec n)).toFinset

lemma mem_decL {n : ℕ} {L : List ℕ} {e : Finset (Fin n)} : e ∈ decL n L ↔ ∃ a ∈ L, dec n a = e := by
  simp [decL]

lemma card_filter_decL {n : ℕ} {L : List ℕ} (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < 2 ^ n)
    (p : Finset (Fin n) → Prop) [DecidablePred p] :
    ((decL n L).filter p).card = (L.filter (fun a => decide (p (dec n a)))).length := by
  have hinj : ∀ a ∈ L.filter (fun a => decide (p (dec n a))), ∀ b ∈ L.filter (fun a => decide (p (dec n a))),
      dec n a = dec n b → a = b := fun a ha b hb h =>
    dec_inj (hlt a (List.mem_of_mem_filter ha)) (hlt b (List.mem_of_mem_filter hb)) h
  have hnd' : ((L.filter (fun a => decide (p (dec n a)))).map (dec n)).Nodup :=
    (List.nodup_map_iff_inj_on (hnd.filter _)).2 hinj
  have : (decL n L).filter p = ((L.filter (fun a => decide (p (dec n a)))).map (dec n)).toFinset := by
    ext e; simp only [decL, Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hp⟩; exact ⟨a, ⟨ha, hp⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hp⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hp⟩
  rw [this, List.toFinset_card_of_nodup hnd', List.length_map]

/-- Three known edges. -/
def decS (n s0 s1 s2 : ℕ) : Fin 3 → Finset (Fin n) := ![dec n s0, dec n s1, dec n s2]

/-- The bitmask local check. -/
def checkB (n : ℕ) (L : List ℕ) (s0 s1 s2 out pos Q X : ℕ) : Bool :=
  let F := full n
  let S := [s0, s1, s2]
  let survL := L.filter (fun e => disj n e X)
  let hitL := L.filter (fun e => !disj n e X)
  let survS := S.filter (fun t => disj n t X)
  let hitS := S.filter (fun t => !disj n t X)
  let known := bAll L ||| bAll S
  let sL := bAll survL
  let sW := bAll survS
  let nX := F ^^^ X
  let gone := nX &&& (F ^^^ out) &&& known &&& (F ^^^ sL) &&& (F ^^^ sW)
  let iso := survL.filter (fun e => survL.all (fun e' => e' == e || disj n e' e) && disj n e sW)
  let risk := nX &&& bAll hitL &&& (bAll iso ||| ((out ||| sW) &&& (F ^^^ sL)))
  let nb := bAll (hitS.map (fun t => t &&& nX))
  let u := (hitS.map (fun t => 3 - pc n t)).sum
  let colocal := (List.range n).all (fun i => (List.range n).all (fun j =>
    !(Q.testBit i && Q.testBit j && i != j) ||
      (L ++ S).any (fun e => e.testBit i && e.testBit j)))
  disj n X (F ^^^ known) && (hitL.length + hitS.length != 0) && disj n Q (F ^^^ (X &&& pos)) &&
    colocal &&
    decide (51000 * pc n X + 983 * (pc n (risk ||| nb) + u) ≤
      12027 * (pc n X + pc n gone) + 11970 * (hitL.length + hitS.length) + 10004 * pc n Q)

/-! ### Three-element index lemmas -/

lemma decS_apply (n s0 s1 s2 : ℕ) (j : Fin 3) : decS n s0 s1 s2 j = dec n (![s0, s1, s2] j) := by
  fin_cases j <;> rfl

lemma exists_fin3 {s0 s1 s2 : ℕ} (P : ℕ → Prop) :
    (∃ j : Fin 3, P (![s0, s1, s2] j)) ↔ ∃ t ∈ [s0, s1, s2], P t := by
  simp [Fin.exists_fin_succ]

lemma card_filter_fin3 (s0 s1 s2 : ℕ) (q : ℕ → Bool) :
    (Finset.univ.filter (fun j : Fin 3 => q (![s0, s1, s2] j) = true)).card =
      ([s0, s1, s2].filter q).length := by
  rw [Finset.card_filter, Fin.sum_univ_three]
  cases h0 : q s0 <;> cases h1 : q s1 <;> cases h2 : q s2 <;> simp [h0, h1, h2]

lemma sum_filter_fin3 (s0 s1 s2 : ℕ) (q : ℕ → Bool) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => q (![s0, s1, s2] j) = true), f (![s0, s1, s2] j) =
      (([s0, s1, s2].filter q).map f).sum := by
  rw [Finset.sum_filter, Fin.sum_univ_three]
  cases h0 : q s0 <;> cases h1 : q s1 <;> cases h2 : q s2 <;> simp [h0, h1, h2, add_assoc]

/-! ### Soundness -/

section Sound

variable {n : ℕ} {L : List ℕ} {s0 s1 s2 out pos Q X : ℕ}

lemma hitW_eq : hitW (decS n s0 s1 s2) (dec n X) =
    Finset.univ.filter (fun j : Fin 3 => (!disj n (![s0, s1, s2] j) X) = true) := by
  unfold hitW
  refine Finset.filter_congr fun j _ => ?_
  rw [decS_apply, Bool.not_eq_true', ← Bool.not_eq_true, disj_iff]

lemma card_hitW : (hitW (decS n s0 s1 s2) (dec n X)).card =
    ([s0, s1, s2].filter (fun t => !disj n t X)).length := by
  rw [hitW_eq]; exact card_filter_fin3 s0 s1 s2 (fun t => !disj n t X)

lemma uW_eq : uW (decS n s0 s1 s2) (dec n X) =
    (([s0, s1, s2].filter (fun t => !disj n t X)).map (fun t => 3 - pc n t)).sum := by
  unfold uW
  rw [hitW_eq, ← sum_filter_fin3 s0 s1 s2 (fun t => !disj n t X) (fun t => 3 - pc n t)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [decS_apply, card_dec]

lemma mem_survWv {i : Fin n} : i ∈ survWv (decS n s0 s1 s2) (dec n X) ↔
    i ∈ dec n (bAll ([s0, s1, s2].filter (fun t => disj n t X))) := by
  unfold survWv
  rw [Finset.mem_biUnion, mem_dec_bAll]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decS_apply, ← disj_iff, List.mem_filter]
  rw [exists_fin3 (fun t => disj n t X = true ∧ i ∈ dec n t)]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨t, ht, h1, h2⟩; exact ⟨t, ⟨ht, h1⟩, h2⟩
  · rintro ⟨t, ⟨ht, h1⟩, h2⟩; exact ⟨t, ht, h1, h2⟩

lemma mem_nbW {i : Fin n} : i ∈ nbW (decS n s0 s1 s2) (dec n X) ↔
    i ∈ dec n (bAll (([s0, s1, s2].filter (fun t => !disj n t X)).map
      (fun t => t &&& (full n ^^^ X)))) := by
  unfold nbW
  rw [Finset.mem_biUnion, mem_dec_bAll, hitW_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decS_apply, Finset.mem_sdiff,
    List.mem_map, List.mem_filter]
  rw [exists_fin3 (fun t => (!disj n t X) = true ∧ i ∈ dec n t ∧ i ∉ dec n X)]
  constructor
  · rintro ⟨t, ht, h1, h2, h3⟩
    exact ⟨_, ⟨t, ⟨ht, h1⟩, rfl⟩, mem_dec_land.2 ⟨h2, mem_dec_compl.2 h3⟩⟩
  · rintro ⟨_, ⟨t, ⟨ht, h1⟩, rfl⟩, h⟩
    simp only [mem_dec_land, mem_dec_compl] at h
    exact ⟨t, ht, h1, h.1, h.2⟩

lemma mem_known_L {i : Fin n} : (∃ e ∈ decL n L, i ∈ e) ↔ i ∈ dec n (bAll L) := by
  rw [mem_dec_bAll]
  simp only [mem_decL]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hi⟩; exact ⟨a, ha, hi⟩
  · rintro ⟨a, ha, hi⟩; exact ⟨_, ⟨a, ha, rfl⟩, hi⟩

lemma mem_known_S {i : Fin n} : (∃ j, i ∈ decS n s0 s1 s2 j) ↔ i ∈ dec n (bAll [s0, s1, s2]) := by
  rw [mem_dec_bAll]
  simp only [decS_apply]
  exact exists_fin3 (fun t => i ∈ dec n t)

/-- "every local edge at `i` is hit". -/
lemma allHit_iff {i : Fin n} : (∀ e ∈ decL n L, i ∈ e → ¬ Disjoint e (dec n X)) ↔
    i ∉ dec n (bAll (L.filter (fun e => disj n e X))) := by
  rw [mem_dec_bAll]
  simp only [mem_decL, List.mem_filter, not_exists, not_and]
  constructor
  · intro h a ha hi; exact h _ ⟨a, ha.1, rfl⟩ hi (disj_iff.1 ha.2)
  · rintro h _ ⟨a, ha, rfl⟩ hi hd; exact h a ⟨ha, disj_iff.2 hd⟩ hi

lemma allHitW_iff {i : Fin n} : (∀ j, i ∈ decS n s0 s1 s2 j → ¬ Disjoint (decS n s0 s1 s2 j) (dec n X)) ↔
    i ∉ dec n (bAll ([s0, s1, s2].filter (fun t => disj n t X))) := by
  rw [← mem_survWv]
  unfold survWv
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
  constructor
  · intro h j hd hi; exact h j hi hd
  · intro h j hi hd; exact h j hd hi

lemma hitL_some {i : Fin n} : (∃ e ∈ decL n L, i ∈ e ∧ ¬ Disjoint e (dec n X)) ↔
    i ∈ dec n (bAll (L.filter (fun e => !disj n e X))) := by
  rw [mem_dec_bAll]
  simp only [mem_decL, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, disj_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hi, hd⟩; exact ⟨a, ⟨ha, hd⟩, hi⟩
  · rintro ⟨a, ⟨ha, hd⟩, hi⟩; exact ⟨_, ⟨a, ha, rfl⟩, hi, hd⟩

lemma goneW_eq : goneW (decL n L) (decS n s0 s1 s2) (dec n out) (dec n X) =
    dec n ((full n ^^^ X) &&& (full n ^^^ out) &&& (bAll L ||| bAll [s0, s1, s2]) &&&
      (full n ^^^ bAll (L.filter (fun e => disj n e X))) &&&
      (full n ^^^ bAll ([s0, s1, s2].filter (fun t => disj n t X)))) := by
  ext i
  unfold goneW
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_dec_land,
    mem_dec_compl, mem_dec_lor, mem_known_L, mem_known_S, allHit_iff, allHitW_iff]
  tauto

lemma mem_isoW_iff (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < 2 ^ n) {i : Fin n} :
    (∃ e ∈ isoW (decL n L) (decS n s0 s1 s2) (dec n X), i ∈ e) ↔
    i ∈ dec n (bAll ((L.filter (fun e => disj n e X)).filter (fun e =>
      (L.filter (fun e => disj n e X)).all (fun e' => e' == e || disj n e' e) &&
        disj n e (bAll ([s0, s1, s2].filter (fun t => disj n t X)))))) := by
  rw [mem_dec_bAll]
  have hsurv : ∀ e, e ∈ survL (decL n L) (dec n X) ↔ ∃ a ∈ L, disj n a X = true ∧ dec n a = e := by
    intro e
    unfold survL
    simp only [Finset.mem_filter, mem_decL]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hd⟩; exact ⟨a, ha, disj_iff.2 hd, rfl⟩
    · rintro ⟨a, ha, hd, rfl⟩; exact ⟨⟨a, ha, rfl⟩, disj_iff.1 hd⟩
  have hsW : ∀ a, Disjoint (dec n a) (survWv (decS n s0 s1 s2) (dec n X)) ↔
      disj n a (bAll ([s0, s1, s2].filter (fun t => disj n t X))) = true := by
    intro a
    rw [disj_iff, Finset.disjoint_left, Finset.disjoint_left]
    simp only [mem_survWv]
  unfold isoW
  simp only [Finset.mem_filter, List.mem_filter, List.all_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, ⟨hes, hall, hdW⟩, hi⟩
    obtain ⟨a, ha, hda, rfl⟩ := (hsurv e).1 hes
    refine ⟨a, ⟨⟨ha, hda⟩, fun b hb => ?_, (hsW a).1 hdW⟩, hi⟩
    obtain ⟨hbL, hbd⟩ := hb
    by_cases hba : b = a
    · left; exact hba
    · right
      have := hall (dec n b) ((hsurv _).2 ⟨b, hbL, hbd, rfl⟩)
        (fun h => hba (dec_inj (hlt b hbL) (hlt a ha) h))
      exact disj_iff.2 this.symm
  · rintro ⟨a, ⟨⟨ha, hda⟩, hall, hdW⟩, hi⟩
    refine ⟨dec n a, ⟨(hsurv _).2 ⟨a, ha, hda, rfl⟩, fun e' he' hne => ?_, (hsW a).2 hdW⟩, hi⟩
    obtain ⟨b, hbL, hbd, rfl⟩ := (hsurv e').1 he'
    rcases hall b ⟨hbL, hbd⟩ with hba | hdb
    · exact absurd (by rw [hba]) hne
    · exact (disj_iff.1 hdb).symm

lemma riskW_eq (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < 2 ^ n) :
    riskW (decL n L) (decS n s0 s1 s2) (dec n out) (dec n X) =
    dec n ((full n ^^^ X) &&& bAll (L.filter (fun e => !disj n e X)) &&&
      (bAll ((L.filter (fun e => disj n e X)).filter (fun e =>
        (L.filter (fun e => disj n e X)).all (fun e' => e' == e || disj n e' e) &&
          disj n e (bAll ([s0, s1, s2].filter (fun t => disj n t X))))) |||
        ((out ||| bAll ([s0, s1, s2].filter (fun t => disj n t X))) &&&
          (full n ^^^ bAll (L.filter (fun e => disj n e X)))))) := by
  ext i
  unfold riskW
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_dec_land,
    mem_dec_compl, mem_dec_lor, hitL_some, mem_isoW_iff hnd hlt, mem_survWv, allHit_iff]
  tauto

lemma union_nbW (m : ℕ) : dec n m ∪ nbW (decS n s0 s1 s2) (dec n X) =
    dec n (m ||| bAll (([s0, s1, s2].filter (fun t => !disj n t X)).map
      (fun t => t &&& (full n ^^^ X)))) := by
  ext i
  rw [Finset.mem_union, mem_nbW, mem_dec_lor]

theorem checkB_sound (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < 2 ^ n)
    (h : checkB n L s0 s1 s2 out pos Q X = true) :
    LocalCheckW (decL n L) (decS n s0 s1 s2) (dec n out) (dec n pos) (dec n Q) (dec n X) := by
  unfold checkB at h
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
    rw [mem_dec_compl, mem_dec_lor, ← mem_known_L, ← mem_known_S, not_not] at this
    exact this
  · rw [bne_iff_ne, ne_eq] at hne
    by_cases h1 : (hitL (decL n L) (dec n X)).Nonempty
    · exact Or.inl h1
    · right
      rw [Finset.not_nonempty_iff_eq_empty] at h1
      have h2 := congrArg Finset.card h1
      rw [hcardL, Finset.card_empty] at h2
      rw [← Finset.card_pos, card_hitW]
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
    · rcases List.mem_append.1 he with heL | heS
      · exact Or.inl ⟨dec n e, mem_decL.2 ⟨e, heL, rfl⟩, mem_dec.2 h1, mem_dec.2 h2⟩
      · right
        have : ∃ k : Fin 3, ![s0, s1, s2] k = e := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at heS
          rcases heS with rfl | rfl | rfl
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
        obtain ⟨k, rfl⟩ := this
        exact ⟨k, by rw [decS_apply]; exact mem_dec.2 h1, by rw [decS_apply]; exact mem_dec.2 h2⟩
  · rw [riskW_eq hnd hlt, union_nbW, goneW_eq, uW_eq, card_hitW, hcardL, card_dec, card_dec, card_dec,
      card_dec]
    exact hineq

end Sound

end Bit

end OpenProblemsLab.HYK
