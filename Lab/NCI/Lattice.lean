import Lab.NCI.Plane
import Lab.NCI.DATree

/-!
# Wilhelm's lattice `P_{79,𝔪}` and the refutation of the NCI conjecture

`E` is the lattice of Wilhelm (arXiv:2608.27416, §2, after [Wilhelm, arXiv:2608.19414, §5]) for `p = 79` and
our explicit marking with 13 marked points per line (`Plane.lean`; Wilhelm takes
`w = ⌈√(2p)⌉ + 1 = 14`, we take `w = 13`, the least `w` with `C(w,2) ≥ p - 1`, and use all 78 pairs). From top to bottom:
* `top`;
* `atom q` for every point `q` of `F_79²` (level 1);
* `cc l e` for every line `l` and every pair `e = (i, j)`, `i < j`, of indices of its marked points (level 2,
  below the two marked points `mpt l i`, `mpt l j`); there are `C(13,2) = 78 = p - 1` per line;
* `bb l` for every line `l` (level 3, below all points of `l` and all `cc l e`);
* `bot`.

It has `1 + 6241 + 6320·78 + 6320 + 1 = 505,523` elements. We show it is a lattice, compute
`μ(atom) = -1`, `μ(cc) = 1`, `μ(bb) = 0`, prove the blocking-gadget property (Wilhelm, Lemma 5.1) for it, translate
any winning da-tree into a winning plane da-tree (Lemma 6.1) and conclude with `no_winning_plane_tree`.
-/

set_option maxRecDepth 100000

namespace Lab.NCI

open Finset Line

/-! ### Marked points -/

/-- The `i`-th marked point of a line. -/
def mpt : Line → Fin 13 → Pt
  | .nv a b, i => (a + ((i : ℕ) : F), a * (a + ((i : ℕ) : F)) + b)
  | .v c, i => (c, ((i : ℕ) : F))

lemma val_fin13 (i : Fin 13) : (((i : ℕ) : F)).val = i := by
  rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)

lemma mpt_on (l : Line) (i : Fin 13) : l.On (mpt l i) := by
  cases l <;> simp [mpt, Line.On]

lemma mpt_marked (l : Line) (i : Fin 13) : l.Marked (mpt l i) := by
  cases l <;> simp [mpt, Line.Marked] <;> omega

lemma mpt_inj (l : Line) {i j : Fin 13} (h : mpt l i = mpt l j) : i = j := by
  have key : (((i : ℕ) : F)) = (((j : ℕ) : F)) := by
    cases l with
    | nv a b => have := congrArg Prod.fst h; simpa [mpt] using this
    | v c => have := congrArg Prod.snd h; simpa [mpt] using this
  have := congrArg ZMod.val key
  rw [val_fin13, val_fin13] at this
  exact Fin.ext this

lemma marked_iff (l : Line) (q : Pt) : (l.On q ∧ l.Marked q) ↔ ∃ i, q = mpt l i := by
  constructor
  · rintro ⟨h1, h2⟩
    cases l with
    | nv a b =>
      simp only [Line.On] at h1
      simp only [Line.Marked] at h2
      refine ⟨⟨(q.1 - a).val, h2⟩, ?_⟩
      obtain ⟨x, y⟩ := q
      simp only [mpt, ZMod.natCast_val, ZMod.cast_id', id_eq, Prod.mk.injEq] at h1 ⊢
      constructor
      · ring
      · rw [h1]; ring
    | v c =>
      simp only [Line.On] at h1
      simp only [Line.Marked] at h2
      refine ⟨⟨q.2.val, h2⟩, ?_⟩
      obtain ⟨x, y⟩ := q
      simp only at h1
      simp [mpt, h1]
  · rintro ⟨i, rfl⟩; exact ⟨mpt_on l i, mpt_marked l i⟩

/-- Pairs `i < j` of marked-point indices. -/
abbrev Pair := {e : Fin 13 × Fin 13 // e.1 < e.2}

lemma card_pair : Fintype.card Pair = 78 := by decide

/-- `q` is one of the two points of the pair `e` on `l`. -/
def InPair (l : Line) (e : Pair) (q : Pt) : Prop := q = mpt l e.1.1 ∨ q = mpt l e.1.2

instance (l : Line) (e : Pair) : DecidablePred (InPair l e) := fun _ => by
  unfold InPair; infer_instance

lemma inPair_on {l : Line} {e : Pair} {q : Pt} (h : InPair l e q) : l.On q := by
  rcases h with rfl | rfl <;> exact mpt_on _ _

lemma pair_ne (l : Line) (e : Pair) : mpt l e.1.1 ≠ mpt l e.1.2 := fun h =>
  (ne_of_lt e.2) (mpt_inj l h)

/-! ### The poset -/

/-- The elements of `P_{79,𝔪}`. -/
inductive E
  | top
  | atom (q : Pt)
  | cc (l : Line) (e : Pair)
  | bb (l : Line)
  | bot
  deriving DecidableEq

namespace E

/-- `E ≃ 1 ⊕ F² ⊕ (Line × Pair) ⊕ Line ⊕ 1`. -/
def equivSum : E ≃ Unit ⊕ Pt ⊕ (Line × Pair) ⊕ Line ⊕ Unit where
  toFun x := match x with
    | top => Sum.inl ()
    | atom q => Sum.inr (Sum.inl q)
    | cc l e => Sum.inr (Sum.inr (Sum.inl (l, e)))
    | bb l => Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))
    | bot => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  invFun s := match s with
    | Sum.inl _ => top
    | Sum.inr (Sum.inl q) => atom q
    | Sum.inr (Sum.inr (Sum.inl (l, e))) => cc l e
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) => bb l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => bot
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with _ | q | ⟨l, e⟩ | l | _ <;> rfl

instance : Fintype E := Fintype.ofEquiv _ equivSum.symm

/-- Sums over `E` split by constructor. -/
lemma sum_eq {M : Type*} [AddCommMonoid M] (f : E → M) :
    ∑ x, f x = f top + ∑ q, f (atom q) + ∑ l, ∑ e, f (cc l e) + ∑ l, f (bb l) + f bot := by
  rw [← Fintype.sum_equiv equivSum.symm _ f (fun _ => rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, sum_singleton]
  simp [equivSum, add_assoc]

lemma card_eq : Fintype.card E = 505523 := by
  rw [Fintype.card_congr equivSum]
  simp [Fintype.card_sum, Fintype.card_prod, ZMod.card, card_line, card_pair]

/-- The order (`x ≤ y` means `x` lies below `y`). -/
def Le : E → E → Prop
  | top, top => True
  | top, atom _ => False
  | top, cc _ _ => False
  | top, bb _ => False
  | top, bot => False
  | atom _, top => True
  | atom q, atom q' => q = q'
  | atom _, cc _ _ => False
  | atom _, bb _ => False
  | atom _, bot => False
  | cc _ _, top => True
  | cc l e, atom q => InPair l e q
  | cc l e, cc l' e' => l = l' ∧ e = e'
  | cc _ _, bb _ => False
  | cc _ _, bot => False
  | bb _, top => True
  | bb l, atom q => l.On q
  | bb l, cc l' _ => l = l'
  | bb l, bb l' => l = l'
  | bb _, bot => False
  | bot, _ => True

instance : DecidableRel Le := fun x y => by
  cases x <;> cases y <;> unfold Le <;> infer_instance

instance : PartialOrder E where
  le := Le
  le_refl x := by cases x <;> simp [Le]
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;> simp only [Le, imp_self, implies_true, true_implies,
      false_implies, IsEmpty.forall_iff, forall_const] <;>
      first
      | (intro h1 h2; subst_vars; trivial)
      | (intro h1 h2; obtain ⟨rfl, rfl⟩ := h1; exact h2)
      | (intro h1 h2; subst_vars; exact inPair_on h2)
      | (intro h1 h2; obtain ⟨rfl, rfl⟩ := h2; exact h1)
      | (intro h1 h2; subst_vars; rfl)
      | (intro h1 h2; exact h1.trans h2)
      | (intro h1 h2; exact h2 ▸ h1)
      | simp_all
  le_antisymm x y := by
    cases x <;> cases y <;> simp only [Le] <;>
      first
      | (intro h1 _; subst_vars; rfl)
      | (intro h1 _; obtain ⟨rfl, rfl⟩ := h1; rfl)
      | simp_all

lemma le_def (x y : E) : x ≤ y ↔ Le x y := Iff.rfl

instance : DecidableRel (α := E) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (Le x y))

instance : OrderTop E where
  top := top
  le_top x := by cases x <;> trivial

instance : OrderBot E where
  bot := bot
  bot_le x := by cases x <;> trivial

lemma top_eq : (⊤ : E) = top := rfl

end E

namespace E

@[simp] lemma le_iff (x y : E) : x ≤ y ↔ Le x y := Iff.rfl

/-- `w` is a greatest lower bound of `x` and `y`. -/
def IsMeet (x y w : E) : Prop := ∀ z, z ≤ w ↔ z ≤ x ∧ z ≤ y

lemma isMeet_comm {x y w : E} (h : IsMeet x y w) : IsMeet y x w := fun z => (h z).trans and_comm

end E

open E

/-- The unique line through two distinct points. -/
lemma exists_line (q q' : Pt) (h : q ≠ q') :
    ∃ l : Line, l.On q ∧ l.On q' ∧ ∀ l' : Line, l'.On q → l'.On q' → l' = l := by
  obtain ⟨l, hl⟩ := Finset.card_eq_one.mp (card_lines_through_two q q' h)
  have mem : ∀ l', (l'.On q ∧ l'.On q') ↔ l' = l := by
    intro l'
    have := congrArg (l' ∈ ·) hl
    simpa using this
  exact ⟨l, ((mem l).mpr rfl).1, ((mem l).mpr rfl).2, fun l' h1 h2 => (mem l').mp ⟨h1, h2⟩⟩

lemma pair_unique {l : Line} {e e' : Pair} {q q' : Pt} (h1 : InPair l e q) (h2 : InPair l e q')
    (h3 : InPair l e' q) (h4 : InPair l e' q') (hne : q ≠ q') : e = e' := by
  obtain ⟨⟨i, j⟩, hij⟩ := e
  obtain ⟨⟨i', j'⟩, hij'⟩ := e'
  simp only [InPair] at h1 h2 h3 h4 hij hij'
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    (try exact absurd rfl hne) <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
    have e3 := mpt_inj l h3 <;> have e4 := mpt_inj l h4 <;> subst_vars <;> omega

lemma meet_atom_atom (q q' : Pt) : ∃ w, IsMeet (atom q) (atom q') w := by
  by_cases hq : q = q'
  · subst hq; exact ⟨atom q, fun z => by simp⟩
  obtain ⟨l, hl1, hl2, hu⟩ := exists_line q q' hq
  classical
  by_cases hE : ∃ e : Pair, InPair l e q ∧ InPair l e q'
  · obtain ⟨e, he1, he2⟩ := hE
    refine ⟨cc l e, fun z => ?_⟩
    cases z with
    | top => simp [Le]
    | atom r => simp only [le_iff, Le, false_iff, not_and]; rintro rfl; exact hq
    | cc l' e' =>
      simp only [le_iff, Le]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨he1, he2⟩
      · rintro ⟨h1, h2⟩
        have hl' : l' = l := hu l' (inPair_on h1) (inPair_on h2)
        subst hl'
        exact ⟨rfl, pair_unique h1 h2 he1 he2 hq⟩
    | bb l' =>
      simp only [le_iff, Le]
      constructor
      · rintro rfl; exact ⟨hl1, hl2⟩
      · rintro ⟨h1, h2⟩; exact hu l' h1 h2
    | bot => simp [Le]
  · refine ⟨bb l, fun z => ?_⟩
    cases z with
    | top => simp [Le]
    | atom r => simp only [le_iff, Le, false_iff, not_and]; rintro rfl; exact hq
    | cc l' e' =>
      simp only [le_iff, Le, false_iff, not_and]
      intro h1 h2
      have hl' : l' = l := hu l' (inPair_on h1) (inPair_on h2)
      subst hl'
      exact hE ⟨e', h1, h2⟩
    | bb l' =>
      simp only [le_iff, Le]
      constructor
      · rintro rfl; exact ⟨hl1, hl2⟩
      · rintro ⟨h1, h2⟩; exact hu l' h1 h2
    | bot => simp [Le]

lemma meet_atom_cc (q : Pt) (l : Line) (e : Pair) : ∃ w, IsMeet (atom q) (cc l e) w := by
  classical
  by_cases h1 : InPair l e q
  · refine ⟨cc l e, fun z => ?_⟩
    cases z with
    | top => simp [Le]
    | atom r => simp [Le]
    | cc l' e' =>
      simp only [le_iff, Le]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨h1, rfl, rfl⟩
      · rintro ⟨_, h⟩; exact h
    | bb l' =>
      simp only [le_iff, Le]
      constructor
      · rintro rfl; exact ⟨inPair_on h1, rfl⟩
      · rintro ⟨_, h⟩; exact h
    | bot => simp [Le]
  by_cases h2 : l.On q
  · refine ⟨bb l, fun z => ?_⟩
    cases z with
    | top => simp [Le]
    | atom r => simp [Le]
    | cc l' e' =>
      simp only [le_iff, Le, false_iff]
      rintro ⟨h3, h4⟩; obtain ⟨rfl, rfl⟩ := h4; exact h1 h3
    | bb l' =>
      simp only [le_iff, Le]
      constructor
      · rintro rfl; exact ⟨h2, rfl⟩
      · rintro ⟨_, h⟩; exact h
    | bot => simp [Le]
  · refine ⟨bot, fun z => ?_⟩
    cases z with
    | top => simp [Le]
    | atom r => simp [Le]
    | cc l' e' =>
      simp only [le_iff, Le, false_iff]
      rintro ⟨h3, h4⟩; obtain ⟨rfl, rfl⟩ := h4; exact h1 h3
    | bb l' =>
      simp only [le_iff, Le, false_iff, not_and]
      rintro h rfl; exact h2 h
    | bot => simp [Le]

lemma meet_atom_bb (q : Pt) (l : Line) : ∃ w, IsMeet (atom q) (bb l) w := by
  classical
  by_cases h2 : l.On q
  · refine ⟨bb l, fun z => ?_⟩
    cases z with
    | top => simp [Le]
    | atom r => simp [Le]
    | cc l' e' => simp [Le]
    | bb l' =>
      simp only [le_iff, Le]
      constructor
      · rintro rfl; exact ⟨h2, rfl⟩
      · rintro ⟨_, h⟩; exact h
    | bot => simp [Le]
  · refine ⟨bot, fun z => ?_⟩
    cases z with
    | top => simp [Le]
    | atom r => simp [Le]
    | cc l' e' => simp [Le]
    | bb l' =>
      simp only [le_iff, Le, false_iff, not_and]
      rintro h rfl; exact h2 h
    | bot => simp [Le]

lemma meet_cc_cc (l : Line) (e : Pair) (l' : Line) (e' : Pair) : ∃ w, IsMeet (cc l e) (cc l' e') w := by
  classical
  by_cases h : l = l' ∧ e = e'
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨cc l e, fun z => by simp⟩
  by_cases h' : l = l'
  · subst h'
    refine ⟨bb l, fun z => ?_⟩
    cases z with
    | top => simp [Le]
    | atom r => simp [Le]
    | cc l'' e'' =>
      simp only [le_iff, Le, false_iff]
      rintro ⟨h3, h4⟩; exact h ⟨rfl, h3.2.symm.trans h4.2⟩
    | bb l'' => simp [Le]
    | bot => simp [Le]
  · refine ⟨bot, fun z => ?_⟩
    cases z with
    | top => simp [Le]
    | atom r => simp [Le]
    | cc l'' e'' =>
      simp only [le_iff, Le, false_iff]
      rintro ⟨h3, h4⟩; exact h' (h3.1.symm.trans h4.1)
    | bb l'' =>
      simp only [le_iff, Le, false_iff, not_and]
      rintro rfl rfl; exact h' rfl
    | bot => simp [Le]

lemma meet_cc_bb (l : Line) (e : Pair) (l' : Line) : ∃ w, IsMeet (cc l e) (bb l') w := by
  classical
  by_cases h' : l = l'
  · subst h'
    refine ⟨bb l, fun z => ?_⟩
    cases z with
    | top => simp [Le]
    | atom r => simp [Le]
    | cc l'' e'' => simp [Le]
    | bb l'' => simp [Le]
    | bot => simp [Le]
  · refine ⟨bot, fun z => ?_⟩
    cases z with
    | top => simp [Le]
    | atom r => simp [Le]
    | cc l'' e'' => simp [Le]
    | bb l'' =>
      simp only [le_iff, Le, false_iff, not_and]
      rintro rfl rfl; exact h' rfl
    | bot => simp [Le]

lemma meet_bb_bb (l l' : Line) : ∃ w, IsMeet (bb l) (bb l') w := by
  classical
  by_cases h' : l = l'
  · subst h'; exact ⟨bb l, fun z => by simp⟩
  · refine ⟨bot, fun z => ?_⟩
    cases z with
    | top => simp [Le]
    | atom r => simp [Le]
    | cc l'' e'' => simp [Le]
    | bb l'' =>
      simp only [le_iff, Le, false_iff, not_and]
      rintro rfl rfl; exact h' rfl
    | bot => simp [Le]

lemma meet_top (x : E) : ∃ w, IsMeet top x w := ⟨x, fun z => by
  constructor
  · intro h; exact ⟨le_top, h⟩
  · exact fun h => h.2⟩

lemma meet_bot (x : E) : ∃ w, IsMeet bot x w := ⟨bot, fun z => by
  constructor
  · intro h; exact ⟨h, (le_antisymm h bot_le) ▸ bot_le⟩
  · exact fun h => h.1⟩

lemma exists_meet : ∀ x y : E, ∃ w, IsMeet x y w
  | top, y => meet_top y
  | x, top => let ⟨w, h⟩ := meet_top x; ⟨w, isMeet_comm h⟩
  | bot, y => meet_bot y
  | x, bot => let ⟨w, h⟩ := meet_bot x; ⟨w, isMeet_comm h⟩
  | atom q, atom q' => meet_atom_atom q q'
  | atom q, cc l e => meet_atom_cc q l e
  | cc l e, atom q => let ⟨w, h⟩ := meet_atom_cc q l e; ⟨w, isMeet_comm h⟩
  | atom q, bb l => meet_atom_bb q l
  | bb l, atom q => let ⟨w, h⟩ := meet_atom_bb q l; ⟨w, isMeet_comm h⟩
  | cc l e, cc l' e' => meet_cc_cc l e l' e'
  | cc l e, bb l' => meet_cc_bb l e l'
  | bb l', cc l e => let ⟨w, h⟩ := meet_cc_bb l e l'; ⟨w, isMeet_comm h⟩
  | bb l, bb l' => meet_bb_bb l l'

/-- A chosen greatest lower bound. -/
noncomputable def meet (x y : E) : E := Classical.choose (exists_meet x y)

lemma meet_spec (x y : E) : IsMeet x y (meet x y) := Classical.choose_spec (exists_meet x y)

noncomputable instance : SemilatticeInf E where
  inf := meet
  inf_le_left x y := ((meet_spec x y (meet x y)).mp le_rfl).1
  inf_le_right x y := ((meet_spec x y (meet x y)).mp le_rfl).2
  le_inf x y z h1 h2 := (meet_spec y z x).mpr ⟨h1, h2⟩

/-- Upper bounds of `x` and `y`. -/
def upper (x y : E) : Finset E := univ.filter (fun u => x ≤ u ∧ y ≤ u)

lemma mem_upper {x y u : E} : u ∈ upper x y ↔ x ≤ u ∧ y ≤ u := by
  unfold upper
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- The join. -/
noncomputable def join (x y : E) : E := (upper x y).inf id

lemma le_join_left (x y : E) : x ≤ join x y := Finset.le_inf (fun _ hu => (mem_upper.mp hu).1)
lemma le_join_right (x y : E) : y ≤ join x y := Finset.le_inf (fun _ hu => (mem_upper.mp hu).2)
lemma join_le {x y z : E} (h1 : x ≤ z) (h2 : y ≤ z) : join x y ≤ z :=
  Finset.inf_le (f := id) (mem_upper.mpr ⟨h1, h2⟩)

/-- `P_{79,𝔪}` is a lattice: binary meets exist (`exists_meet`), and the join of `x, y` is the meet of
the set of their upper bounds (nonempty, since it contains `⊤`). -/
noncomputable instance : Lattice E where
  sup := join
  le_sup_left := le_join_left
  le_sup_right := le_join_right
  sup_le _ _ _ := join_le

noncomputable instance : BoundedOrder E where
  top := top
  le_top x := by cases x <;> trivial
  bot := bot
  bot_le x := by cases x <;> trivial

/-! ### Möbius values -/

lemma top_ne_atom (q : Pt) : (atom q : E) ≠ ⊤ := by simp [E.top_eq]

lemma card_points_on (l : Line) : (univ.filter (fun q : Pt => l.On q)).card = 79 := by
  cases l with
  | nv a b =>
    have : univ.filter (fun q : Pt => (Line.nv a b).On q) = univ.image (fun x : F => (x, a * x + b)) := by
      ext ⟨x, y⟩; simp [eq_comm]
    rw [this, card_image_of_injective _ (fun x x' h => by simpa using congrArg Prod.fst h)]
    simp [ZMod.card]
  | v c =>
    have : univ.filter (fun q : Pt => (Line.v c).On q) = univ.image (fun y : F => (c, y)) := by
      ext ⟨x, y⟩; simp [eq_comm]
    rw [this, card_image_of_injective _ (fun y y' h => by simpa using congrArg Prod.snd h)]
    simp [ZMod.card]

lemma sum_inPair {M : Type*} [AddCommMonoid M] (l : Line) (e : Pair) (f : Pt → M) :
    ∑ r, (if InPair l e r then f r else 0) = f (mpt l e.1.1) + f (mpt l e.1.2) := by
  rw [← Finset.sum_filter]
  have : univ.filter (InPair l e) = {mpt l e.1.1, mpt l e.1.2} := by
    ext r; simp [InPair]
  rw [this, Finset.sum_pair (pair_ne l e)]

lemma mobius_top : mobius (top : E) = 1 := by
  rw [mobius_eq]; simp [E.top_eq]

lemma mobius_atom (q : Pt) : mobius (atom q : E) = -1 := by
  rw [mobius_eq, if_neg (top_ne_atom q), Finset.sum_filter, E.sum_eq]
  simp [Le, mobius_top]

lemma mobius_cc (l : Line) (e : Pair) : mobius (cc l e : E) = 1 := by
  rw [mobius_eq, if_neg (by simp [E.top_eq]), Finset.sum_filter, E.sum_eq]
  have h : ∀ r, (if (cc l e : E) ≤ atom r ∧ cc l e ≠ atom r then mobius (atom r : E) else 0) =
      if InPair l e r then (-1 : ℤ) else 0 := by
    intro r; simp [Le, mobius_atom]
  simp only [h, sum_inPair]
  simp [Le, mobius_top]
  apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
  rw [if_neg]; tauto

lemma mobius_bb (l : Line) : mobius (bb l : E) = 0 := by
  rw [mobius_eq, if_neg (by simp [E.top_eq]), Finset.sum_filter, E.sum_eq]
  have h1 : ∀ r, (if (bb l : E) ≤ atom r ∧ bb l ≠ atom r then mobius (atom r : E) else 0) =
      if l.On r then (-1 : ℤ) else 0 := by
    intro r; simp [Le, mobius_atom]
  have h2 : ∀ l' e, (if (bb l : E) ≤ cc l' e ∧ bb l ≠ cc l' e then mobius (cc l' e : E) else 0) =
      if l = l' then (1 : ℤ) else 0 := by
    intro l' e; simp [Le, mobius_cc]
  simp only [h1, h2]
  rw [← Finset.sum_filter, Finset.sum_const, card_points_on]
  simp only [Finset.sum_const, Finset.card_univ, card_pair]
  simp [Le, mobius_top]

/-! ### The blocking gadget at `bb l` (Wilhelm, Lemma 5.1, for this lattice) -/

namespace DATree

variable (D : DATree E)

lemma net_atom (q : Pt) : D.net (atom q) = D.cnt top + D.cnt (atom q) := by
  simp only [net, Finset.sum_filter, E.sum_eq]
  simp [Le]

lemma net_cc (l : Line) (e : Pair) :
    D.net (cc l e) = D.cnt top + (D.cnt (atom (mpt l e.1.1)) + D.cnt (atom (mpt l e.1.2))) +
      D.cnt (cc l e) := by
  simp only [net, Finset.sum_filter, E.sum_eq]
  have h : ∀ r, (if (cc l e : E) ≤ atom r then D.cnt (atom r) else 0) =
      if InPair l e r then D.cnt (atom r) else 0 := by intro r; rfl
  simp only [h, sum_inPair]
  simp [Le]
  rw [Fintype.sum_eq_single l (fun x hx => Finset.sum_eq_zero (fun y _ => if_neg (fun h => hx h.1.symm))),
    Fintype.sum_eq_single e (fun y hy => if_neg (fun h => hy h.2.symm))]
  simp

lemma net_bb (l : Line) :
    D.net (bb l) = D.cnt top + ∑ r, (if l.On r then D.cnt (atom r) else 0) +
      ∑ e, D.cnt (cc l e) + D.cnt (bb l) := by
  simp only [net, Finset.sum_filter, E.sum_eq]
  have h1 : ∀ r, (if (bb l : E) ≤ atom r then D.cnt (atom r) else 0) =
      if l.On r then D.cnt (atom r) else 0 := by intro r; rfl
  have h2 : ∀ l' e, (if (bb l : E) ≤ cc l' e then D.cnt (cc l' e) else 0) =
      if l = l' then D.cnt (cc l' e) else 0 := by intro l' e; rfl
  have h3 : ∀ l', (if (bb l : E) ≤ bb l' then D.cnt (bb l') else 0) =
      if l = l' then D.cnt (bb l') else 0 := by intro l'; rfl
  simp only [h1, h2, h3, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp [Le]

/-- Lemma 5.1 for `P_{79,𝔪}`: if a node's state contains no point marked for `l`, it contains at most one
point of `l`. -/
lemma gadget (hD : D.Valid) (l : Line) (hM : ∀ i, (atom (mpt l i) : E) ∉ D.state) :
    (univ.filter (fun r => l.On r ∧ (atom r : E) ∈ D.state)).card ≤ 1 := by
  have hT : D.cnt top = 0 := cnt_eq_zero _ (Or.inl rfl) D hD
  have hB : D.cnt (bb l) = 0 := cnt_eq_zero _ (Or.inr (mobius_bb l)) D hD
  have hA : ∀ r, D.cnt (atom r) = if (atom r : E) ∈ D.state then 1 else 0 := by
    intro r; have := net_eq (atom r) D hD; rw [net_atom, hT, zero_add] at this; exact this
  have hC : ∀ e, D.cnt (cc l e) = if (cc l e : E) ∈ D.state then 1 else 0 := by
    intro e
    have := net_eq (cc l e) D hD
    rw [net_cc, hT, hA, hA, if_neg (hM _), if_neg (hM _)] at this
    simpa using this
  have hBB := net_eq (bb l) D hD
  rw [net_bb, hT, hB] at hBB
  simp only [hA, hC] at hBB
  have hsum : ∑ r, (if l.On r then (if (atom r : E) ∈ D.state then (1 : ℤ) else 0) else 0) =
      ((univ.filter (fun r => l.On r ∧ (atom r : E) ∈ D.state)).card : ℤ) := by
    rw [Finset.card_filter]; push_cast
    apply Finset.sum_congr rfl; intro r _
    by_cases h1 : l.On r <;> by_cases h2 : (atom r : E) ∈ D.state <;> simp [h1, h2]
  have hnn : (0 : ℤ) ≤ ∑ e, (if (cc l e : E) ∈ D.state then (1 : ℤ) else 0) :=
    Finset.sum_nonneg (fun e _ => by split_ifs <;> norm_num)
  have hle : (if (bb l : E) ∈ D.state then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have : ((univ.filter (fun r => l.On r ∧ (atom r : E) ∈ D.state)).card : ℤ) ≤ 1 := by
    rw [← hsum]; linarith
  exact_mod_cast this

end DATree

/-! ### From da-trees on `P_{79,𝔪}` to plane da-trees (Wilhelm, Lemma 6.1) -/

/-- Keep the shape; a leaf `atom q` becomes the point `q`, every other leaf becomes `∅`. -/
def toP : DATree E → PTree
  | .leaf none => .leaf none
  | .leaf (some (atom q)) => .leaf (some q)
  | .leaf (some top) => .leaf none
  | .leaf (some (cc _ _)) => .leaf none
  | .leaf (some (bb _)) => .leaf none
  | .leaf (some bot) => .leaf none
  | .plus l r => .plus (toP l) (toP r)
  | .minus l r => .minus (toP l) (toP r)

/-- The points whose level-1 element lies in `X`. -/
def atomsOf (X : Finset E) : Finset Pt := univ.filter (fun q => (atom q : E) ∈ X)

lemma state_toP : ∀ D : DATree E, D.Valid → (toP D).state = atomsOf D.state
  | .leaf none, _ => by simp [toP, PTree.state, DATree.state, atomsOf]
  | .leaf (some (atom q)), _ => by
      ext r; simp [toP, PTree.state, DATree.state, atomsOf, S, Le, eq_comm]
  | .leaf (some top), ⟨h, _⟩ => absurd rfl h
  | .leaf (some (cc _ _)), _ => by
      ext r; simp [toP, PTree.state, DATree.state, atomsOf, S, Le]
  | .leaf (some (bb _)), _ => by
      ext r; simp [toP, PTree.state, DATree.state, atomsOf, S, Le]
  | .leaf (some bot), _ => by
      ext r; simp [toP, PTree.state, DATree.state, atomsOf, S, Le]
  | .plus l r, ⟨hl, hr, _⟩ => by
      simp only [toP, PTree.state, DATree.state, state_toP l hl, state_toP r hr]
      ext q; simp [atomsOf]
  | .minus l r, ⟨hl, hr, _⟩ => by
      simp only [toP, PTree.state, DATree.state, state_toP l hl, state_toP r hr]
      ext q; simp [atomsOf]

lemma valid_toP : ∀ D : DATree E, D.Valid → (toP D).Valid
  | .leaf none, _ => trivial
  | .leaf (some (atom _)), _ => trivial
  | .leaf (some top), _ => trivial
  | .leaf (some (cc _ _)), _ => trivial
  | .leaf (some (bb _)), _ => trivial
  | .leaf (some bot), _ => trivial
  | .plus l r, ⟨hl, hr, hd⟩ => by
      refine ⟨valid_toP l hl, valid_toP r hr, ?_⟩
      rw [state_toP l hl, state_toP r hr]
      exact Finset.disjoint_filter_filter' _ _ (by
        intro p h1 h2 q hq
        exact Finset.disjoint_left.mp hd (h1 q hq) (h2 q hq))
  | .minus l r, ⟨hl, hr, hs⟩ => by
      refine ⟨valid_toP l hl, valid_toP r hr, ?_⟩
      rw [state_toP l hl, state_toP r hr]
      intro q hq; simp only [atomsOf, mem_filter, mem_univ, true_and] at hq ⊢; exact hs hq

lemma admissible_atomsOf (D : DATree E) (hD : D.Valid) : Admissible (atomsOf D.state) := by
  intro l hl
  by_contra hno
  push Not at hno
  have hM : ∀ i, (atom (mpt l i) : E) ∉ D.state := by
    intro i hi
    exact hno (mpt l i) (by simp [atomsOf, hi]) (mpt_on l i) (mpt_marked l i)
  have h1 := DATree.gadget D hD l hM
  have h2 : trace (atomsOf D.state) l = univ.filter (fun r => l.On r ∧ (atom r : E) ∈ D.state) := by
    ext r; simp [trace, atomsOf, and_comm]
  rw [h2] at hl
  omega

lemma allAdm_toP : ∀ D : DATree E, D.Valid → (toP D).AllAdm
  | .leaf none, h => by
      show Admissible (toP (.leaf none)).state; rw [state_toP _ h]; exact admissible_atomsOf _ h
  | .leaf (some (atom q)), h => by
      show Admissible (toP (.leaf (some (atom q)))).state
      rw [state_toP _ h]; exact admissible_atomsOf _ h
  | .leaf (some top), h => absurd rfl h.1
  | .leaf (some (cc l e)), h => by
      show Admissible (toP (.leaf (some (cc l e)))).state
      rw [state_toP _ h]; exact admissible_atomsOf _ h
  | .leaf (some (bb l)), h => by
      show Admissible (toP (.leaf (some (bb l)))).state
      rw [state_toP _ h]; exact admissible_atomsOf _ h
  | .leaf (some bot), h => by
      show Admissible (toP (.leaf (some bot))).state
      rw [state_toP _ h]; exact admissible_atomsOf _ h
  | .plus l r, h => by
      refine ⟨?_, allAdm_toP l h.1, allAdm_toP r h.2.1⟩
      have := state_toP (.plus l r) h
      simp only [toP] at this; rw [this]; exact admissible_atomsOf _ h
  | .minus l r, h => by
      refine ⟨?_, allAdm_toP l h.1, allAdm_toP r h.2.1⟩
      have := state_toP (.minus l r) h
      simp only [toP] at this; rw [this]; exact admissible_atomsOf _ h

/-- `P_{79,𝔪}` admits no winning da-tree. -/
theorem no_winning_da_tree (D : DATree E) : ¬ D.Winning := by
  rintro ⟨hv, hroot⟩
  refine no_winning_plane_tree (toP D) ⟨valid_toP D hv, allAdm_toP D hv, ?_⟩
  rw [state_toP D hv, hroot]
  ext q; simp [atomsOf, E.top_eq]

/-- **The Non-Cancelling Intersections conjecture is false**, witnessed by the explicit 505,523-element lattice
`P_{79,𝔪}`. -/
theorem not_NCIConjecture : ¬ NCIConjecture := fun h => by
  obtain ⟨D, hD⟩ := h E
  exact no_winning_da_tree D hD

/-- In particular the left-linear version (winning toggle sequences) fails too. -/
theorem not_NCIConjectureLeftLinear : ¬ NCIConjectureLeftLinear := fun h => by
  obtain ⟨D, hD, _⟩ := h E
  exact no_winning_da_tree D hD

end Lab.NCI
