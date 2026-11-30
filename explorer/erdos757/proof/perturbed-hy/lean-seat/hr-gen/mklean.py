import json
W=json.load(open('W.json'))
def fs(t): return "{" + ", ".join(str(i) for i in t) + "}" if t else "∅"
out=[]
out.append("""import Lab.HYd.LocalDel

/-! Claim 4.6 failing sub-case: the local check holds in every configuration
(enumerated here by `decide`; witnesses `(Q, X₀)` per configuration family). -/

namespace OpenProblemsLab.HYd

/-- `Fin 7 ↪ Fin 11`. -/
def emb11 : Fin 7 → Fin 11 := Fin.castLE (by norm_num)

/-- The other non-centre line. -/
def Mp (k : Fin 5) : Finset (Fin 7) := if k = 3 then F7L 4 else F7L 3

/-- Local edges: lines `j ≠ l`, `{x, v₁, v₂} = {7, 8, 9}`, `e₁ = {8} ∪ A₁`, `e₂ = {9} ∪ A₂`. -/
def hrL {n : ℕ} (emb : Fin 7 → Fin n) (a b c : Fin n) (l : Fin 5) (A₁ A₂ : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  ((Finset.univ.erase l).image (fun j => (F7L j).image emb)) ∪ {{a, b, c}, insert b A₁, insert c A₂}

/-- Valid configurations, `|S| = 3` (labels `Fin 10`). -/
def HrValid10 (k l : Fin 5) (A₁ A₂ pos : Finset (Fin 10)) : Prop :=
  (F7L l).image emb7 ⊆ A₁ ∪ A₂ ∧ (A₁ ∩ A₂).card ≤ 1 ∧ l ≠ k ∧ pos ⊆ (Mp k).image emb7 ∧
    (pos ∩ (Mp k).image emb7).Nonempty

instance (k l : Fin 5) (A₁ A₂ pos : Finset (Fin 10)) : Decidable (HrValid10 k l A₁ A₂ pos) := by
  unfold HrValid10; infer_instance

/-- Valid configurations, `|S| = 4` (labels `Fin 11`, `z = 10`). -/
def HrValid11 (k l : Fin 5) (A₁ A₂ pos : Finset (Fin 11)) : Prop :=
  (F7L l).image emb11 ⊆ A₁ ∪ A₂ ∧ (A₁ ∩ A₂).card ≤ 1 ∧ (10 : Fin 11) ∈ A₁ ∪ A₂ ∧
    pos ⊆ insert 10 ((Mp k).image emb11) ∧ (pos ∩ (Mp k).image emb11).Nonempty

instance (k l : Fin 5) (A₁ A₂ pos : Finset (Fin 11)) : Decidable (HrValid11 k l A₁ A₂ pos) := by
  unfold HrValid11; infer_instance
""")
for key,ws in W.items():
    k,l,n=eval(key)
    emb = "emb7" if n==10 else "emb11"
    T = f"Fin {n}"
    pool = f"(F7L {l}).image {emb}" if n==10 else f"insert 10 ((F7L {l}).image {emb})"
    outset = f"(Mp {k}).image {emb}" if n==10 else f"insert 10 ((Mp {k}).image {emb})"
    wl = "[" + ", ".join(f"(({fs(Q)} : Finset ({T})), ({fs(X)} : Finset ({T})))" for Q,X in ws) + "]"
    out.append(f"""
lemma hr_check_{k}_{l}_{n} : ∀ A₁ ∈ ({pool}).powersetCard 2, ∀ A₂ ∈ ({pool}).powersetCard 2,
    ∀ pos ∈ ({outset}).powerset, HrValid{n} {k} {l} A₁ A₂ pos →
      ∃ w ∈ ({wl} : List (Finset ({T}) × Finset ({T}))),
        LocalCheck (hrL {emb} 7 8 9 {l} A₁ A₂) pos pos w.1 w.2 := by
  decide +kernel
""")
out.append("\nend OpenProblemsLab.HYd\n")
open('HrTable.lean','w').write("".join(out))
