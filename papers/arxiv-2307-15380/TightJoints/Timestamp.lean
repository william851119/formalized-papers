import KKEntropy.Joints.Priority
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.Prod

namespace TightJoints
open Finset KKEntropy.Joints
open scoped Classical
noncomputable section
variable {P : Type*} [Fintype P]

abbrev Event (P : Type*) (n : ℕ) := P × Fin (n+1)

def eventKey {n : ℕ} (w : P→ℝ) (order : P→ℕ) (a : Event P n) : ℝ ×ₗ ℕ :=
  toLex (priority n (w a.1) a.2.val,order a.1)

private def prior {n : ℕ} (w : P→ℝ) (order : P→ℕ) (a : Event P n) : Finset (Event P n) :=
  univ.filter (fun b => eventKey w order b<eventKey w order a)

/-- Stages are indexed from zero. Stage s has exactly s earlier visits. -/
def stage {n : ℕ} (w : P→ℝ) (order : P→ℕ) (a : Event P n) := (prior w order a).card

theorem stage_lt_iff {n : ℕ} (w : P→ℝ) (order : P→ℕ) (a b : Event P n) :
    stage w order a<stage w order b ↔ eventKey w order a<eventKey w order b := by
  have strict {a b : Event P n} (h : eventKey w order a<eventKey w order b) :
      stage w order a<stage w order b := by
    apply card_lt_card
    apply ssubset_iff_subset_ne.mpr
    refine ⟨fun c hc => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hc).2).trans h⟩,?_⟩
    intro eq
    have ha : a∈prior w order b := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [←eq] at ha
    exact lt_irrefl _ (mem_filter.mp ha).2
  refine ⟨fun h => ?_,strict⟩
  rcases lt_trichotomy (eventKey w order a) (eventKey w order b) with ab|eq|ba
  · exact ab
  · have e : prior w order a=prior w order b := by simp only [prior,eq]
    exact (h.ne (congrArg card e)).elim
  · exact (h.not_gt (strict ba)).elim

omit [Fintype P] in
private theorem key_injective {n : ℕ} {w : P→ℝ} (hw : ∀ p, 0<w p) {o : P→ℕ}
    (ho : Function.Injective o) : Function.Injective (eventKey (n := n) w o) := by
  rintro ⟨p,a⟩ ⟨q,b⟩ eq
  have data := congrArg ofLex eq
  have pts := ho (congrArg Prod.snd data)
  change p=q at pts
  subst q
  have sc := congrArg Prod.fst data
  change ((a.val:ℝ)-n)/(w p)=((b.val:ℝ)-n)/(w p) at sc
  have er := (div_left_inj' (hw p).ne').mp sc
  exact Prod.ext rfl (Fin.ext (by exact_mod_cast (show (a.val:ℝ)=b.val by linarith)))

/-- The weighted priority ranking is a genuine timestamp in Definition 3.4. -/
def timestamp {n : ℕ} {w : P→ℝ} {o : P→ℕ} (hw : ∀ p, 0<w p) (ho : Function.Injective o) :
    Event P n ≃ Fin (Fintype.card (Event P n)) := by
  let f (a : Event P n) : Fin (Fintype.card (Event P n)) := ⟨stage w o a,by
    change (prior w o a).card<Fintype.card _
    rw [←card_univ]
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,?_⟩)
    intro eq
    have h : a∈prior w o a := eq ▸ mem_univ a
    exact lt_irrefl _ (mem_filter.mp h).2⟩
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  refine ⟨fun a b h => key_injective hw ho (le_antisymm ?_ ?_),by simp⟩
  all_goals apply le_of_not_gt; intro rev
  · exact ((stage_lt_iff ..).mpr rev).ne (congrArg Fin.val h).symm
  · exact ((stage_lt_iff ..).mpr rev).ne (congrArg Fin.val h)

theorem stage_increasing {n : ℕ} {w : P→ℝ} (hw : ∀ p, 0<w p) (o : P→ℕ) (p : P) :
    StrictMono (fun r : Fin (n+1) => stage w o (p,r)) := by
  intro a b ab
  apply (stage_lt_iff ..).mpr
  apply Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_)
  change ((a.val:ℝ)-n)/w p<((b.val:ℝ)-n)/w p
  exact div_lt_div_of_pos_right (sub_lt_sub_right (Nat.cast_lt.mpr ab) _) (hw p)

def visits (n : ℕ) (w : P→ℝ) (o : P→ℕ) (t : ℕ) (q : P) :=
  ((univ : Finset (Fin (n+1))).filter fun s => stage w o (q,s)<t).card

theorem visits_before {n : ℕ} (w : P→ℝ) (o : P→ℕ) (a : Event P n) (q : P) :
    visits n w o (stage w o a) q =
      ((univ : Finset (Fin (n+1))).filter fun s =>
        priority n (w q) s.val < priority n (w a.1) a.2.val ∨
        priority n (w q) s.val = priority n (w a.1) a.2.val ∧ o q<o a.1).card := by
  simp only [visits,stage_lt_iff,eventKey,Prod.Lex.toLex_lt_toLex]

def scoreCut (n : ℕ) (w : P→ℝ) (τ : ℝ) :=
  ((univ : Finset (Event P n)).filter fun a => priority n (w a.1) a.2.val≤τ).card

theorem visited_at_cut {n : ℕ} (w : P→ℝ) (o : P→ℕ) (τ : ℝ) (a : Event P n) :
    stage w o a<scoreCut n w τ ↔ priority n (w a.1) a.2.val≤τ := by
  let A := (univ : Finset (Event P n)).filter fun b => priority n (w b.1) b.2.val≤τ
  by_cases h : priority n (w a.1) a.2.val≤τ
  · refine iff_of_true ?_ h
    apply card_lt_card
    apply ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro b hb
      obtain strict|⟨eq,_⟩ := Prod.Lex.toLex_lt_toLex.mp (mem_filter.mp hb).2
      exact mem_filter.mpr ⟨mem_univ _,strict.le.trans h⟩
      exact mem_filter.mpr ⟨mem_univ _,eq.trans_le h⟩
    · intro eq
      have ha : a∈A := mem_filter.mpr ⟨mem_univ _,h⟩
      change prior w o a=A at eq
      rw [←eq] at ha
      exact lt_irrefl _ (mem_filter.mp ha).2
  · refine iff_of_false (not_lt_of_ge (card_le_card ?_)) h
    intro b hb
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    apply Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_)
    exact lt_of_le_of_lt (mem_filter.mp hb).2 (lt_of_not_ge h)

theorem visits_at_scoreCut (n : ℕ) (w : P→ℝ) (o : P→ℕ) (τ : ℝ) (q : P) :
    visits n w o (scoreCut n w τ) q=((univ : Finset (Fin (n+1))).filter
      fun s => priority n (w q) s.val≤τ).card := by simp only [visits,visited_at_cut]

end
end TightJoints
