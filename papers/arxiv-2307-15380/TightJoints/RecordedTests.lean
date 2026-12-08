import TightJoints.Timestamp
import Mathlib.Order.Interval.Finset.Fin

namespace TightJoints
open Kakeya KKEntropy.Joints Finset
open scoped Classical
noncomputable section
variable {P : Type*} [Fintype P]

theorem scoreCut_le (n : ℕ) (w : P→ℝ) (τ : ℝ) : scoreCut n w τ≤(n+1)*Fintype.card P := by
  have h := card_le_card (filter_subset (fun a : Event P n => priority n (w a.1) a.2.val≤τ) univ)
  simpa [scoreCut,Nat.mul_comm] using h

theorem visits_cut_exact (n : ℕ) (w : P→ℝ) (o : P→ℕ) (τ : ℝ) (q : P)
    (positive : 0<w q) (nonpos : τ≤0) :
    visits n w o (scoreCut n w τ) q =
      if 0≤(n:ℝ)+τ*w q then ⌊(n:ℝ)+τ*w q⌋₊+1 else 0 := by
  rw [visits_at_scoreCut]
  let x := (n:ℝ)+τ*w q
  have cut (s : Fin (n+1)) : priority n (w q) s.val≤τ ↔ (s.val:ℝ)≤x := by
    rw [priority,div_le_iff₀ positive]
    dsimp [x]; constructor <;> intro h <;> linarith
  by_cases pos : 0≤x
  · rw [if_pos pos]
    have bound : ⌊x⌋₊≤n := by
      have h : (⌊x⌋₊:ℝ)≤n := (Nat.floor_le pos).trans (by dsimp [x]; linarith [mul_nonpos_of_nonpos_of_nonneg nonpos positive.le])
      exact_mod_cast h
    let a : Fin (n+1) := ⟨⌊x⌋₊,by omega⟩
    have eq : univ.filter (fun s : Fin (n+1) => priority n (w q) s.val≤τ)=Iic a := by
      ext s
      simp only [mem_filter,mem_univ,true_and,cut,mem_Iic]
      exact (Nat.le_floor_iff pos).symm
    rw [eq,Fin.card_Iic]
  · rw [if_neg pos]
    apply card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)
    intro s _
    exact fun hs => pos ((Nat.cast_nonneg s.val).trans ((cut s).mp hs))

/-- Recording tied visits can only increase the count of strictly earlier scores. -/
theorem previous_le_recorded {n : ℕ} {w : P→ℝ} (positive : ∀ p, 0<w p)
    (o : P→ℕ) (a : Event P n) (q : P) :
    previous n (w q) (priority n (w a.1) a.2.val)≤visits n w o (stage w o a) q := by
  let τ := priority n (w a.1) a.2.val
  have nonpos : τ≤0 := div_nonpos_of_nonpos_of_nonneg (by
    apply sub_nonpos.mpr
    exact_mod_cast (show a.2.val≤n by omega)) (positive _).le
  let m : Fin (n+1) := ⟨previous n (w q) τ,by have := previous_le (positive q).le nonpos (n := n); omega⟩
  rw [visits_before]
  change m.val≤_
  rw [←Fin.card_Iio m]
  apply card_le_card
  intro s hs
  have order : s<m := mem_Iio.mp hs
  exact mem_filter.mpr ⟨mem_univ _,Or.inl ((lt_previous (positive q)).mp order)⟩

variable {K L : Type*} [Field K] [Fintype L] {d : ℕ}

/-- The paper's actual tests, recording the visits before the event and stopping
after precisely t stages. Exponents outside the degree bound have no timestamp. -/
def recordedTests (C : Configuration K P L d) (n : ℕ) (w : P→ℝ) (o : P→ℕ)
    (p : P) (t : ℕ) : Finset (Exponent d) :=
  (boundedExponents d n).filter fun a => ∃ r : Fin (n+1), r.val=a.degree ∧ stage w o (p,r)<t ∧
    ∀ i, (∑ q∈C.linePoints (C.pick p i),visits n w o (stage w o (p,r)) q) ≤
      n+((C.linePoints (C.pick p i)).card-1)*(a.degree-a i)

omit [Fintype L] in
theorem recorded_subset (C : Configuration K P L d) (n : ℕ) (w : P→ℝ) (positive : ∀ p, 0<w p)
    (o : P→ℕ) (p : P) (t : ℕ) : recordedTests C n w o p t⊆C.tests n w p := by
  intro a ha
  obtain ⟨degree,r,hr,_,lines⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨degree,fun i => le_trans (sum_le_sum fun q _ => ?_) (lines i)⟩
  simpa only [hr] using previous_le_recorded positive o (p,r) q

end
end TightJoints
