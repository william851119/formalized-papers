import TightJoints.ClippedVisits
import KKEntropy.Joints.Normalized

namespace TightJoints.Lines
open Finset KKEntropy.Joints Kakeya
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] {d : ℕ} (C : Configuration K P L d)

/-- Signed lower bound at q immediately before the visit of order k at p. -/
def signedOrder (n : ℕ) (z : P → ℝ) (p : P) (k : ℕ) (q : P) : ℝ :=
  n + priority n (z p) k * z q

/-- The cutoff and the derivative orders use the original priority timestamp. -/
def signedTests (n : ℕ) (z : P → ℝ) (o : P → ℕ) (p : P) (t : ℕ) : Finset (Exponent d) :=
  (boundedExponents d n).filter fun a => a.degree < visits n z o t p ∧ ∀ i,
    (∑ q ∈ C.linePoints (C.pick p i), signedOrder n z p a.degree q) ≤
      n + (C.lineWeight (C.pick p i) : ℝ) * ((a.degree : ℝ) - a i)

/-- Every test used by the original vanishing argument remains present. -/
theorem recorded_subset_signed (n : ℕ) (z : P → ℝ) (positive : ∀ p, 0 < z p)
    (o : P → ℕ) (p : P) (t : ℕ) : recordedTests C n z o p t ⊆ signedTests C n z o p t := by
  intro a ha
  obtain ⟨deg,k,hk,stage_before,lines⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨deg,hk ▸ (retained_iff positive o p k t).mp stage_before,fun i => ?_⟩
  have term : a i ≤ a.degree := by
    rw [Finsupp.degree_eq_sum]
    exact single_le_sum (fun j _ => Nat.zero_le (a j)) (mem_univ i)
  calc
    _ ≤ ∑ q ∈ C.linePoints (C.pick p i), (visits n z o (stage z o (p,k)) q : ℝ) := by
      apply sum_le_sum
      intro q _
      rw [← hk]
      exact (le_max_right _ _).trans (recorded_clipped positive o (p,k) q).1
    _ ≤ _ := by
      rw [← Nat.cast_sub term]
      exact_mod_cast lines i

theorem signed_budget_iff {n m e w W k x : ℝ} (hw : 0 < w) (hW : 0 < W) :
    (m+e)*n + (k-n)/w*W ≤ e*n + m*(k-x) ↔
    x + (1-m*w/W)*(k-x) ≤ (1-m*w/W)*n := by
  have eq : x + (1-m*w/W)*(k-x) - (1-m*w/W)*n =
      (w/W)*(((m+e)*n + (k-n)/w*W) - (e*n + m*(k-x))) := by
    field_simp; ring
  rw [← sub_nonpos (a := x + _),eq]
  constructor
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos (div_pos hw hW).le (sub_nonpos.mpr h)
  · intro h
    by_contra! lt
    exact (mul_pos (div_pos hw hW) (sub_pos.mpr lt)).not_ge h

/-- With the signed lower bounds, the line inequalities agree exactly with
those of the printed polytope. The only further condition is the stopping time. -/
theorem signedTests_iff {n : ℕ} (hn : 0 < n) (z : P → ℝ) (positive : ∀ p, 0 < z p)
    (o : P → ℕ) (p : P) (t : ℕ) (a : Exponent d) :
    a ∈ signedTests C n z o p t ↔ a.degree < visits n z o t p ∧
      (fun i => (a i : ℝ)/n) ∈ S (C.beta z p) 1 := by
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have sum : (∑ i, (a i : ℝ)/n) = (a.degree : ℝ)/n := by
    rw [← sum_div,Finsupp.degree_eq_sum,Nat.cast_sum]
  have line (i : Fin d) :
      (∑ q ∈ C.linePoints (C.pick p i), signedOrder n z p a.degree q) ≤
        n + (C.lineWeight (C.pick p i) : ℝ) * ((a.degree : ℝ) - a i) ↔
      (a i : ℝ)/n + C.beta z p i * ((∑ j, (a j : ℝ)/n) - (a i : ℝ)/n) ≤ C.beta z p i := by
    let pts := C.linePoints (C.pick p i)
    have mem : p ∈ pts := (C.mem_linePoints ..).2 ((C.mem_star ..).2 ⟨i,rfl⟩)
    have card : (pts.card : ℝ) = (C.lineWeight (C.pick p i) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (card_pos.mpr ⟨p,mem⟩)).symm
    rw [sum,← sub_div,← mul_div_assoc,← add_div,div_le_iff₀ np]
    simp only [signedOrder,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    rw [show ((C.linePoints (C.pick p i)).card : ℝ) = _ from card]
    simpa only [one_mul,priority,KKEntropy.Joints.Configuration.beta] using signed_budget_iff (e := 1) (n := (n:ℝ))
      (m := (C.lineWeight (C.pick p i) : ℝ)) (k := (a.degree : ℝ)) (x := (a i : ℝ))
      (positive p) (C.sum_weight_pos z positive p i)
  constructor
  · intro ha
    obtain ⟨deg,cut,lines⟩ := mem_filter.mp ha
    refine ⟨cut,fun i => div_nonneg (Nat.cast_nonneg _) np.le,?_,fun i => (line i).mp (lines i)⟩
    rw [sum,div_le_one np]
    exact_mod_cast mem_boundedExponents.mp deg
  · rintro ⟨cut,_,deg,lines⟩
    rw [sum,div_le_one np] at deg
    refine mem_filter.mpr ⟨mem_boundedExponents.mpr ?_,cut,fun i => (line i).mpr (lines i)⟩
    exact_mod_cast deg

end
end TightJoints.Lines
