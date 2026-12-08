import TightJoints.SignedOrders
import TightJoints.Curves.PrintedVolume
import TightJoints.Curves.Vanishing

namespace TightJoints.Curves.Configuration
open Finset Kakeya KKEntropy.Joints
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] {d : ℕ} (C : Configuration K P L d)

/-- The curve test at order k uses the actual degree, in undivided form.
Only the point lower bounds inside its sum are signed. -/
def signedTests (n : ℕ) (z : P → ℝ) (o : P → ℕ) (p : P) (t : ℕ) : Finset (Exponent d) :=
  (boundedExponents d n).filter fun a => a.degree < visits n z o t p ∧ ∀ i,
    let l := C.pick p i
    let e : ℝ := (C.curve l).degree
    (∑ q ∈ C.curvePoints l, Lines.signedOrder n z p a.degree q) ≤
      e*n + (((C.curvePoints l).card : ℝ)-e) * ((a.degree : ℝ)-a i)

theorem timed_subset_signed (n : ℕ) (z : P → ℝ) (positive : ∀ p, 0 < z p)
    (o : P → ℕ) (ho : Function.Injective o) (p : P) (t : ℕ) :
    C.timedTests (n := n) (Timestamp.ofPriority positive o ho) t p ⊆ C.signedTests n z o p t := by
  intro a ha
  obtain ⟨deg,k,size,earlier,lines⟩ := mem_filter.mp ha
  have atCut : stage z o (p,k) < t := earlier
  refine mem_filter.mpr ⟨deg, size ▸ (retained_iff positive o p k t).mp atCut,fun i => ?_⟩
  let l := C.pick p i
  let e := (C.curve l).degree
  let s := (C.curvePoints l).card
  let c := C.cost l
  have cs : c ≤ s := min_le_right ..
  have ce : c ≤ e := min_le_left ..
  have order : a i ≤ a.degree := by
    rw [Finsupp.degree_eq_sum]
    exact single_le_sum (fun j _ => Nat.zero_le (a j)) (mem_univ i)
  have hn : a.degree ≤ n := mem_boundedExponents.mp deg
  have h₁ : (0 : ℝ) ≤ (e : ℝ)-c := sub_nonneg.mpr (Nat.cast_le.mpr ce)
  have h₂ : (0 : ℝ) ≤ (n : ℝ)-((a.degree : ℝ)-a i) := by
    linarith [(Nat.cast_le.mpr hn : (a.degree : ℝ) ≤ n),Nat.cast_nonneg (α := ℝ) (a i)]
  change _ ≤ e*(n : ℝ) + ((s : ℝ)-e)*((a.degree : ℝ)-a i)
  calc
    _ ≤ ∑ q ∈ C.curvePoints l, (visits n z o (stage z o (p,k)) q : ℝ) := by
      apply sum_le_sum
      intro q _
      rw [← size]
      exact (le_max_right _ _).trans (recorded_clipped positive o (p,k) q).1
    _ ≤ c*(n : ℝ) + ((s : ℝ)-c)*((a.degree : ℝ)-a i) := by
      rw [← Nat.cast_sub cs,← Nat.cast_sub order]
      exact_mod_cast lines i
    _ ≤ _ := by nlinarith only [mul_nonneg h₁ h₂]

/-- For the signed test the curve polytope uses the printed parameter β,
including curves with fewer marked incidences than their degree. -/
theorem signedTests_iff {n : ℕ} (hn : 0 < n) (z : P → ℝ) (positive : ∀ p, 0 < z p)
    (o : P → ℕ) (p : P) (t : ℕ) (a : Exponent d) :
    a ∈ C.signedTests n z o p t ↔ a.degree < visits n z o t p ∧
      (fun i => (a i : ℝ)/n) ∈ S (C.printedBeta z p) 1 := by
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have sum : (∑ i, (a i : ℝ)/n) = (a.degree : ℝ)/n := by
    rw [← sum_div,Finsupp.degree_eq_sum,Nat.cast_sum]
  have line (i : Fin d) :
      (∑ q ∈ C.curvePoints (C.pick p i), Lines.signedOrder n z p a.degree q) ≤
        (C.curve (C.pick p i)).degree*(n : ℝ) +
          (((C.curvePoints (C.pick p i)).card : ℝ)-(C.curve (C.pick p i)).degree)*((a.degree : ℝ)-a i) ↔
      (a i : ℝ)/n + C.printedBeta z p i * ((∑ j, (a j : ℝ)/n) - (a i : ℝ)/n) ≤ C.printedBeta z p i := by
    let pts := C.curvePoints (C.pick p i)
    let e : ℝ := (C.curve (C.pick p i)).degree
    rw [sum,← sub_div,← mul_div_assoc,← add_div,div_le_iff₀ np]
    simp only [Lines.signedOrder,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    simpa only [sub_add_cancel,pts,e,printedBeta,priority] using Lines.signed_budget_iff (m := (pts.card : ℝ)-e)
      (e := e) (n := (n:ℝ)) (k := (a.degree : ℝ)) (x := (a i : ℝ)) (positive p)
      (C.sum_weight_pos z positive p i)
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
end TightJoints.Curves.Configuration
