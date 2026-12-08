import TightJoints.SignedVolume
import TightJoints.Curves.SignedOrders

namespace TightJoints.Curves.Configuration
open Filter KKEntropy.Joints Kakeya Finset
open scoped Classical Topology
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] {d : ℕ} (C : Configuration K P L d)

/-- Curve analogue of the signed counting limit, at any convergent cutoff. -/
theorem signed_curve_limit (hd : 0 < d) (z : P → ℝ) (positive : ∀ p, 0 < z p)
    (o : P → ℕ) (p : P) (t : ℕ → ℕ) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (cv : Tendsto (fun n : ℕ => (visits n z o (t n) p : ℝ)/n) atTop (𝓝 r)) :
    Tendsto (fun n : ℕ => ((C.signedTests n z o p (t n)).card : ℝ)*(1/(n:ℝ))^d)
      atTop (𝓝 (polyVolume (C.printedBeta z p) r)) := by
  apply (Lines.signed_grid_limit hd (C.printedBeta z p) r0 r1 _ cv).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have eq : Lines.signedGrid (C.printedBeta z p) n (visits n z o (t n) p) =
      C.signedTests n z o p (t n) := by
    ext a
    rw [C.signedTests_iff hn z positive, Lines.signedGrid, mem_filter]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    have bound := h.2.2.1
    rw [← sum_div,← Nat.cast_sum,← Finsupp.degree_eq_sum,div_le_one (Nat.cast_pos.mpr hn)] at bound
    exact mem_boundedExponents.mpr (Nat.cast_le.mp bound)
  rw [eq]

/-- The precise conclusion of Lemma 5.4 for the revised tests at full time. -/
theorem lemma5_4_signed (hd : 0 < d) (z : P → ℝ) (positive : ∀ p, 0 < z p)
    (o : P → ℕ) (ho : Function.Injective o) (p : P) :
    Tendsto (fun n : ℕ => ((C.signedTests n z o p (Fintype.card (Event P n))).card : ℝ)*(1/(n:ℝ))^d)
      atTop (𝓝 (polyVolume (C.printedBeta z p) 1)) := by
  apply C.signed_curve_limit hd z positive o p _ zero_le_one le_rfl
  have limit := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at limit
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have all : visits n z o (Fintype.card (Event P n)) p = n+1 :=
    (Timestamp.ofPriority (n := n) positive o ho).count_all p
  rw [all,Nat.cast_add,Nat.cast_one,add_div,div_self (Nat.cast_ne_zero.mpr hn.ne')]

end
end TightJoints.Curves.Configuration
