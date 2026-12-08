import GraphPolyNormal.Criteria

namespace GraphPolyNormal
open Finset Polynomial Filter
noncomputable section

theorem reverse_eval_one (P : ℝ[X]) : P.reverse.eval 1=P.eval 1 := by
  letI := invertibleOfNonzero (one_ne_zero : (1:ℝ)≠0)
  simpa only [invOf_eq_inv,inv_one,one_pow,mul_one,eval] using eval₂_reverse_mul_pow (RingHom.id ℝ) (1:ℝ) P

private theorem reverse_sum (P : ℝ[X]) (f : ℕ→ℝ→ℝ) :
    ∑k∈P.reverse.support,f k (mass P.reverse k) =
      ∑j∈P.support,f (P.natDegree-j) (mass P j) := by
  rw [show P.reverse.support=P.support.image (revAt P.natDegree) from reflect_support ..,
    sum_image (fun _ _ _ _ h=>(revAt P.natDegree).injective h)]
  apply sum_congr rfl
  intro j hj
  have h := le_natDegree_of_ne_zero (mem_support_iff.mp hj)
  simp only [mass,coeff_reverse,revAt_invol,reverse_eval_one]
  rw [revAt_le h]

theorem reverse_mean (P : ℝ[X]) (nonzero : P.eval 1≠0) :
    mean P.reverse=(P.natDegree:ℝ)-mean P := by
  unfold mean
  rw [reverse_sum P (fun k p=>(k:ℝ)*p)]
  calc
    _ = ∑j∈P.support,((P.natDegree:ℝ)*mass P j-(j:ℝ)*mass P j) := by
      apply sum_congr rfl
      intro j hj
      rw [Nat.cast_sub (le_natDegree_of_ne_zero (mem_support_iff.mp hj)),sub_mul]
    _ = _ := by rw [sum_sub_distrib,←mul_sum,coeff_mass_sum _ nonzero,mul_one]

theorem reverse_variance_eq (P : ℝ[X]) (nonzero : P.eval 1≠0) :
    variance P.reverse=variance P := by
  unfold variance
  rw [reverse_sum P (fun k p=>((k:ℝ)-mean P.reverse)^2*p),reverse_mean _ nonzero]
  apply sum_congr rfl
  intro j hj
  rw [Nat.cast_sub (le_natDegree_of_ne_zero (mem_support_iff.mp hj))]
  ring

/-- Reversal preserves normality for real-rooted nonnegative coefficient rows. -/
theorem normal_reverse {P : ℕ→ℝ[X]} (split : ∀n,(P n).Splits)
    (coeff : ∀n k,0≤(P n).coeff k) (total : ∀n,0<(P n).eval 1) (normal : Normal P) :
    Normal (fun n=>(P n).reverse) := by
  let Q n := (P n).reverse
  have nonzero (n) : Q n≠0 := by
    intro z
    have h := total n
    rw [←reverse_eval_one,show (P n).reverse=0 from z,eval_zero] at h
    exact h.false
  have nn (n k) : 0≤(Q n).coeff k := by dsimp only [Q]; rw [coeff_reverse]; exact coeff n _
  have lead (n) : 0<(Q n).leadingCoeff :=
    lt_of_le_of_ne (nn n (Q n).natDegree) (leadingCoeff_ne_zero.mpr (nonzero n)).symm
  let r n := rootRow (Q n)
  have pos (n i) : 0≤r n i := nonneg_rootRow (nonzero n) (nn n) _
  have fac (n) := real_factorization (reverse_splits (split n))
  apply harper_of_variance r pos (fun n=>(Q n).leadingCoeff) lead fac
  apply (variance_diverges normal).congr
  intro n
  rw [←reverse_variance_eq _ (total n).ne',coeff_variance_product (r n) (lead n) (pos n) (fac n)]
  apply sum_congr rfl
  intro i _
  have nz : 1+r n i≠0 := by linarith [pos n i]
  unfold bernoulliVar
  field_simp
  ring

end
end GraphPolyNormal
