import KKEntropy.Joints.Multiplicity

namespace KKEntropy.Joints
open Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {σ K : Type*} [Fintype σ] [Field K]

/-- In joint coordinates the i-th marked line is a coordinate axis. -/
def axis (i : σ) : σ → K := Pi.single i 1

private theorem axis_monomial (i : σ) (b : σ →₀ ℕ) (c : K) :
    lineRestriction 0 (axis i) (monomial b c) =
      if b=Finsupp.single i (b i) then Polynomial.monomial (b i) c else 0 := by
  classical
  rw [monomial_eq,Finsupp.prod_fintype b _ (fun _ => pow_zero _),map_mul,map_prod]
  have axisX (j : σ) : lineRestriction (0 : σ → K) (axis i) (X j) =
      if j=i then Polynomial.X else 0 := by
    by_cases h : j=i <;> simp [h,lineRestriction,axis,Pi.single_apply]
  simp only [map_pow,axisX]
  rw [show lineRestriction (0 : σ → K) (axis i) (C c) = Polynomial.C c by simp [lineRestriction]]
  split_ifs with eq
  · rw [Finset.prod_eq_single i]
    · simp [Polynomial.C_mul_X_pow_eq_monomial]
    · intro j _ h
      have hj : b j=0 := by simpa [Finsupp.single_apply,h.symm] using DFunLike.congr_fun eq j
      simp [hj]
    · simp
  · obtain ⟨j,hj,nonzero⟩ : ∃ j, j≠i ∧ b j≠0 := by
      by_contra! h
      exact eq (by ext j; by_cases e : j=i <;> simp [e,h j])
    rw [Finset.prod_eq_zero (mem_univ j) (by simp [hj,nonzero]),mul_zero]

theorem axis_coeff (i : σ) (k : ℕ) (f : Poly σ K) :
    (lineRestriction 0 (axis i) f).coeff k = coeff (Finsupp.single i k) f := by
  classical
  rw [f.as_sum,map_sum,Polynomial.finsetSum_coeff,coeff_sum]
  apply sum_congr rfl
  intro b _
  rw [axis_monomial,coeff_monomial]
  by_cases eq : b=Finsupp.single i (b i)
  · rw [if_pos eq,Polynomial.coeff_monomial]
    by_cases h : b i=k
    · have e : b=Finsupp.single i k := h ▸ eq
      simp [e]
    · have ne : b≠Finsupp.single i k := fun e => h (by simpa using DFunLike.congr_fun e i)
      simp [h,ne]
  · have ne : b≠Finsupp.single i k := by
      intro e
      apply eq
      have hi : b i=k := by simpa using DFunLike.congr_fun e i
      rw [hi,e]
    simp [eq,ne]

/-- Taking the transverse Hasse derivative leaves the coefficient on the
axis equal to the original mixed coefficient, without a factorial factor. -/
theorem transverse_coeff (i : σ) (a : σ →₀ ℕ) (f : Poly σ K) :
    (lineRestriction 0 (axis i) (hasse (a.erase i) f)).coeff (a i) = coeff a f := by
  classical
  rw [axis_coeff,f.as_sum,map_sum,coeff_sum,coeff_sum]
  apply sum_congr rfl
  intro b _
  by_cases eq : b=a
  · subst b
    rw [hasse_monomial_index,coeff_monomial,coeff_monomial]
    have diff : a-a.erase i=Finsupp.single i (a i) := by
      conv_lhs => lhs; rw [← Finsupp.single_add_erase i a]
      exact add_tsub_cancel_right _ _
    have choices (j : σ) : ((a j).choose (a.erase i j) : K)=1 := by
      by_cases h : j=i <;> simp [h]
    simp [diff,choices]
  · by_cases sub : a.erase i≤b
    · have ne : b-a.erase i≠Finsupp.single i (a i) := by
        intro e
        apply eq
        rw [← tsub_add_cancel_of_le sub,e,Finsupp.single_add_erase]
      simp [hasse_monomial_index,coeff_monomial,ne,eq]
    · simp [hasse_monomial,sub,coeff_monomial,eq]

omit [Fintype σ] in
theorem erase_degree (i : σ) (a : σ →₀ ℕ) : (a.erase i).degree = a.degree-a i := by
  have h := congrArg Finsupp.degree (Finsupp.erase_add_single i a)
  simp only [map_add,Finsupp.degree_single] at h
  omega

end
end KKEntropy.Joints
