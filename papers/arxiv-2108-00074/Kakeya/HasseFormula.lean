import Kakeya.Hasse
import Mathlib.Data.Nat.Choose.Sum

namespace Kakeya
open MvPolynomial
open scoped Classical
noncomputable section
variable {σ F : Type*} [Fintype σ] [Field F]

omit [Fintype σ] in
private theorem expansion_factor (j : σ) (a : ℕ) :
    (C (X j) + X j : Poly σ (Poly σ F))^a =
    ∑ t ∈ Finset.range (a+1), C ((X j : Poly σ F)^(a-t)*(a.choose t : Poly σ F)) * X j^t := by
  rw [add_comm,add_pow]
  apply Finset.sum_congr rfl
  intro t _
  simp only [map_mul,map_pow,map_natCast]
  ring

private theorem monomial_univ (b : σ →₀ ℕ) (c : F) :
    monomial b c = C c * ∏ j, (X j : Poly σ F)^b j := by
  rw [monomial_eq,Finsupp.prod_fintype b _ (fun _ ↦ pow_zero _)]

private theorem collected_term (a : σ →₀ ℕ) (b : σ → ℕ) :
    (∏ j, C ((X j : Poly σ F)^(a j-b j)*((a j).choose (b j) : Poly σ F)) * (X j)^b j) =
    monomial (Finsupp.equivFunOnFinite.symm b) (∏ j, (X j : Poly σ F)^(a j-b j)*((a j).choose (b j) : Poly σ F)) := by
  rw [Finset.prod_mul_distrib,← map_prod]
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rfl

theorem expansion_monomial (a : σ →₀ ℕ) (c : F) :
    expansion (monomial a c) = ∑ b ∈ Fintype.piFinset (fun j ↦ Finset.range (a j+1)),
      monomial (Finsupp.equivFunOnFinite.symm b)
      (C c * ∏ j, (X j : Poly σ F)^(a j-b j)*((a j).choose (b j) : Poly σ F)) := by
  rw [monomial_univ,map_mul,map_prod]
  simp only [map_pow,expansion,aeval_X,aeval_C]
  change C (C c) * ∏ j, (C (X j)+X j : Poly σ (Poly σ F))^(a j) = _
  simp_rw [expansion_factor]
  rw [Finset.prod_univ_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [collected_term,C_mul_monomial]

/-- Proposition 6, the multivariate binomial coefficient formula on a monomial. -/
theorem hasse_monomial (i a : σ →₀ ℕ) (c : F) :
    hasse i (monomial a c) = (if i ≤ a then C c * ∏ j,
      (X j : Poly σ F)^(a j-i j)*((a j).choose (i j) : Poly σ F) else 0) := by
  classical
  change coeff i (expansion (monomial a c)) = _
  rw [expansion_monomial,coeff_sum]
  have eq (b : σ → ℕ) : Finsupp.equivFunOnFinite.symm b = i ↔ b = (i : σ → ℕ) :=
    Finsupp.equivFunOnFinite.symm_apply_eq
  simp only [coeff_monomial,eq,Finset.sum_ite_eq',Fintype.mem_piFinset,Finset.mem_range,
    Nat.lt_succ_iff]
  by_cases h : i ≤ a
  · simp only [if_pos h,if_pos (show ∀ j, i j ≤ a j from h)]
  · simp only [if_neg h,if_neg (show ¬∀ j, i j ≤ a j from h)]

theorem hasse_polynomial (i : σ →₀ ℕ) (f : Poly σ F) :
    hasse i f = ∑ a ∈ f.support, if i ≤ a then C (coeff a f) * ∏ j,
      (X j : Poly σ F)^(a j-i j)*((a j).choose (i j) : Poly σ F) else 0 := by
  conv_lhs => rw [f.as_sum,map_sum]
  simp_rw [hasse_monomial]

theorem hasse_monomial_index (i a : σ →₀ ℕ) (c : F) :
    hasse i (monomial a c) = monomial (a-i) (c*∏ j, ((a j).choose (i j):F)) := by
  classical
  rw [hasse_monomial]
  split_ifs with h
  · rw [monomial_univ,map_mul,map_prod,Finset.prod_mul_distrib]
    simp only [Finsupp.tsub_apply,map_natCast]
    ring
  · obtain ⟨j,hj⟩ := not_forall.mp (show ¬∀ j, i j ≤ a j from h)
    have prod : (∏ j, ((a j).choose (i j):F))=0 := Finset.prod_eq_zero (Finset.mem_univ j)
      (by simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)])
    simp [prod]

omit [Fintype σ] in
private theorem degree_sub {i a : σ →₀ ℕ} (h : i ≤ a) : (a-i).degree+i.degree = a.degree := by
  rw [← map_add,tsub_add_cancel_of_le h]

theorem hasse_totalDegree_le (i : σ →₀ ℕ) (f : Poly σ F) :
    (hasse i f).totalDegree ≤ f.totalDegree-i.degree := by
  classical
  conv_lhs => rw [f.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  by_cases h : i ≤ a
  · rw [hasse_monomial_index]
    have deg : a.degree ≤ f.totalDegree := le_totalDegree ha
    exact (totalDegree_monomial_le ..).trans (by change (a-i).degree ≤ _; have := degree_sub h; omega)
  · simp [hasse_monomial,h]

theorem hasse_eq_zero_of_totalDegree_lt (i : σ →₀ ℕ) (f : Poly σ F) (h : f.totalDegree < i.degree) :
    hasse i f = 0 := by
  classical
  conv_lhs => rw [f.as_sum,map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  have ne : ¬i ≤ a := fun le ↦ h.not_ge ((Finsupp.degree_mono le).trans (le_totalDegree ha))
  simp [hasse_monomial,ne]

theorem hasse_homogeneousComponent (i : σ →₀ ℕ) (f : Poly σ F) (k : ℕ) :
    hasse i (homogeneousComponent (k+i.degree) f) = homogeneousComponent k (hasse i f) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq]
  | monomial a c =>
    have mono (b : σ →₀ ℕ) (v : F) (l : ℕ) :
        homogeneousComponent l (monomial b v) = if b.degree=l then monomial b v else 0 := by
      ext j
      simp only [coeff_homogeneousComponent,coeff_monomial]
      by_cases hj : b=j
      · subst j
        split_ifs <;> simp_all
      · split_ifs <;> simp_all [coeff_monomial]
    by_cases h : i ≤ a
    · rw [mono,hasse_monomial_index,mono]
      have d := degree_sub h
      by_cases eq : a.degree = k+i.degree
      · simp only [if_pos eq,if_pos (show (a-i).degree = k by omega),hasse_monomial_index]
      · simp only [if_neg eq,if_neg (show (a-i).degree ≠ k by omega),map_zero]
    · rw [mono,hasse_monomial,if_neg h,map_zero]
      split_ifs <;> simp [hasse_monomial,h]

end
end Kakeya
