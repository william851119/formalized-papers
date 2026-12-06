import Kakeya.Lines

/-! The coefficient of highest possible degree on every affine line, used in
the zero-polynomial arguments in both §§2 and 3. -/

namespace Kakeya
open MvPolynomial
noncomputable section
variable {F σ : Type*} [Field F] [Fintype σ]

omit [Fintype σ] in
private theorem coeff_product (s : Finset σ) (u : σ → Polynomial F) (D : σ → ℕ)
    (bound : ∀ i, (u i).natDegree ≤ D i) :
    (∏ i ∈ s, u i).coeff (∑ i ∈ s, D i) = ∏ i ∈ s, (u i).coeff (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Finset.prod_insert hi]
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (bound i) ((Polynomial.natDegree_prod_le ..).trans
      (Finset.sum_le_sum (fun j _ ↦ bound j))),ih]

private theorem line_monomial_coeff (a b : σ → F) (m : σ →₀ ℕ) (c : F) :
    (lineRestriction a b (monomial m c)).coeff m.degree = eval b (monomial m c) := by
  classical
  let w (i : σ) := Polynomial.C (a i)+Polynomial.X*Polynomial.C (b i)
  have wd (i : σ) : (w i).natDegree ≤ 1 := linearFactor_degree _ _
  have deg (i : σ) : ((w i)^(m i)).natDegree ≤ m i :=
    (Polynomial.natDegree_pow_le ..).trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (m i) (wd i))
  have one (i : σ) : (w i).coeff 1 = b i := by simp [w]
  have pow (i : σ) : (w i ^ m i).coeff (m i) = b i ^ m i := by
    simpa only [Nat.mul_one,one] using (Polynomial.coeff_pow_of_natDegree_le (m:=m i) (wd i))
  simp only [lineRestriction,eval₂Hom_monomial,eval_monomial,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Polynomial.coeff_C_mul]
  change c*(∏ i, w i ^ m i).coeff m.degree = _
  have md : m.degree = ∑ i, m i := by rw [Finsupp.degree_eq_sum]
  rw [md,coeff_product Finset.univ _ m deg]
  simp only [pow]

/-- For D at least the total degree, the coefficient of t^D on a+tb is the
value at b of the homogeneous degree-D component. -/
theorem lineRestriction_top (a b : σ → F) (f : Poly σ F) (D : ℕ) (hD : f.totalDegree ≤ D) :
    (lineRestriction a b f).coeff D = eval b (homogeneousComponent D f) := by
  classical
  conv_lhs => rw [f.as_sum,map_sum,Polynomial.finset_sum_coeff]
  rw [homogeneousComponent_apply,map_sum,Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  by_cases eq : m.degree=D
  · simpa only [eq,if_true] using line_monomial_coeff a b m (coeff m f)
  · rw [if_neg eq]
    have lt := lt_of_le_of_ne ((le_totalDegree hm).trans hD) eq
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_lineRestriction_le a b _).trans_lt ((totalDegree_monomial_le ..).trans_lt lt))

end
end Kakeya
