import Nikodym.ParameterKernel
import Nikodym.Veronese

/-! Centered homogeneous pieces for projection of an affine variety from a point. -/

namespace Nikodym
open MvPolynomial
open scoped Classical
noncomputable section
variable {E : Type*} [Field E] {d : ℕ}

def centered (p : Fin d → E) (i : Fin d) : GridPolynomial E d := X i - C (p i)

def centerProduct {R : Type*} [CommMonoid R] (z : Fin d → R) (m : Fin d →₀ ℕ) :=
  ∏ i, (z i)^(m i)

private theorem centered_degree (p : Fin d → E) (i : Fin d) : (centered p i).totalDegree ≤ 1 :=
  (totalDegree_sub ..).trans (by simp)

private theorem centerProduct_degree (p : Fin d → E) (m : Fin d →₀ ℕ) :
    (centerProduct (centered p) m).totalDegree ≤ m.degree := by
  rw [Finsupp.degree_eq_sum]
  apply (totalDegree_finset_prod ..).trans
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left (m i) (centered_degree p i))

private theorem centerProduct_jet (p : Fin d → E) (m : Fin d →₀ ℕ) :
    centerProduct (centered p) m ∈ RingHom.ker (eval p) ^ m.degree := by
  rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow ?_ _
  simp [RingHom.mem_ker, centered]

/-- Homogenize to degree n using coordinate j, then translate the vertex to p. -/
def projectionLift (p : Fin d → E) (j : Fin d) (n : ℕ) (f : GridPolynomial E d) : GridPolynomial E d :=
  ∑ m ∈ f.support, C (coeff m f) * centerProduct (centered p) m * (centered p j) ^ (n-m.degree)

theorem projectionLift_degree (p : Fin d → E) (j : Fin d) (n : ℕ) (f : GridPolynomial E d)
    (hf : f.totalDegree ≤ n) : (projectionLift p j n f).totalDegree ≤ n := by
  apply totalDegree_finsetSum_le
  intro m hm
  have hm' : m.degree ≤ n := (le_totalDegree hm).trans hf
  have h₁ : (C (coeff m f) * centerProduct (centered p) m).totalDegree ≤ m.degree :=
    (totalDegree_mul ..).trans (by simpa using centerProduct_degree p m)
  have h₂ : ((centered p j)^(n-m.degree)).totalDegree ≤ n-m.degree :=
    (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left (n-m.degree) (centered_degree p j))
  exact (totalDegree_mul ..).trans ((Nat.add_le_add h₁ h₂).trans_eq (Nat.add_sub_of_le hm'))

theorem projectionLift_mem_jet (p : Fin d → E) (j : Fin d) (n : ℕ) (f : GridPolynomial E d)
    (hf : f.totalDegree ≤ n) : projectionLift p j n f ∈ RingHom.ker (eval p) ^ n := by
  apply Ideal.sum_mem
  intro m hm
  have hm' : m.degree ≤ n := (le_totalDegree hm).trans hf
  have h := Ideal.mul_mem_mul ((RingHom.ker (eval p) ^ m.degree).mul_mem_left (C (coeff m f))
    (centerProduct_jet p m)) (Ideal.pow_mem_pow (I := RingHom.ker (eval p))
      (show centered p j ∈ RingHom.ker (eval p) by simp [centered, RingHom.mem_ker]) (n-m.degree))
  rwa [← pow_add, Nat.add_sub_of_le hm'] at h

theorem eval_projectionLift {L : Type*} [Field L] [Algebra E L] (z : Fin d → L) (p : Fin d → E)
    (j : Fin d) (hz : z j - algebraMap E L (p j) ≠ 0) (n : ℕ) (f : GridPolynomial E d)
    (hf : f.totalDegree ≤ n) :
    aeval z (projectionLift p j n f) = (z j - algebraMap E L (p j))^n *
      aeval (fun i => (z i-algebraMap E L (p i))/(z j-algebraMap E L (p j))) f := by
  let y := fun i => z i - algebraMap E L (p i)
  let r := fun i => y i / y j
  have expand (m : Fin d →₀ ℕ) : centerProduct y m = centerProduct r m * (y j)^m.degree := by
    rw [centerProduct, centerProduct, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← mul_pow, div_mul_cancel₀ _ hz]
  change _ = y j ^ n * aeval r f
  conv_rhs => rw [f.as_sum, map_sum, Finset.mul_sum]
  simp only [projectionLift, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg : m.degree ≤ n := (le_totalDegree hm).trans hf
  simp only [map_mul, map_pow, centerProduct, map_prod, centered, map_sub, aeval_C, aeval_X, aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  change algebraMap E L (coeff m f) * centerProduct y m * (y j)^(n-m.degree) =
    y j ^ n * (algebraMap E L (coeff m f) * centerProduct r m)
  rw [expand, mul_assoc (algebraMap E L _), mul_assoc, ← pow_add, Nat.add_sub_of_le hdeg]
  ring

theorem centered_expansion (p : Fin d → E) (f : GridPolynomial E d) :
    ∃ g : GridPolynomial E d, g.totalDegree ≤ f.totalDegree ∧
      f = ∑ m ∈ g.support, C (coeff m g)*centerProduct (centered p) m := by
  let shift := aeval (R := E) (fun i => X i + C (p i) : Fin d → GridPolynomial E d)
  let g := shift f
  have retr : (aeval (centered p)).comp shift = AlgHom.id E (GridPolynomial E d) := by
    ext i
    simp [shift, centered]
  refine ⟨g, ?_, ?_⟩
  · change (shift f).totalDegree ≤ _
    conv_lhs => rw [f.as_sum, map_sum]
    apply totalDegree_finsetSum_le
    intro m hm
    simp only [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod, map_pow,
      shift, aeval_X, aeval_C, algebraMap_eq]
    apply (totalDegree_mul ..).trans
    rw [totalDegree_C, zero_add]
    apply (totalDegree_finset_prod ..).trans
    apply le_trans (b := m.degree)
    · rw [Finsupp.degree_eq_sum]
      apply Finset.sum_le_sum
      intro i _
      apply (totalDegree_pow ..).trans
      simpa using Nat.mul_le_mul_left (m i) (show (X i+C (p i) : GridPolynomial E d).totalDegree ≤ 1
        from (totalDegree_add ..).trans (by simp))
    · exact le_totalDegree hm
  · have hh : aeval (centered p) g = f := DFunLike.congr_fun retr f
    conv_lhs => rw [← hh, g.as_sum, map_sum]
    simp only [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), centerProduct]

/-- Every jet at p can be represented in degree less than its order. -/
theorem bounded_single_jet (p : Fin d → E) (n : ℕ) (f : GridPolynomial E d) :
    ∃ g : GridPolynomial E d, g.totalDegree ≤ n-1 ∧
      Ideal.Quotient.mk (RingHom.ker (eval p) ^ n) g = Ideal.Quotient.mk (RingHom.ker (eval p) ^ n) f := by
  let c : Fin d → GridPolynomial E d := centered p
  let shift := aeval (R := E) (fun i => X i + C (p i) : Fin d → GridPolynomial E d)
  have retr : (aeval c).comp shift = AlgHom.id E (GridPolynomial E d) := by
    ext i
    simp [shift, c, centered]
  let h := shift f
  let T := h.support.filter (fun m => m.degree < n)
  let a (m : Fin d →₀ ℕ) := C (coeff m h) * centerProduct c m
  have rep : f = ∑ m ∈ h.support, a m := by
    have hh : aeval c h = f := DFunLike.congr_fun retr f
    calc
      f = aeval c (∑ m ∈ h.support, monomial m (coeff m h)) := by rw [← h.as_sum]; exact hh.symm
      _ = _ := by simp only [a, centerProduct, map_sum, aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine ⟨∑ m ∈ T, a m, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro m hm
    have hmem := (Finset.mem_filter.mp hm).2
    exact (totalDegree_mul ..).trans (by simpa using (centerProduct_degree p m).trans (by omega : m.degree ≤ n-1))
  · rw [rep, map_sum, map_sum]
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro m hm hn
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mul_mem_left
    apply Ideal.pow_le_pow_right _ (centerProduct_jet p m)
    exact le_of_not_gt (fun hlt => hn (Finset.mem_filter.mpr ⟨hm,hlt⟩))

end
end Nikodym
