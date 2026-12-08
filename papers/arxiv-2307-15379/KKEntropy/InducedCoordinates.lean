import KKEntropy.Induced

namespace KKEntropy.Higher.Induced
open Polynomial Finset
open scoped Polynomial
noncomputable section

/-- The coefficient chart identifies the affine space of monic degree-d
polynomials with the d-dimensional real coordinate space. -/
def monicChart (d : ℕ) : {p : ℝ[X] // p.Monic ∧ p.natDegree=d} ≃ (Fin d→ℝ) := by
  let e : {p : ℝ[X] // p.Monic ∧ p.natDegree=d} ≃ degreeLT ℝ d := {
    toFun := fun p => ⟨p.val-X^d,mem_degreeLT.mpr (by
      have de : p.val.degree=(d : WithBot ℕ) := by rw [degree_eq_natDegree p.property.1.ne_zero,p.property.2]
      exact degree_sub_lt (by simpa using de) p.property.1.ne_zero
        (by simp [p.property.1.leadingCoeff]) |>.trans_le (by rw [de]))⟩
    invFun := fun q => ⟨X^d+q.val,monic_X_pow_add (mem_degreeLT.mp q.property),by
      rw [natDegree_add_eq_left_of_degree_lt (by simpa using mem_degreeLT.mp q.property)]
      simp⟩
    left_inv := fun p => Subtype.ext (by dsimp; abel)
    right_inv := fun q => Subtype.ext (by dsimp; abel) }
  exact e.trans (degreeLTEquiv ℝ d).toEquiv

/-- In these coordinates the vertex associated to a parameter u gives the
ordinary affine hyperplane with normal (1,u,...,u^(d−1)). -/
theorem hyperplane_equation (d : ℕ) (p : {p : ℝ[X] // p.Monic ∧ p.natDegree=d}) (u : ℝ) :
    p.val.eval u=0 ↔ ∑ i : Fin d, monicChart d p i*u^(i:ℕ) = -u^d := by
  let q := p.val-X^d
  have de : p.val.degree=(d:WithBot ℕ) := by rw [degree_eq_natDegree p.property.1.ne_zero,p.property.2]
  have lo : q∈degreeLT ℝ d := mem_degreeLT.mpr (by
    have le := degree_sub_lt (q := (X:ℝ[X])^d) (by simpa using de) p.property.1.ne_zero
      (by simp [p.property.1.leadingCoeff])
    exact le.trans_le (by rw [de]))
  have sum := eval_eq_sum_degreeLTEquiv lo u
  change p.val.eval u=0 ↔ ∑ i : Fin d,(degreeLTEquiv ℝ d ⟨q,lo⟩ i)*u^(i:ℕ) = -u^d
  rw [←sum]
  simp [q]

theorem line_direction {V : Type*} (t : V ↪ ℝ) (E : Finset V) :
    line t E = Set.range (fun b : ℝ => X*point t E + b • point t E) := by
  ext p
  constructor <;> rintro ⟨b,rfl⟩ <;> refine ⟨-b,?_⟩ <;>
    simp [smul_eq_C_mul,add_mul,sub_eq_add_neg]

end
end KKEntropy.Higher.Induced
