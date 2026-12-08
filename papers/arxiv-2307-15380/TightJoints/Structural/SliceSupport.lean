import TightJoints.Structural.AffinePull
import Kakeya.IndexCounts

namespace TightJoints.Structural
open KKEntropy.Joints Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {d : ℕ}

private theorem coeff_hasse (v b : Exponent d) (f : Poly (Fin d) K) :
    coeff b (hasse v f)=coeff (b+v) f * ∏j,((b j+v j).choose (v j):K) := by
  classical
  conv_lhs => rw [f.as_sum,map_sum,coeff_sum]
  rw [sum_eq_single (b+v)]
  · rw [hasse_monomial_index,add_tsub_cancel_right,coeff_monomial,if_pos rfl]
    rfl
  · intro u _ ne
    by_cases le : v≤u
    · have diff : u-v≠b := fun h => ne (by rw [←tsub_add_cancel_of_le le,h])
      simp [hasse_monomial_index,coeff_monomial,diff]
    · simp [hasse_monomial,le]
  · intro h
    simp [notMem_support_iff.mp h]

theorem top_coefficient (i : Fin d) (a : Exponent d) (f : Poly (Fin d) K) :
    coeff (a.erase i) (hasse (Finsupp.single i (a i)) f)=coeff a f := by
  rw [coeff_hasse,Finsupp.erase_add_single i a]
  have each (j : Fin d) : ((((a.erase i) j+(Finsupp.single i (a i)) j).choose
      (Finsupp.single i (a i) j)):K)=1 := by
    by_cases h : j=i
    · subst j; simp
    · simp [Finsupp.single_eq_of_ne h]
  simp [each]

theorem slice_support (i : Fin d) (r : ℕ) (g : Poly (Fin d) K)
    (cap : ∀u∈g.support,u i≤r) {b : Exponent d}
    (hb : b∈(hasse (Finsupp.single i r) g).support) :
    b i=0 ∧ ∃u∈g.support,u i=r ∧ b=u.erase i := by
  have h := mem_support_iff.mp hb
  rw [coeff_hasse] at h
  let u := b+Finsupp.single i r
  have ug : u∈g.support := mem_support_iff.mpr
    (fun eq => h (by rw [show coeff (b+Finsupp.single i r) g=0 from eq,zero_mul]))
  have bounded := cap u ug
  have ui : u i=b i+r := by simp [u]
  have z : b i=0 := by omega
  refine ⟨z,u,ug,by omega,?_⟩
  ext l
  by_cases h : l=i
  · subst l; simp [z]
  · simp [u,Finsupp.erase_ne h]

theorem higher_slice_zero (i : Fin d) {k : ℕ} (g : Poly (Fin d) K)
    (cap : ∀u∈g.support,u i<k) : hasse (Finsupp.single i k) g=0 := by
  ext b
  rw [coeff_zero,coeff_hasse]
  have outside : b+Finsupp.single i k∉g.support := fun mem => by
    have h := cap _ mem
    simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h
    omega
  simp [notMem_support_iff.mp outside]

theorem pull_homogeneous (A : (Fin d→K) ≃ₗ[K] (Fin d→K)) (s : ℕ) (f : Poly (Fin d) K) :
    pull A.toAffineEquiv (homogeneousComponent s f)=homogeneousComponent s (pull A.toAffineEquiv f) := by
  have form (u : Fin d) : (pull A.toAffineEquiv (X u)).IsHomogeneous 1 := by
    rw [pull_X]
    simp only [LinearEquiv.coe_toAffineEquiv,map_zero,Pi.zero_apply,zero_add]
    exact (homogeneousSubmodule (Fin d) K 1).sum_mem (fun j _ => (isHomogeneous_X K j).C_mul _)
  have linear (t : ℕ) (g : Poly (Fin d) K) (hg : g.IsHomogeneous t) :
      (pull A.toAffineEquiv g).IsHomogeneous t := by
    have same : (pull A.toAffineEquiv).toAlgHom=aeval (fun i => pull A.toAffineEquiv (X i)) := by ext1 i; simp
    change ((pull A.toAffineEquiv).toAlgHom g).IsHomogeneous t
    rw [same]
    simpa only [one_mul] using hg.aeval (fun i => pull A.toAffineEquiv (X i)) form
  conv_lhs => arg 2; arg 2; rw [←sum_homogeneousComponent f]
  conv_rhs => arg 2; arg 2; rw [←sum_homogeneousComponent f]
  simp only [map_sum]
  apply sum_congr rfl
  intro t _
  rw [homogeneousComponent_of_mem (homogeneousComponent_mem t f),
    homogeneousComponent_of_mem (linear _ _ (homogeneousComponent_isHomogeneous t f))]
  split <;> simp

end
end TightJoints.Structural
