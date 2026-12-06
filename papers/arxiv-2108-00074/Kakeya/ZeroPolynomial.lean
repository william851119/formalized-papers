import Kakeya.Along
import Kakeya.Leading
import Kakeya.SchwartzZippel
import Kakeya.HasseFormula

/-! Lemma 9. The top homogeneous part of a nonzero test polynomial cannot
vanish to the required orders along the selected lines. -/

namespace Kakeya
open MvPolynomial
variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

omit [Fintype F] in
private theorem support_top_degree_lt {σ : Type*} {T : ℕ} {f : Poly σ F}
    (hn : f ≠ 0) (bounded : ∀ m ∈ f.support, m.degree < T) : f.totalDegree < T := by
  classical
  obtain ⟨m,hm,eq⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hn) (fun m ↦ m.degree)
  exact (show f.totalDegree=m.degree from eq) ▸ bounded m hm

theorem line_count_degree {q r R D i : ℕ} (qpos : 0 < q)
    (scale : q*R=(2*q-1)*r) (dlt : D < (2*q-1)*r) (ilt : i < r) :
    0 < R-i/q ∧ D-i < q*(R-i/q) := by
  have den : q ≤ 2*q-1 := by omega
  have rr : r ≤ R := by
    apply Nat.le_of_mul_le_mul_left (c:=q) _ qpos
    calc
      q*r ≤ (2*q-1)*r := Nat.mul_le_mul_right r den
      _ = _ := scale.symm
  have hi := Nat.div_le_self i q
  have small : q*(i/q) ≤ i := by simpa only [Nat.mul_comm] using Nat.mul_div_le i q
  have hR : 0 < R-i/q := by omega
  have pos := Nat.mul_pos qpos hR
  have strict : D < q*R := scale ▸ dlt
  refine ⟨hR,?_⟩
  rw [Nat.mul_sub] at pos ⊢
  omega

/-- Lemma 9 for one fixed line in every non-horizontal direction. Its pointwise
hypothesis is Definition 8 along those very lines. -/
theorem zero_polynomial (r R : ℕ) (hr : 0 < r)
    (scale : Fintype.card F*R=(2*Fintype.card F-1)*r)
    (base : (Fin n → F) → (Fin (n+1) → F)) (f : Poly (Fin (n+1)) F)
    (support : (f.support:Set _) ⊆ testSupport n (Fintype.card F) r)
    (along : ∀ b t, VanishesAlong (Fintype.card F) r R (base b) b t f) :
    f=0 := by
  classical
  by_contra fn
  let q := Fintype.card F
  let D := f.totalDegree
  let G := homogeneousComponent D f
  let Q := specializeAt 1 G
  have coords {m : Exponent (n+1)} (hm : m ∈ f.support) :
      m.tail.degree < r*q ∧ m.tail.degree+m 0 < (2*q-1)*r :=
    (mem_testIndices Fintype.card_pos hr).mp (support hm)
  have Dlt : D < (2*q-1)*r := by
    apply support_top_degree_lt fn
    intro m hm
    have ds := degree_cons m.tail (m 0)
    rw [Finsupp.cons_tail] at ds
    have h := (coords hm).2
    omega
  have nz : Q ≠ 0 := specializeAt_one_ne_zero (homogeneousComponent_isHomogeneous D f) (top_component_ne_zero fn)
  have Qdeg : Q.totalDegree < r*q := by
    apply support_top_degree_lt nz
    intro m hm
    obtain ⟨j,hj⟩ := support_specializeAt_one G hm
    have c := mem_support_iff.mp hj
    rw [show G=homogeneousComponent D f from rfl,coeff_homogeneousComponent] at c
    split at c
    · simpa only [Finsupp.tail_cons] using (coords (mem_support_iff.mpr c)).1
    · contradiction
  apply nz (eq_zero_of_grid_vanishing _ Qdeg)
  intro b i hi
  let v : Fin (n+1) → F := Fin.cons 1 b
  let h := i.cons 0
  have hd : h.degree = i.degree := by simp [h,degree_cons]
  have range := line_count_degree Fintype.card_pos scale Dlt hi
  have poly : lineRestriction (base b) v (hasse h f) = 0 := by
    apply eq_zero_of_line_roots _ _ range.1 _ (fun t ↦ along b t i hi)
    exact (natDegree_lineRestriction_le ..).trans_lt ((hasse_totalDegree_le h f).trans_lt (hd.symm ▸ range.2))
  rw [show Q=specializeAt 1 G from rfl,eval_hasse_specializeAt]
  by_cases large : D < h.degree
  · have eq : hasse h G = 0 := hasse_eq_zero_of_totalDegree_lt h G (by
      apply lt_of_le_of_lt _ large
      change (homogeneousComponent D f).totalDegree ≤ f.totalDegree
      apply totalDegree_le_of_support_subset
      intro m hm
      have nz := mem_support_iff.mp hm
      rw [coeff_homogeneousComponent] at nz
      split at nz
      · exact mem_support_iff.mpr nz
      · contradiction)
    change eval v (hasse h G)=0
    rw [eq,map_zero]
  · let k := D-h.degree
    have eq : k+h.degree=D := Nat.sub_add_cancel (by omega)
    have hp : hasse h G = homogeneousComponent k (hasse h f) := by
      simpa only [eq,G] using hasse_homogeneousComponent h f k
    change eval v (hasse h G)=0
    rw [hp,← lineRestriction_top (base b) v _ k (hasse_totalDegree_le h f),poly,Polynomial.coeff_zero]

end Kakeya
