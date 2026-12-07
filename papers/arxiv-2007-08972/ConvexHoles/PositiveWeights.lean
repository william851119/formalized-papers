import ConvexHoles.ProjectedLift

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- The positive barycentric representation used in the proof of Lemma 7(b).
Indexing the generators separately permits repeated projected points. -/
theorem positive_barycentric_weights {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (z : ι → E) {x : E}
    (inside : x∈interior (convexHull ℝ (Set.range z))) :
    ∃ w : ι → ℝ, (∀ i, 0<w i) ∧ ∑ i, w i=1 ∧ ∑ i, w i • z i=x := by
  let c : ℝ := (Fintype.card ι : ℝ)⁻¹
  have count : 0<(Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have cp : 0<c := inv_pos.mpr count
  have cs : ∑ _i : ι,c=1 := by simp [c,nsmul_eq_mul,count.ne']
  obtain ⟨y,hy,a,ap,al,mix⟩ := positive_weight (∑ i, c • z i) inside
  rw [convexHull_range_eq_exists_affineCombination] at hy
  obtain ⟨s,t,tn,ts,ty⟩ := hy
  let v (i : ι) := if i∈s then t i else 0
  have vs : ∑ i,v i=1 := by
    rw [←ts,←sum_subset (subset_univ s) (f:=v) (fun i _ hi => if_neg hi)]
    exact sum_congr rfl (fun i hi => if_pos hi)
  have vy : ∑ i,v i • z i=y := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ ts] at ty
    rw [←ty,←sum_subset (subset_univ s) (f:=fun i => v i • z i) (fun i _ hi => by simp [v,hi])]
    exact sum_congr rfl (fun i hi => by simp [v,hi])
  refine ⟨fun i => (1-a)*v i+a*c,?_,?_,?_⟩
  · intro i
    have vn : 0≤v i := by by_cases hi : i∈s <;> simp [v,hi,tn]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr al.le) vn) (mul_pos ap cp)
  · simp only [sum_add_distrib,←mul_sum,vs,cs,mul_one]
    ring
  · simp only [add_smul,mul_smul,sum_add_distrib,←smul_sum,vy]
    simpa only [←smul_sum] using mix.symm

end
end ConvexHoles
