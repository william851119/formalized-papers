import ConvexHoles.ProjectedPosition

namespace ConvexHoles
open Finset
noncomputable section
open scoped Classical

private theorem major_height {d : ℕ} {p : Space (d+1)} {V : Finset (Space (d+1))} (hp : p∈V) :
    ∃ (f : Module.Dual ℝ (Space (d+1))) (w : Space (d+1)), f w=1 ∧
      V.card/2 ≤ (V.filter fun x => f p < f x).card := by
  obtain ⟨e,ne⟩ := exists_ne (0 : Space (d+1))
  let S := insert e (insert 0 V)
  obtain ⟨f,inj⟩ := separating_functional S
  have sub : V⊆S := (subset_insert ..).trans (subset_insert ..)
  have fnz : f e ≠ 0 := by
    intro z
    exact ne (inj (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) (z.trans f.map_zero.symm))
  let w := (f e)⁻¹ • e
  have fw : f w=1 := by simp [w,fnz]
  let A := V.filter fun x => f p < f x
  let B := V.filter fun x => f x < f p
  have dis : Disjoint A B := disjoint_left.mpr fun _ x y =>
    lt_asymm (mem_filter.mp x).2 (mem_filter.mp y).2
  have split : A ∪ B = V.erase p := by
    ext x
    simp only [A,B,mem_union,mem_filter,mem_erase]
    constructor
    · rintro (⟨xV,h⟩ | ⟨xV,h⟩)
      · exact ⟨fun eq => lt_irrefl _ (eq ▸ h),xV⟩
      · exact ⟨fun eq => lt_irrefl _ (eq ▸ h),xV⟩
    · rintro ⟨neq,xV⟩
      have diff : f x ≠ f p := fun eq => neq (inj (sub xV) (sub hp) eq)
      rcases lt_or_gt_of_ne diff with lt | gt
      · exact Or.inr ⟨xV,lt⟩
      · exact Or.inl ⟨xV,gt⟩
  have size := card_union_of_disjoint dis
  rw [split,card_erase_of_mem hp] at size
  by_cases less : A.card<B.card
  · refine ⟨-f,-w,by simp [fw],?_⟩
    have flip : (V.filter fun x => (-f) p < (-f) x)=B := by ext; simp [B]
    rw [flip]
    omega
  · exact ⟨f,w,fw,by change _≤A.card; omega⟩

private def splitByHeight {d : ℕ} (f : Module.Dual ℝ (Space (d+1))) (w : Space (d+1)) (fw : f w=1) :
    Space (d+1) ≃ₗ[ℝ] (LinearMap.ker f × ℝ) where
  toFun x := (⟨x-(f x) • w, by simp [LinearMap.mem_ker,fw]⟩,f x)
  invFun z := z.1.val+z.2 • w
  left_inv x := sub_add_cancel _ _
  right_inv z := by
    have zero : f z.1.val=0 := z.1.property
    apply Prod.ext
    · apply Subtype.ext
      simp [zero,fw]
    · simp [zero,fw]
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      simp only [map_add, add_smul,Prod.fst_add,Submodule.coe_add]
      abel
    · exact f.map_add ..
  map_smul' c x := by
    apply Prod.ext
    · apply Subtype.ext
      simp [smul_sub,smul_smul]
    · exact f.map_smul ..

private theorem chart_of_height {d : ℕ} (p : Space (d+1)) (f : Module.Dual ℝ (Space (d+1)))
    (w : Space (d+1)) (fw : f w=1) :
    ∃ φ : Space (d+1) ≃ᵃ[ℝ] (Space d × ℝ), φ p=0 ∧ ∀ x, (φ x).2=f x-f p := by
  have surj : Function.Surjective f := fun b => ⟨b • w,by simp [fw]⟩
  have rank := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj] at rank
  simp only [finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at rank
  let h : LinearMap.ker f ≃ₗ[ℝ] Space d := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin]; omega)
  let linear := (splitByHeight f w fw).trans (h.prodCongr (LinearEquiv.refl ℝ ℝ))
  let φ := (AffineEquiv.vaddConst ℝ p).symm.trans linear.toAffineEquiv
  refine ⟨φ,?_,?_⟩
  · change linear (p-p) = 0
    simp
  · intro x
    exact f.map_sub x p

/-- A hyperplane through the pivot can be oriented toward the larger side.
Its central projection gives sufficiently many distinct points in general
position, with an affine chart on the original space. -/
theorem projection_chart {d : ℕ} (hd : 0<d) {p : Space (d+1)} {V : Finset (Space (d+1))}
    (hp : p∈V) (gp : GeneralPosition V) :
    ∃ φ : Space (d+1) ≃ᵃ[ℝ] (Space d × ℝ), φ p=0 ∧ V.card/2≤(positiveSide φ V).card ∧
      Set.InjOn (perspective ∘ φ) ((positiveSide φ V):Set (Space (d+1))) ∧
      GeneralPosition ((positiveSide φ V).image (perspective ∘ φ)) := by
  obtain ⟨f,w,fw,major⟩ := major_height hp
  obtain ⟨φ,zero,coord⟩ := chart_of_height p f w fw
  refine ⟨φ,zero,?_,perspective_injOn hd hp gp φ zero,perspective_generalPosition hp gp φ zero⟩
  simpa [positiveSide, coord, sub_pos] using major

end
end ConvexHoles
