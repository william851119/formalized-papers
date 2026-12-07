import ConvexHoles.Perspective
import Mathlib.Analysis.LocallyConvex.Separation

namespace ConvexHoles
open Set
open scoped Classical
noncomputable section

variable {d : ℕ}

/-- The cone above a convex set on the height-one slice, including its apex. -/
def risingCone (C : Set (Space d)) : Set (Space d × ℝ) :=
  {z | z=0 ∨ ∃ u∈C, ∃ h : ℝ, 0<h ∧ z=(h • u,h)}

theorem risingCone_convex {C : Set (Space d)} (cv : Convex ℝ C) : Convex ℝ (risingCone C) := by
  apply convex_iff_openSegment_subset.mpr
  intro x hx y hy z hz
  obtain ⟨a,b,ha,hb,ab,rfl⟩ := hz
  rcases hx with rfl | ⟨u,hu,h,hpos,rfl⟩ <;> rcases hy with rfl | ⟨v,hv,k,kpos,rfl⟩
  · exact Or.inl (by simp)
  · exact Or.inr ⟨v,hv,b*k,mul_pos hb kpos,by simp [smul_smul]⟩
  · exact Or.inr ⟨u,hu,a*h,mul_pos ha hpos,by simp [smul_smul]⟩
  · let H := a*h+b*k
    have pos : 0<H := add_pos (mul_pos ha hpos) (mul_pos hb kpos)
    have sum : a*h/H + b*k/H = 1 := by rw [←add_div,div_self pos.ne']
    refine Or.inr ⟨_,cv hu hv (div_pos (mul_pos ha hpos) pos).le
      (div_pos (mul_pos hb kpos) pos).le sum,H,pos,?_⟩
    apply Prod.ext
    · change a • (h • u)+b • (k • v)=H • ((a*h/H) • u+(b*k/H) • v)
      simp only [smul_add,smul_smul]
      rw [show H*(a*h/H)=a*h by field_simp,show H*(b*k/H)=b*k by field_simp]
    · rfl

theorem mem_risingCone {C : Set (Space d)} {z : Space d × ℝ} (pos : 0<z.2) :
    z ∈ risingCone C ↔ perspective z∈C := by
  constructor
  · rintro (rfl|⟨u,hu,h,hp,rfl⟩)
    · exact (lt_irrefl _ pos).elim
    · simpa [perspective,smul_smul,hp.ne'] using hu
  · intro hz
    refine Or.inr ⟨_,hz,_,pos,Prod.ext ?_ rfl⟩
    simp [perspective,smul_smul,pos.ne']

section Extreme
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- A vertex of a finite hull is exactly a generator outside the hull of the other generators. -/
theorem extreme_iff_not_in_erase {A : Finset E} {x : E} (hx : x∈A) :
    x∈(convexHull ℝ (A : Set E)).extremePoints ℝ ↔ x∉convexHull ℝ (A.erase x : Set E) := by
  constructor
  · intro h
    obtain ⟨_,hc⟩ := (convex_convexHull ℝ (A:Set E)).mem_extremePoints_iff_convex_diff.mp h
    intro z
    exact (convexHull_min (t:=convexHull ℝ (A:Set E) \ {x}) (fun y hy =>
      ⟨subset_convexHull ℝ _ (Finset.mem_erase.mp hy).2,(Finset.mem_erase.mp hy).1⟩) hc z).2 rfl
  · intro no
    obtain ⟨f,c,fl,fx⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (A.erase x : Set E)) ((A.erase x).finite_toSet.isClosed_convexHull ℝ) no
    let C := {y : E | y=x ∨ f y < f x}
    have convex : Convex ℝ C := by
      apply convex_iff_openSegment_subset.mpr
      intro u hu v hv y hy
      obtain ⟨a,b,ha,hb,ab,rfl⟩ := hy
      change u=x ∨ f u<f x at hu
      change v=x ∨ f v<f x at hv
      have balance : a*f x+b*f x=f x := by rw [←add_mul,ab,one_mul]
      rcases hu with rfl|hu <;> rcases hv with rfl|hv
      · exact Or.inl (by rw [←add_smul,ab,one_smul])
      all_goals
        apply Or.inr
        simp only [map_add,map_smul,smul_eq_mul]
        first | nlinarith only [balance,mul_pos hb (sub_pos.mpr hv)] | nlinarith only [balance,mul_pos ha (sub_pos.mpr hu)] | nlinarith only [balance,mul_pos hb (sub_pos.mpr hv),mul_pos ha (sub_pos.mpr hu)]
    have sub : convexHull ℝ (A:Set E)⊆C := convexHull_min (fun z hz => by
      by_cases eq : z=x
      · exact Or.inl eq
      · exact Or.inr ((fl z (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨eq,hz⟩))).trans fx)) convex
    apply mem_extremePoints_iff_left.mpr
    refine ⟨subset_convexHull ℝ _ hx,?_⟩
    intro u hu v hv ins
    rcases sub hu with eq | hlt
    · exact eq
    have le : f v≤f x := (sub hv).elim (fun eq => eq ▸ le_rfl) le_of_lt
    obtain ⟨a,b,ha,hb,ab,eq⟩ := ins
    have h := congrArg f eq
    simp only [map_add,map_smul,smul_eq_mul] at h
    have balance : a*f x+b*f x=f x := by rw [←add_mul,ab,one_mul]
    nlinarith only [h,balance,mul_pos ha (sub_pos.mpr hlt),mul_nonneg hb.le (sub_nonneg.mpr le)]
end Extreme

end
end ConvexHoles
