import ConvexHoles.HexagonLayersData
import ConvexHoles.SignatureWedges

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- Rays in the positive half-plane of any nonzero linear functional
are linearly ordered. The frame used for the numerator has positive
determinant, so increasing slope is counterclockwise. -/
theorem halfplane_view (x : Pt) (f : Pt →ₗ[ℝ] ℝ) (nz : f≠0) :
    ∃s : Pt→ℝ,∀a b,f x<f a → f x<f b →
      (0<planarOrientation x a b ↔ s a<s b) := by
  let e (i : Fin 2) : Pt := EuclideanSpace.single i 1
  let U := f (e 0)
  let W := f (e 1)
  have rep (p : Pt) : f p=p 0*U+p 1*W := by
    have decomp : p=p 0 • e 0+p 1 • e 1 := by ext j; fin_cases j <;> simp [e,EuclideanSpace.single_apply]
    conv_lhs => rw [decomp,map_add,map_smul,map_smul]
    rfl
  have scale : 0<U^2+W^2 := by
    by_cases z : U=0
    · have non : W≠0 := by
        intro zero
        apply nz; ext p; simp [rep p,z,zero]
      simpa [z] using sq_pos_of_ne_zero non
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero z) (sq_nonneg _)
  let g (p : Pt) := U*p 1-W*p 0
  refine ⟨fun p => (g p-g x)/(f p-f x),?_⟩
  intro a b ha hb
  rw [div_lt_div_iff₀ (sub_pos.mpr ha) (sub_pos.mpr hb)]
  have area : (U^2+W^2)*planarOrientation x a b =
      (g b-g x)*(f a-f x)-(g a-g x)*(f b-f x) := by
    rw [rep a,rep x,rep b]; unfold planarOrientation g; ring
  rw [←mul_pos_iff_of_pos_left scale,area,sub_pos]

theorem view_from_extreme {D : Finset Pt} {x : Pt} (xd : x∈D)
    (extreme : x∈(convexHull ℝ (D:Set Pt)).extremePoints ℝ) (other : (D.erase x).Nonempty) :
    ∃s : Pt→ℝ,∀a∈D,∀b∈D,a≠x → b≠x → (0<planarOrientation x a b ↔ s a<s b) := by
  obtain ⟨f,t,lo,hi⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ ((D.erase x):Set Pt)) ((D.erase x).finite_toSet.isClosed_convexHull ℝ)
    ((extreme_iff_not_in_erase xd).mp extreme)
  let g := -f.toLinearMap
  have low {y} (hy : y∈D.erase x) : g x<g y :=
    neg_lt_neg ((lo y (subset_convexHull ℝ _ hy)).trans hi)
  obtain ⟨y,hy⟩ := other
  have nz : g≠0 := by intro eq; have yes := low hy; simp [eq] at yes
  obtain ⟨s,order⟩ := halfplane_view x g nz
  exact ⟨s,fun a ha b hb ax bx => order a b (low (mem_erase.mpr ⟨ax,ha⟩)) (low (mem_erase.mpr ⟨bx,hb⟩))⟩

/-- A fan apex lies in the convex hull of its two base vertices and the
apices on either side. If a line separated it from all four, the four
rays would lie in one half-plane from d. The apex would then lie in
the triangle formed by d and its two neighbors, contradicting extremality. -/
theorem apex_neighbor_hull {d a b l p r : Pt}
    (tri : p∈convexHull ℝ ({d,a,b}:Set Pt))
    (la : 0<planarOrientation d l a) (ap : 0<planarOrientation d a p)
    (pb : 0<planarOrientation d p b) (br : 0<planarOrientation d b r)
    (outside : p∉convexHull ℝ ({d,l,r}:Set Pt)) :
    p∈convexHull ℝ ({a,b,l,r}:Set Pt) := by
  by_contra no
  have finite : Set.Finite ({a,b,l,r}:Set Pt) := by simp
  obtain ⟨f,t,lower,high⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (finite.isClosed_convexHull ℝ) no
  have low {z} (hz : z∈({a,b,l,r}:Set Pt)) := (lower z (subset_convexHull ℝ _ hz)).trans high
  have al : f a<f p := low (by simp)
  have bl : f b<f p := low (by simp)
  have ll : f l<f p := low (by simp)
  have rl : f r<f p := low (by simp)
  have pd : f p<f d := by
    by_contra! bad
    let fa := f.toLinearMap.toAffineMap
    by_cases eq : f p=f d
    · -- A point on a supporting line through d would have to equal d.
      let S : Set Pt := {z | z=d ∨ f z<f p}
      have same : Convex ℝ S := by
        rw [convex_iff_forall_pos]
        intro u hu v hv c₁ c₂ h₁ h₂ sum
        by_cases both : u=d ∧ v=d
        · exact Or.inl (by rw [both.1,both.2,←add_smul,sum,one_smul])
        apply Or.inr
        have up : f u≤f p := hu.elim (fun e => e ▸ eq.ge) le_of_lt
        have vp : f v≤f p := hv.elim (fun e => e ▸ eq.ge) le_of_lt
        have strict : f u<f p ∨ f v<f p := by
          rcases hu with h|h <;> rcases hv with k|k
          exacts [(both ⟨h,k⟩).elim,Or.inr k,Or.inl h,Or.inl h]
        rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
        have bound := congrArg (· * f p) sum
        rcases strict with h|k
        · nlinarith only [bound,mul_lt_mul_of_pos_left h h₁,mul_le_mul_of_nonneg_left vp h₂.le]
        · nlinarith only [bound,mul_le_mul_of_nonneg_left up h₁.le,mul_lt_mul_of_pos_left k h₂]
      have : p∈S := convexHull_min (by
        rintro z (rfl|rfl|e)
        exacts [Or.inl rfl,Or.inr al,(Set.mem_singleton_iff.mp e) ▸ Or.inr bl]) same tri
      rcases this with eq|lt
      · simp [eq] at ap
      · exact lt_irrefl _ lt
    · have fd : f d<f p := lt_of_le_of_ne bad (Ne.symm eq)
      have all : ({d,a,b}:Set Pt)⊆fa ⁻¹' Set.Iio (f p) := by
        rintro z (rfl|rfl|e)
        exacts [fd,al,Set.mem_singleton_iff.mp e ▸ bl]
      exact lt_irrefl (f p) (show f p<f p from convexHull_min all ((convex_Iio _).affine_preimage fa) tri)
  let g := -f.toLinearMap
  have nz : g≠0 := by intro zero; have e : g d<g p := neg_lt_neg pd; simp [zero] at e
  obtain ⟨s,compare⟩ := halfplane_view d g nz
  have good {z} (h : f z≤f p) : g d<g z := neg_lt_neg (h.trans_lt pd)
  have l₀ := good ll.le
  have a₀ := good al.le
  have p₀ := good (le_refl (f p))
  have b₀ := good bl.le
  have r₀ := good rl.le
  have left := ((compare _ _ l₀ a₀).mp la).trans ((compare _ _ a₀ p₀).mp ap)
  have right := ((compare _ _ p₀ b₀).mp pb).trans ((compare _ _ b₀ r₀).mp br)
  have orient := (compare _ _ l₀ r₀).mpr (left.trans right)
  have dl := (compare _ _ l₀ p₀).mpr left
  have dr := (compare _ _ p₀ r₀).mpr right
  obtain ⟨α,β,ha,hb,form⟩ := (mem_wedge_iff_sides orient).mpr ⟨dl.le,dr.le⟩
  have eval := congrArg f form
  simp only [map_add,map_sub,map_smul,smul_eq_mul] at eval
  have total : α+β≤1 := by
    by_contra! big
    nlinarith only [eval,mul_le_mul_of_nonneg_left ll.le ha,mul_le_mul_of_nonneg_left rl.le hb,
      mul_pos (sub_pos.mpr big) (sub_pos.mpr pd)]
  apply outside ((mem_triangle_iff_sides orient).mpr ⟨dl.le,?_,by rw [orientation_cyclic]; exact dr.le⟩)
  have area : planarOrientation l r p=(1-α-β)*planarOrientation d l r := by
    rw [form]
    unfold planarOrientation
    simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [area]; exact mul_nonneg (by linarith) orient.le

end
end ConvexHoles.Hexagon
