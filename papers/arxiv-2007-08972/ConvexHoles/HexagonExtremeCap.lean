import ConvexHoles.HexagonApex
import Mathlib.Analysis.LocallyConvex.Separation

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

private theorem exposes_on_hull {C : Finset Pt} (conv : ConvexPosition C) {w : Pt} (wc : w∈C) :
    ∃ f : Pt →ₗ[ℝ] ℝ, ∀ z∈convexHull ℝ (C:Set Pt), z=w ∨ f w<f z := by
  have outside := (extreme_iff_not_in_erase wc).mp (conv w wc)
  obtain ⟨g,t,lo,hi⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ ((C.erase w):Set Pt)) ((C.erase w).finite_toSet.isClosed_convexHull ℝ) outside
  let f : Pt →ₗ[ℝ] ℝ := -g.toLinearMap
  let S : Set Pt := {z | z=w ∨ f w<f z}
  have sub : (C:Set Pt)⊆S := by
    intro z hz
    by_cases e : z=w
    · exact Or.inl e
    · have low := lo z (subset_convexHull ℝ _ (mem_erase.mpr ⟨e,hz⟩))
      exact Or.inr (neg_lt_neg (low.trans hi))
  have cs : Convex ℝ S := by
    rw [convex_iff_forall_pos]
    intro x hx y hy a b ha hb sum
    have fx : f w≤f x := hx.elim (fun h => h ▸ le_rfl) le_of_lt
    have fy : f w≤f y := hy.elim (fun h => h ▸ le_rfl) le_of_lt
    by_cases eq : x=w ∧ y=w
    · apply Or.inl
      rw [eq.1,eq.2,←add_smul,sum,one_smul]
    · apply Or.inr
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      have split : f w<f x ∨ f w<f y := by
        rcases hx with xx|h; rcases hy with yy|h
        · exact (eq ⟨xx,yy⟩).elim
        · exact Or.inr h
        · exact Or.inl h
      calc
        f w = a*f w+b*f w := by rw [←add_mul,sum,one_mul]
        _ < _ := split.elim (fun h => add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
          (mul_le_mul_of_nonneg_left fy hb.le)) (fun h => add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left fx ha.le) (mul_lt_mul_of_pos_left h hb))
  exact ⟨f,fun _ hz => convexHull_min sub cs hz⟩

private theorem bary_height (f : Pt →ₗ[ℝ] ℝ) (u v w z : Pt) :
    planarOrientation w u v * (f z-f w) =
      planarOrientation v w z * (f u-f w) + planarOrientation w u z * (f v-f w) := by
  have vec : planarOrientation w u v • (z-w) =
      planarOrientation v w z • (u-w) + planarOrientation w u z • (v-w) := by
    ext k
    change planarOrientation w u v * (z k-w k) =
      planarOrientation v w z * (u k-w k) + planarOrientation w u z * (v k-w k)
    have options : k=0 ∨ k=1 := by fin_cases k <;> decide
    rcases options with rfl|rfl <;> unfold planarOrientation <;> ring
  simpa [map_add,map_smul,map_sub,smul_eq_mul] using congrArg f vec

private theorem hull_no_positive_pair {C : Finset Pt} (conv : ConvexPosition C) {w u v d : Pt}
    (wc : w∈C) (dh : d∈convexHull ℝ (C:Set Pt)) (dw : d≠w)
    (pos : 0<planarOrientation w u v)
    (left : planarOrientation v w d<0) (right : planarOrientation w u d<0)
    (avoid : ∀ z∈C,¬(0<planarOrientation v w z ∧ 0<planarOrientation w u z)) :
    ∀ z∈convexHull ℝ (C:Set Pt),¬(0<planarOrientation v w z ∧ 0<planarOrientation w u z) := by
  obtain ⟨f,exposed⟩ := exposes_on_hull conv wc
  let A := orientationHeight v w
  let B := orientationHeight w u
  let U := f u-f w
  let W := f v-f w
  have linear (z : Pt) : planarOrientation w u v * (f z-f w)=A z*U+B z*W := by
    simpa [A,B,U,W] using bary_height f u v w z
  have value (z) (zh : z∈convexHull ℝ (C:Set Pt)) : 0≤A z*U+B z*W := by
    rw [←linear]
    exact mul_nonneg pos.le (sub_nonneg.mpr ((exposed z zh).elim (fun e => e ▸ le_rfl) le_of_lt))
  have atD : 0<A d*U+B d*W := by
    rw [←linear]
    exact mul_pos pos (sub_pos.mpr ((exposed d dh).resolve_left dw))
  have al : A d<0 := by simpa [A] using left
  have bl : B d<0 := by simpa [B] using right
  have oneNeg : U<0 ∨ W<0 := by
    by_contra! bad
    exact atD.not_ge (add_nonpos (mul_nonpos_of_nonpos_of_nonneg al.le bad.1)
      (mul_nonpos_of_nonpos_of_nonneg bl.le bad.2))
  have separated (a b : Pt →ᵃ[ℝ] ℝ) (s t : ℝ) (neg : s<0)
      (st : ∀z∈convexHull ℝ (C:Set Pt),0≤a z*s+b z*t)
      (no : ∀z∈C,¬(0<a z ∧ 0<b z)) {z : Pt} (zh : z∈convexHull ℝ (C:Set Pt)) :
      ¬(0<a z ∧ 0<b z) := by
    rintro ⟨az,bz⟩
    by_cases tn : t≤0
    · exact (st z zh).not_gt (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg az neg)
        (mul_nonpos_of_nonneg_of_nonpos bz.le tn))
    · have sub : (C:Set Pt)⊆ a ⁻¹' Set.Iic 0 := by
        intro x xc
        change a x≤0
        by_contra! ax
        have bx := le_of_not_gt (fun h => no x xc ⟨ax,h⟩)
        exact (st x (subset_convexHull ℝ _ xc)).not_gt (add_neg_of_neg_of_nonpos
          (mul_neg_of_pos_of_neg ax neg) (mul_nonpos_of_nonpos_of_nonneg bx (lt_of_not_ge tn).le))
      exact az.not_ge (convexHull_min sub ((convex_Iic (0:ℝ)).affine_preimage a) zh)
  have no (z) (zc : z∈C) : ¬(0<A z ∧ 0<B z) := by simpa [A,B] using avoid z zc
  intro z zh
  rw [←orientationHeight_apply v w z,←orientationHeight_apply w u z]
  change ¬(0<A z ∧ 0<B z)
  rcases oneNeg with first|second
  · exact separated A B U W first value no zh
  · intro pair
    apply separated B A W U second (fun x h => by simpa [add_comm] using value x h)
      (fun x h ⟨b,a⟩ => no x h ⟨a,b⟩) zh pair.symm

/-- A closest vertex of the next convex layer in a fan triangle cuts off
a cap whose open angle at that vertex contains no point of the entire inner hull. -/
theorem minimal_vertex_cap {C : Finset Pt} (conv : ConvexPosition C) {u v d w : Pt}
    (wc : w∈C) (dh : d∈convexHull ℝ (C:Set Pt)) (dw : d≠w)
    (base : 0<planarOrientation u v w)
    (left : planarOrientation v w d<0) (right : planarOrientation w u d<0)
    (side : ∀z∈C,0≤planarOrientation u v z)
    (wt : w∈convexHull ℝ ({u,v,d}:Set Pt))
    (near : ∀z∈C,z∈convexHull ℝ ({u,v,d}:Set Pt) → planarOrientation u v w≤planarOrientation u v z) :
    ∀z∈convexHull ℝ (C:Set Pt), ¬(0<planarOrientation v w z ∧ 0<planarOrientation w u z) := by
  apply hull_no_positive_pair conv wc dh dw (by rwa [orientation_cyclic]) left right
  intro z zc ⟨a,b⟩
  have tri := (mem_triangle_iff_sides base).mpr ⟨side z zc,a.le,b.le⟩
  have subset : ({u,v,w}:Set Pt)⊆convexHull ℝ ({u,v,d}:Set Pt) := by
    rintro x (rfl|rfl|eq)
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
    · exact (Set.mem_singleton_iff.mp eq) ▸ wt
  have min := near z zc (convexHull_min subset (convex_convexHull ℝ _) tri)
  have areas : planarOrientation u v w =
      planarOrientation u v z+planarOrientation v w z+planarOrientation w u z := by
    unfold planarOrientation; ring
  linarith

end
end ConvexHoles.Hexagon
