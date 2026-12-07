import ConvexHoles.PlanarCrossing
import ConvexHoles.CrossingHole
import ConvexHoles.HolePairCount
import ConvexHoles.HortonChart
import Mathlib.Order.Filter.AtTopBot.Basic

namespace ConvexHoles
open Finset Filter
open scoped Classical
noncomputable section

/-- Every seventeen-point sample contains a pair belonging to a genuine
four-hole of the original set. Counting samples by one such pair gives
the quadratic lower bound in the paper's final section. -/
theorem planar_quad_pair_bound (V : Finset (Space 2)) (gp : GeneralPosition V) (large : 17≤V.card) :
    V.card.choose 2≤816*(holes V 4).card := by
  apply hole_pair_count V (holes V 4) (fun A h => ⟨(mem_holes.mp h).1,(mem_holes.mp h).2.1⟩) large
  intro W sub size
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ac,bd,dis,meet⟩ := seventeen_crossing W (generalPosition_subset gp sub) (by omega)
  obtain ⟨A,hA,aa,ca⟩ := crossing_hole gp (sub ha) (sub hc) (sub hb) (sub hd) ac bd dis meet
  exact ⟨A,hA,{a,c},insert_subset aa (singleton_subset_iff.mpr ca),insert_subset ha (singleton_subset_iff.mpr hc),
    by simp [ac]⟩

theorem planar_quadrilateral_count : ∃ c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,c*(n:ℝ)^2≤leastHoleCount 2 4 n := by
  refine ⟨1/3264,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (17:ℕ)] with n hn
  obtain ⟨V,sz,gp,ex⟩ := leastHoleCount_attained (d:=2) (by decide) 4 n
  have count := planar_quad_pair_bound V gp (sz ▸ hn)
  rw [sz,ex] at count
  have eq : n.choose 2*2=n*(n-1) := by simpa using Nat.choose_succ_right_eq n 1
  have scale : n*n≤4*n.choose 2 := by
    calc n*n ≤ n*(2*(n-1)) := Nat.mul_le_mul_left _ (by omega)
         _ = 2*(n*(n-1)) := by ring
         _ = _ := by rw [←eq]; ring
  have nn : n^2≤3264*leastHoleCount 2 4 n := by rw [pow_two]; omega
  have real_ : (n:ℝ)^2≤3264*(leastHoleCount 2 4 n:ℝ) := by exact_mod_cast nn
  linarith

/-- The planar general-position version of the final omitted-argument
remark does follow. This adds general position explicitly to that remark. -/
theorem horton_planar_hole_of_generalPosition {m : ℕ} (Y : Finset (BinaryPoint 2 m))
    (big : 17≤Y.card) (gp : GeneralPosition (Y.image (hortonPoint 1 m))) :
    ∃ A : Finset (Space 2), A.card=4 ∧ IsHole (Y.image (hortonPoint 1 m)) A := by
  let V := Y.image (hortonPoint 1 m)
  have large : 17≤V.card := by simpa [V,Finset.card_image_of_injective _ (hortonPoint_injective 1 m)] using big
  have count := planar_quad_pair_bound V gp large
  have pos := Nat.choose_pos (show 2≤V.card by omega)
  have h : 0<(holes V 4).card := by omega
  obtain ⟨A,hA⟩ := Finset.card_pos.mp h
  exact ⟨A,mem_holes.mp hA⟩

end
end ConvexHoles
