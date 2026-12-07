import ConvexHoles.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

namespace ConvexHoles
open Set Metric Filter
open scoped Topology Pointwise
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem direction_of_dual {f : StrongDual ℝ E} (hf : f≠0) :
    ∃ w : E, ‖w‖=1 ∧ ‖f‖/2<f w := by
  have hpos : 0<‖f‖ := norm_pos_iff.mpr hf
  have exists' : ∃ z : E, ‖f‖/2*‖z‖ < f z := by
    by_contra! no
    have h : ‖f‖ ≤ ‖f‖/2 := f.opNorm_le_bound (by positivity) fun z => by
      rw [Real.norm_eq_abs,abs_le]
      have neg := no (-z)
      rw [norm_neg,map_neg] at neg
      exact ⟨by linarith,no z⟩
    linarith
  obtain ⟨z,hz⟩ := exists'
  have nz : z≠0 := by intro e; simp [e] at hz
  have pos := norm_pos_iff.mpr nz
  refine ⟨‖z‖⁻¹ • z,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  · rw [map_smul,smul_eq_mul,←div_eq_inv_mul]
    exact (lt_div_iff₀ pos).mpr hz

/-- A uniform approximation to a ball by a closed convex set puts its center
strictly inside that set. -/
theorem interior_of_ball_approximated {K : Set E} {u : E} {r : ℝ} (positive : 0<r)
    (closed : IsClosed K) (convex : Convex ℝ K)
    (covered : ball u (5*r)⊆K+ball 0 r) : u∈interior K := by
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (ball_mem_nhds u positive)
  intro x hx
  by_contra outside
  obtain ⟨f,b,lt,gt⟩ := geometric_hahn_banach_closed_point convex closed outside
  have nonempty : K.Nonempty := by
    obtain ⟨y,hy,z,_,_⟩ := covered (mem_ball_self (by linarith))
    exact ⟨y,hy⟩
  have nz : f≠0 := by
    intro eq
    obtain ⟨k,hk⟩ := nonempty
    have contra := (lt k hk).trans gt
    simp [eq] at contra
  obtain ⟨w,hw,fw⟩ := direction_of_dual nz
  let y := x+(3*r) • w
  have near : y∈ball u (5*r) := by
    have length : dist y x=3*r := by
      simp only [y,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,hw,mul_one]
      exact abs_of_pos (by positivity)
    have dx := dist_triangle y x u
    have := mem_ball.mp hx
    rw [length] at dx
    exact mem_ball.mpr (by linarith)
  obtain ⟨k,hk,z,hz,eq⟩ := covered near
  have fz : f z≤‖f‖*‖z‖ := (le_abs_self _).trans (f.le_opNorm z)
  have zr : ‖z‖<r := by simpa [dist_eq_norm] using hz
  have strict : f z < r*‖f‖ := fz.trans_lt (by
    rw [mul_comm r]
    exact mul_lt_mul_of_pos_left zr (norm_pos_iff.mpr nz))
  have eqf := congrArg f eq
  change f (k+z)=f (x+(3*r) • w) at eqf
  rw [map_add,map_add,map_smul,smul_eq_mul] at eqf
  have lower := mul_lt_mul_of_pos_left fw (show 0<3*r by positivity)
  linarith [lt k hk,gt,mul_pos positive (norm_pos_iff.mpr nz)]

/-- Finite convex witnesses of strict interior membership survive perturbation,
with both the selected vertices and the tested point allowed to move. -/
theorem hull_interior_eventually {ι α : Type*} [Finite ι] {l : Filter α}
    (a : ι → E) (a' : α → ι → E) (u : E) (u' : α → E)
    (inside : u∈convInterior (range a)) (move : ∀ i,Tendsto (fun b => a' b i) l (𝓝 (a i)))
    (test : Tendsto u' l (𝓝 u)) :
    ∀ᶠ b in l, u' b∈convInterior (range (a' b)) := by
  classical
  obtain ⟨R,pos,contained⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
  let r := R/7
  have rp : 0<r := by dsimp [r]; positivity
  have near : ∀ᶠ b in l, ∀ i, dist (a' b i) (a i)<r := by
    rw [Filter.eventually_all]
    exact fun i => (move i).eventually (Metric.ball_mem_nhds _ rp)
  filter_upwards [near,test.eventually (Metric.ball_mem_nhds _ rp)] with b hb hu
  let K := convexHull ℝ (range (a' b))
  have approx : convexHull ℝ (range a)⊆K+ball 0 r := by
    apply convexHull_min _ ((convex_convexHull ℝ _).add (convex_ball _ _))
    rintro _ ⟨i,rfl⟩
    refine ⟨a' b i,subset_convexHull _ _ (mem_range_self i),a i-a' b i,?_,by abel⟩
    simpa only [mem_ball,dist_zero_right,←dist_eq_norm,dist_comm (a i)] using hb i
  apply interior_of_ball_approximated rp ((Set.finite_range (a' b)).isCompact_convexHull (𝕜 := ℝ)).isClosed
    (convex_convexHull ..)
  intro x hx
  apply approx
  apply contained
  apply mem_ball.mpr
  have dx := dist_triangle x (u' b) u
  have h₁ := mem_ball.mp hx
  have h₂ := mem_ball.mp hu
  dsimp only [r] at h₁ h₂
  linarith

end
end ConvexHoles
