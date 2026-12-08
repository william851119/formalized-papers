import TightJoints.Structural.RegulusGeometry
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt

namespace TightJoints.Structural.Regulus
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {n : ℕ}

private theorem on_branch (p : Pair n) (i : Fin n) :
    height p=slope i*ordinate p+offset i ↔ i=p.val.1 ∨ i=p.val.2 := by
  constructor
  · intro eq
    have h : (slope i-slope p.val.1)*(slope i-slope p.val.2)=0 := by
      unfold height ordinate offset at eq
      linear_combination -eq
    exact (mul_eq_zero.mp h).imp (fun h => slope_strict.injective (sub_eq_zero.mp h))
      (fun h => slope_strict.injective (sub_eq_zero.mp h))
  · rintro (rfl|rfl)
    · rfl
    · exact height_right _

theorem incident_iff (P : Joint n) (l : Line n) : point P∈geomLine l ↔ ∃j,chosen P j=l := by
  constructor
  · intro h
    rcases l with p|⟨i,k⟩
    · have eq := ordinate_inj (show ordinate P.1=ordinate p from (pair_line p _).mp h |>.1)
      exact ⟨0,congrArg Sum.inl eq⟩
    · obtain ⟨kx,zz⟩ := (slice_line ..).mp h
      obtain rfl : P.2=k := level_inj kx
      change level P.2*height P.1=level P.2*(slope i*ordinate P.1+offset i) at zz
      rcases (on_branch P.1 i).mp (mul_left_cancel₀ (level_pos _).ne' zz) with rfl|rfl
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨t,eq⟩ := (configuration n).incident P j
    exact ⟨t,eq.symm⟩

theorem geometric_line_inj : Function.Injective (geomLine (n:=n)) := by
  have sample (i k : Fin n) (y : ℝ) :
      (![level k,y,level k*(slope i*y+offset i)] : Space)∈geomLine (.inr (i,k)) :=
    (slice_line ..).mpr ⟨rfl,rfl⟩
  have split (p : Pair n) (i k : Fin n) : geomLine (.inl p)≠geomLine (.inr (i,k)) := by
    intro eq
    have b : (![0,ordinate p,0] : Space)∈geomLine (.inl p) := (pair_line ..).mpr ⟨rfl,by simp⟩
    have zero : (0:ℝ)=level k := ((slice_line ..).mp (eq ▸ b)).1
    exact (level_pos k).ne' zero.symm
  rintro (p|⟨i,k⟩) (q|⟨j,l⟩) eq
  · have b : (![0,ordinate p,0] : Space)∈geomLine (.inl p) := (pair_line ..).mpr ⟨rfl,by simp⟩
    exact congrArg Sum.inl (ordinate_inj (((pair_line ..).mp (eq ▸ b)).1))
  · exact False.elim (split _ _ _ eq)
  · exact False.elim (split _ _ _ eq.symm)
  · obtain rfl : k=l := level_inj (((slice_line ..).mp (eq ▸ sample i k 0)).1)
    have test (y : ℝ) : slope i*y+offset i=slope j*y+offset j :=
      mul_left_cancel₀ (level_pos k).ne' (((slice_line ..).mp (eq ▸ sample i k y)).2)
    have sij : slope i=slope j := by linarith only [test 0,test 1]
    exact congrArg (fun x => Sum.inr (x,k)) (slope_strict.injective sij)

/-- The ratio in the final sentence of Example 4.9, with L^{3/2}
written as L times its square root. -/
theorem asymptotic :
    Tendsto (fun n : ℕ => (Fintype.card (Joint n):ℝ)/
      ((Fintype.card (Line n):ℝ)*Real.sqrt (Fintype.card (Line n)))) atTop (𝓝 (Real.sqrt (2/27))) := by
  let u (n : ℕ) : ℝ := (1-1/(n:ℝ))/2
  have van : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have lim : Tendsto u atTop (𝓝 (1/2)) := by
    simpa only [sub_zero,u] using ((tendsto_const_nhds (x:=(1:ℝ))).sub van).div_const 2
  have sum := (tendsto_const_nhds (x:=(1:ℝ))).add lim
  have f := lim.div (sum.mul sum.sqrt) (by positivity)
  have val : (1/2:ℝ)/((1+1/2)*Real.sqrt (1+1/2))=Real.sqrt (2/27) := by
    have sr : Real.sqrt (1+1/2:ℝ)*Real.sqrt (2/27:ℝ)=1/3 := by
      rw [←Real.sqrt_mul (by norm_num),show (1+1/2:ℝ)*(2/27)=(1/3)^2 by norm_num,Real.sqrt_sq (by norm_num)]
    apply (div_eq_iff (by positivity)).mpr
    nlinarith only [sr]
  rw [←val]
  refine f.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  have t : ((n.choose 2:ℕ):ℝ)=(n:ℝ)^2*u n := by
    rw [Nat.cast_choose_two]; dsimp [u]; field_simp
  have L : (Fintype.card (Line n):ℝ)=n^2*(1+u n) := by
    rw [(counts n).2,Nat.cast_add,Nat.cast_pow,t]; ring
  have J : (Fintype.card (Joint n):ℝ)=(n:ℝ)^3*u n := by rw [(counts n).1,Nat.cast_mul,t]; ring
  simp only [Pi.div_apply,J,L,Real.sqrt_mul (sq_nonneg (n:ℝ)),
    Real.sqrt_sq pos.le]
  field_simp

end
end TightJoints.Structural.Regulus
