import TightJoints.Equalization
import KKEntropy.Joints.BalancingCuts

namespace TightJoints.Mass
open Finset Filter Set
open scoped Topology Classical
noncomputable section
variable {P L : Type*} [Fintype P] [Fintype L]

/-- Share of the weight of an incidence set awarded to a point. -/
def share (N : Finset P) (z : P → ℝ) (p : P) : ℝ :=
  if p∈N then z p/(∑ q∈N,z q) else 0

def score (N : L → Finset P) (w : L → ℝ) (z : P → ℝ) (p : P) : ℝ :=
  ∑ l,w l*share (N l) z p

omit [Fintype P] in
theorem mass_pos (z : P → ℝ) (hp : ∀ p, 0<z p) {N : Finset P} (ne : N.Nonempty) :
    0<∑ p∈N,z p := sum_pos (fun p _ => hp p) ne

theorem sum_share (N : Finset P) (ne : N.Nonempty) (z : P → ℝ) (hp : ∀ p, 0<z p) :
    ∑ p, share N z p = 1 := by
  simp only [share,←sum_filter,filter_mem_eq_inter,Finset.univ_inter,div_eq_mul_inv,←sum_mul]
  exact mul_inv_cancel₀ (mass_pos z hp ne).ne'

theorem sum_score (N : L → Finset P) (live : ∀ l,(N l).Nonempty) (w : L → ℝ)
    (z : P → ℝ) (hp : ∀ p, 0<z p) : ∑ p, score N w z p = ∑ l, w l := by
  unfold score
  rw [sum_comm]
  simp only [←mul_sum,sum_share _ (live _) z hp,mul_one]

omit [Fintype P] in
theorem continuous_score (N : L → Finset P) (live : ∀ l,(N l).Nonempty) (w : L → ℝ) :
    ContinuousOn (score N w) {z | ∀ p, 0<z p} := by
  apply continuousOn_pi.mpr
  intro p
  apply continuousOn_finsetSum
  intro l _
  apply continuousOn_const.mul
  by_cases h : p∈N l
  · simp only [share,if_pos h]
    exact (continuous_apply p).continuousOn.div
      (continuousOn_finsetSum _ fun q _ => (continuous_apply q).continuousOn)
      (fun z hz => (mass_pos z hz (live l)).ne')
  · simp only [share,if_neg h]
    exact continuousOn_const

def innerMass (N U : Finset P) (z : P → ℝ) := ∑ p∈N.filter (·∈U),z p
def outerMass (N U : Finset P) (z : P → ℝ) := ∑ p∈N.filter (·∉U),z p

omit [Fintype P] in
theorem scaled_sum (N U : Finset P) (z : P → ℝ) (r : ℝ) :
    (∑ p∈N, GapEnergy.scaled U z r p)=r*innerMass N U z+outerMass N U z := by
  classical
  rw [←sum_filter_add_sum_filter_not N (fun p => p∈U)]
  congr 1
  · rw [innerMass,mul_sum]
    exact sum_congr rfl fun p hp => if_pos (mem_filter.mp hp).2
  · exact sum_congr rfl fun p hp => if_neg (mem_filter.mp hp).2

omit [Fintype P] in
/-- For a point inside the cut its share increases with the common scale.
Outside the cut the share decreases with that scale. -/
theorem share_monotone (N U : Finset P) (z : P → ℝ) (hp : ∀ p,0<z p) (p : P) :
    (p∈U → MonotoneOn (fun r => share N (GapEnergy.scaled U z r) p) (Ioc 0 1)) ∧
    (p∉U → AntitoneOn (fun r => share N (GapEnergy.scaled U z r) p) (Ioc 0 1)) := by
  by_cases mem : p∈N
  · let a := innerMass N U z
    let b := outerMass N U z
    have na : 0≤a := sum_nonneg fun i _ => (hp i).le
    have nb : 0≤b := sum_nonneg fun i _ => (hp i).le
    have denom {r : ℝ} (hr : 0<r) : 0<r*a+b := by
      rw [show r*a+b=(∑ q∈N,GapEnergy.scaled U z r q) from (scaled_sum N U z r).symm]
      exact sum_pos (fun q _ => by dsimp [GapEnergy.scaled]; split
                                   · exact mul_pos hr (hp q)
                                   · exact hp q) ⟨p,mem⟩
    constructor
    · intro hu x hx y hy xy
      simp only [share,if_pos mem,scaled_sum]
      simp only [GapEnergy.scaled,if_pos hu]
      apply (div_le_div_iff₀ (denom hx.1) (denom hy.1)).mpr
      change x*z p*(y*a+b)≤y*z p*(x*a+b)
      nlinarith only [mul_nonneg (sub_nonneg.mpr xy) (mul_nonneg (hp p).le nb)]
    · intro hu x hx y hy xy
      simp only [share,if_pos mem,scaled_sum]
      simp only [GapEnergy.scaled,if_neg hu]
      apply (div_le_div_iff₀ (denom hy.1) (denom hx.1)).mpr
      change z p*(x*a+b)≤z p*(y*a+b)
      nlinarith only [mul_nonneg (sub_nonneg.mpr xy) (mul_nonneg (hp p).le na)]
  · constructor <;> intro _ _ _ _ _ _ <;> simp [share,mem]

end
end TightJoints.Mass
