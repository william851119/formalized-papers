import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace ConvexHoles
open scoped CharTwo
noncomputable section

variable {K Γ : Type*} [Field K] [CharP K 2] [LinearOrderedCommGroupWithZero Γ]

/-- One binary Garcia–Stichtenoth tower step, with y=z/x. -/
def TowerStep (x z : K) : Prop := z^2+z=x^3

omit [CharP K 2] in
private theorem step_units {x z : K} (hx : x≠0) (step : TowerStep x z) :
    z≠0 ∧ z+1≠0 := by
  have h : z*(z+1)≠0 := by
    rw [show z*(z+1)=z^2+z by ring,step]
    exact pow_ne_zero _ hx
  exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩

/-- Exact binary identities behind the local approximations of
Garcia–Stichtenoth, Lemmas 2.6–2.7. -/
theorem tower_step_identities {x z : K} (hx : x≠0) (step : TowerStep x z) :
    (z/x)^3=z+1+(z+1)⁻¹ ∧ x⁻¹^3=z⁻¹+(z+1)⁻¹ ∧ (z/x)⁻¹^3=(z⁻¹)^2+z⁻¹ := by
  obtain ⟨hz,hz1⟩ := step_units hx step
  have h : x^3=z*(z+1) := by rw [←step]; ring
  constructor
  · rw [div_pow,h]
    field_simp
    have two := CharTwo.two_eq_zero (R:=K)
    linear_combination (-1-z)*two
  constructor
  · rw [inv_pow,h]
    field_simp
    linear_combination -z*CharTwo.two_eq_zero (R:=K)
  · rw [inv_div,div_pow,h]
    field_simp
    ring

/-- Equality of principal parts at a specified place. -/
def SamePolePart (v : Valuation K Γ) (a b : K) : Prop := v (a-b)≤1

omit [CharP K 2] in
theorem SamePolePart.trans {v : Valuation K Γ} {a b c : K}
    (ab : SamePolePart v a b) (bc : SamePolePart v b c) : SamePolePart v a c := by
  change v (a-c)≤1
  rw [show a-c=(a-b)+(b-c) by ring]
  exact (v.map_add _ _).trans (max_le ab bc)

omit [CharP K 2] in
private theorem regular_sum (v : Valuation K Γ) {a b : K} (ha : v a≤1) (hb : v b≤1) : v (a+b)≤1 :=
  (v.map_add _ _).trans (max_le ha hb)

omit [CharP K 2] in
theorem artin_root_regular (v : Valuation K Γ) {z : K} (hz : v (z^2+z)≤1) : v z≤1 := by
  by_contra! h
  have large : v z < v (z^2) := by simpa [pow_two] using lt_mul_of_one_lt_right (zero_lt_one.trans h) h
  rw [v.map_add_eq_of_lt_left large,map_pow] at hz
  exact (not_le_of_gt (one_lt_pow₀ h (by decide : 2≠0))) hz

omit [CharP K 2] in
theorem tower_root_has_pole (v : Valuation K Γ) {x z : K} (step : TowerStep x z) (hx : 1<v x) : 1<v z := by
  by_contra! hz
  have h := regular_sum v (a:=z^2) (b:=z) (by rw [map_pow]; exact pow_le_one₀ zero_le' hz) hz
  rw [step,map_pow] at h
  exact (not_le_of_gt (one_lt_pow₀ hx (by decide : 3≠0))) h

/-- A branch first leaving the all-zero path has the same principal
part as the inverse cube of its parent. -/
theorem tower_escape (v : Valuation K Γ) {x z : K} (hx : x≠0) (step : TowerStep x z)
    (escape : v (z+1)<1) : SamePolePart v ((z/x)^3) (x⁻¹^3) := by
  obtain ⟨h1,h2,_⟩ := tower_step_identities hx step
  have unit : v z=1 := by
    have e := v.map_add_eq_of_lt_right (show v (z+1)<v 1 by simpa using escape)
    simpa [add_assoc] using e
  unfold SamePolePart
  rw [h1,h2]
  have e : z+1+(z+1)⁻¹-(z⁻¹+(z+1)⁻¹)=(z+1)-z⁻¹ := by ring
  rw [e,CharTwo.sub_eq_add]
  exact regular_sum v escape.le (by simp [unit])

/-- When z has a pole, the cube of the next tower variable has the
same principal part as z. -/
theorem tower_pole_part (v : Valuation K Γ) {x z : K} (hx : x≠0) (step : TowerStep x z)
    (pole : 1<v z) : SamePolePart v ((z/x)^3) z := by
  have h := (tower_step_identities hx step).1
  have vz : v (z+1)=v z := v.map_add_eq_of_lt_left (by simpa using pole)
  unfold SamePolePart
  rw [h,show z+1+(z+1)⁻¹-z=1+(z+1)⁻¹ by ring]
  exact regular_sum v (by simp) (by rw [map_inv₀,vz]; exact inv_le_one_of_one_le₀ pole.le)

/-- On the preceding zero branch, z⁻¹ and x⁻³ have equal principal parts. -/
theorem tower_zero_part (v : Valuation K Γ) {x z : K} (hx : x≠0) (step : TowerStep x z)
    (zero : v z<1) : SamePolePart v z⁻¹ (x⁻¹^3) := by
  have h := (tower_step_identities hx step).2.1
  have vz : v (z+1)=1 := by rw [v.map_add_eq_of_lt_right (by simpa using zero),map_one]
  unfold SamePolePart
  rw [h,show z⁻¹-(z⁻¹+(z+1)⁻¹)= -(z+1)⁻¹ by ring,CharTwo.neg_eq,map_inv₀,vz,inv_one]

/-- One induction step for an escaping branch. Its defining right-hand
side becomes integral after an actual Artin–Schreier shift. The
comparison point on the zero branch moves down by one level. -/
theorem tower_unramified_shift (v : Valuation K Γ) {x z a b : K}
    (hx : 1<v x) (next : TowerStep x z) (ha : a≠0) (old : TowerStep a b)
    (zero : v b<1) (near : SamePolePart v (x^3) ((b/a)⁻¹^3)) :
    v ((x^3)-((b⁻¹)^2+b⁻¹))≤1 ∧ SamePolePart v ((z/x)^3) (a⁻¹^3) := by
  have eq := (tower_step_identities ha old).2.2
  unfold SamePolePart at near
  rw [eq] at near
  refine ⟨near,?_⟩
  have regular : v (z-b⁻¹)≤1 := by
    apply artin_root_regular v
    rw [CharTwo.sub_eq_add,CharTwo.add_sq,
      show z^2+b⁻¹^2+(z+b⁻¹)=(z^2+z)+(b⁻¹^2+b⁻¹) by ring,next,←CharTwo.sub_eq_add]
    exact near
  have nz : x≠0 := by rintro rfl; simp at hx
  exact (tower_pole_part v nz next (tower_root_has_pole v next hx)).trans
    ((show SamePolePart v z b⁻¹ from regular).trans (tower_zero_part v ha old zero))

end
end ConvexHoles
