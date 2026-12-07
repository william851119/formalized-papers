import ConvexHoles.TowerLocal
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Tactic.NormNum

namespace ConvexHoles
open scoped WithZero CharTwo
noncomputable section

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
/-- In the binary tower, the pole order of the next variable is half
the pullback pole order of the old variable. At a simple pole this
forces total ramification in a quadratic step. -/
theorem tower_pole_order (v : Valuation K ℤᵐ⁰) {x z : K}
    (step : TowerStep x z) (pole : 1<v x) :
    2*WithZero.log (v z)=3*WithZero.log (v x) ∧
      2*WithZero.log (v (z/x))=WithZero.log (v x) := by
  have large := tower_root_has_pole v step pole
  have zpos := zero_lt_one.trans large
  have xpos := zero_lt_one.trans pole
  have h : v z < v (z^2) := by
    simpa [pow_two] using lt_mul_of_one_lt_right zpos large
  have eqn := congrArg v step
  change v (z^2+z)=v (x^3) at eqn
  rw [v.map_add_eq_of_lt_left h,map_pow,map_pow] at eqn
  have eqn' := congrArg WithZero.log eqn
  simp only [WithZero.log_pow,nsmul_eq_mul] at eqn'
  refine ⟨eqn',?_⟩
  rw [map_div₀,WithZero.log_div zpos.ne' xpos.ne']
  omega

/-- On the all-zero branch the next variable has twice the zero order
of its parent. The branch where z specializes to one instead gives
a pole of precisely the parent's zero order. -/
theorem tower_zero_orders (v : Valuation K ℤᵐ⁰) {x z : K} (hx : x≠0)
    (step : TowerStep x z) :
    (v z<1 → WithZero.log (v (z/x))=2*WithZero.log (v x)) ∧
    (v (z+1)<1 → WithZero.log (v (z/x))= -WithZero.log (v x)) := by
  have nz : z≠0 := fun h => by
    have hh := step
    rw [TowerStep,h] at hh
    simp at hh
    exact (pow_ne_zero _ hx) hh.symm
  have vx : v x ≠ 0 := (v.ne_zero_iff).mpr hx
  have vz : v z ≠ 0 := (v.ne_zero_iff).mpr nz
  rw [map_div₀,WithZero.log_div vz vx]
  constructor
  · intro small
    have less : v (z^2)<v z := by
      simpa [pow_two] using mul_lt_of_lt_one_right (lt_of_le_of_ne zero_le' vz.symm) small
    have eqn := congrArg v step
    change v (z^2+z)=v (x^3) at eqn
    rw [v.map_add_eq_of_lt_right less,map_pow] at eqn
    have e := congrArg WithZero.log eqn
    simp only [WithZero.log_pow,nsmul_eq_mul] at e
    omega
  · intro small
    have e := v.map_add_eq_of_lt_right (show v (z+1)<v 1 by simpa using small)
    have vz' : v z=1 := by simpa [add_assoc] using e
    simp [vz']

omit [CharP K 2] in
/-- For a simple pole the possible pullback index e≤2 is forced to be
two. The conjugate of the uniformizer x/z differs from it by 1/x²;
this has order four and gives the wild different contribution. -/
theorem tower_simple_pole (v : Valuation K ℤᵐ⁰) {x z : K} (step : TowerStep x z)
    {e : ℕ} (positive : 0<e) (degree : e≤2) (ord : v x=WithZero.exp (e:ℤ)) :
    e=2 ∧ v (z/x)=WithZero.exp (1:ℤ) ∧ v (x/z)=WithZero.exp (-1:ℤ) ∧
      x/z-x/(z+1)=x⁻¹^2 ∧ v (x/z-x/(z+1))=WithZero.exp (-4:ℤ) := by
  have vx : 1<v x := by rw [ord,←WithZero.exp_zero (M:=ℤ),WithZero.exp_lt_exp]; omega
  obtain ⟨_,parity⟩ := tower_pole_order v step vx
  rw [ord,WithZero.log_exp] at parity
  have etwo : e=2 := by omega
  subst e
  have hx : x≠0 := fun h => by simp [h] at vx
  have hz : z≠0 := fun h => by
    have h' := tower_root_has_pole v step vx
    simp [h] at h'
  have hz1 : z+1≠0 := fun h => by
    have hh : z*(z+1)=x^3 := by rw [←step]; ring
    rw [h,mul_zero] at hh
    exact (pow_ne_zero _ hx) hh.symm
  have nz : v (z/x)≠0 := (v.ne_zero_iff).mpr (div_ne_zero hz hx)
  have one : v (z/x)=WithZero.exp (1:ℤ) := by
    rw [←WithZero.exp_log nz]
    congr 1
    omega
  have id : x/z-x/(z+1)=x⁻¹^2 := by
    have hh : x^3=z*(z+1) := by rw [←step]; ring
    field_simp
    linear_combination hh
  refine ⟨rfl,one,?_,id,?_⟩
  · rw [←inv_div,map_inv₀,one,←WithZero.exp_neg]
  · rw [id,map_pow,map_inv₀,ord,←WithZero.exp_neg,←WithZero.exp_nsmul]
    rfl

end
end ConvexHoles
