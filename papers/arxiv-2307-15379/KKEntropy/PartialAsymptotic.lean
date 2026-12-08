import KKEntropy.PartialMain
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace KKEntropy.Questions
open CliquePowers Filter Finset Real
open scoped Topology
noncomputable section

/-- The leading coefficient in the real binomial polynomial. -/
theorem falling_normalized (d : ℕ) :
    Tendsto (fun x : ℝ => falling x d/x^d) atTop (𝓝 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have fac : Tendsto (fun x : ℝ => 1-d/x) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds (x:=(1:ℝ)).sub
        ((tendsto_id : Tendsto id atTop (atTop : Filter ℝ)).const_div_atTop (d:ℝ))
    have product := ih.mul fac
    rw [one_mul] at product
    apply product.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [falling_succ,pow_succ]
    field_simp

theorem sharp_coefficient (d : ℕ) :
    Tendsto (fun x : ℝ => realChoose x d/x^d) atTop (𝓝 (1/(d.factorial:ℝ))) := by
  exact ((falling_normalized d).div_const (d.factorial:ℝ)).congr
    (fun x => by dsimp [realChoose]; ring)

/-- The real lower bound extracted from the integral Shearer inequality.
Here the paper's r is k+d, so d is the number of marked facets. -/
def shearerBound (k d : ℕ) (x : ℝ) :=
  ((k.factorial:ℝ)*falling x d)^(((d-1:ℕ):ℝ)/d)/((k+d-1).factorial:ℝ)

def shearerCoefficient (k d : ℕ) :=
  (k.factorial:ℝ)^(((d-1:ℕ):ℝ)/d)/((k+d-1).factorial:ℝ)

theorem shearer_bound_real {k d m N : ℕ} {x : ℝ} (hd : 0<d) (count : (m:ℝ)=realChoose x d)
    (bound : (m*(k.factorial*d.factorial))^(d-1) ≤ (N*(k+d-1).factorial)^d) :
    shearerBound k d x ≤ N := by
  have dp : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have fk : (0:ℝ)<(k+d-1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have product : (k.factorial:ℝ)*falling x d=(m:ℝ)*(k.factorial*d.factorial) := by
    rw [count,realChoose]
    field_simp
  rw [shearerBound,div_le_iff₀ fk,product]
  have cast : ((m:ℝ)*(k.factorial*d.factorial))^(d-1) ≤ ((N:ℝ)*(k+d-1).factorial)^d := by
    exact_mod_cast bound
  have h := Real.rpow_le_rpow (by positivity) cast (show 0≤(d:ℝ)⁻¹ by positivity)
  rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast_mul (by positivity),
    mul_inv_cancel₀ dp.ne',Real.rpow_one] at h
  simpa only [div_eq_mul_inv] using h

theorem shearer_coefficient (k d : ℕ) (hd : 0<d) :
    Tendsto (fun x : ℝ => shearerBound k d x/x^(d-1)) atTop (𝓝 (shearerCoefficient k d)) := by
  let e := ((d-1:ℕ):ℝ)/d
  have base : Tendsto (fun x : ℝ => (k.factorial:ℝ)*(falling x d/x^d)) atTop (𝓝 (k.factorial:ℝ)) := by
    simpa using (falling_normalized d).const_mul (k.factorial:ℝ)
  have poly := (base.rpow_const (p:=e) (Or.inl (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))).div_const
    ((k+d-1).factorial:ℝ)
  apply poly.congr'
  filter_upwards [eventually_gt_atTop (d:ℝ)] with x hx
  have xp : 0<x := (Nat.cast_nonneg d).trans_lt hx
  have fallpos : 0≤falling x d := prod_nonneg fun i hi =>
    sub_nonneg.mpr ((Nat.cast_le.mpr (mem_range.mp hi).le).trans hx.le)
  have degree : (d:ℝ)*e=((d-1:ℕ):ℝ) := by dsimp [e]; field_simp
  dsimp only [shearerBound,e] at *
  rw [← mul_div_assoc,Real.div_rpow (mul_nonneg (by positivity) fallpos) (pow_nonneg xp.le _) _,
    ← Real.rpow_natCast_mul xp.le,degree,Real.rpow_natCast]
  ring

theorem coefficient_comparison (k d : ℕ) (hd : 0<d) :
    shearerCoefficient k d ≤ 1/((d-1).factorial:ℝ) ∧
    (shearerCoefficient k d = 1/((d-1).factorial:ℝ) ↔ k=0 ∨ (k=1 ∧ d=1)) := by
  have fd : (0:ℝ)<(d-1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have fk : (0:ℝ)<(k+d-1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have shift : k+d-1=k+(d-1) := by omega
  by_cases kz : k=0
  · subst k
    simp [shearerCoefficient]
  by_cases ko : k=1
  · subst k
    by_cases one : d=1
    · simp [one,shearerCoefficient]
    have fac := Nat.factorial_lt_of_lt (show 0<d-1 by omega) (show d-1<d by omega)
    have lt : shearerCoefficient 1 d < 1/((d-1).factorial:ℝ) := by
      simpa [shearerCoefficient,Nat.add_comm 1 d] using one_div_lt_one_div_of_lt fd (by exact_mod_cast fac)
    exact ⟨lt.le,iff_of_false lt.ne (by simp [one])⟩
  have powlt : (k.factorial:ℝ)^(((d-1:ℕ):ℝ)/d) < (k.factorial:ℝ) := by
    have h : (1:ℝ)<k.factorial := by exact_mod_cast Nat.one_lt_factorial.mpr (by omega : 1<k)
    apply (Real.rpow_lt_rpow_of_exponent_lt h (y:=((d-1:ℕ):ℝ)/d) (z:=1) ?_).trans_eq (Real.rpow_one _)
    rw [div_lt_one (Nat.cast_pos.mpr hd)]
    exact_mod_cast (show d-1<d by omega)
  have choose_pos : 0<(k+(d-1)).choose (d-1) := Nat.choose_pos (by omega)
  have fac : k.factorial*(d-1).factorial≤(k+d-1).factorial := by
    rw [shift,← Nat.add_choose_mul_factorial_mul_factorial k (d-1),mul_assoc]
    exact Nat.le_mul_of_pos_left _ choose_pos
  have lt : shearerCoefficient k d < 1/((d-1).factorial:ℝ) := by
    rw [shearerCoefficient,div_lt_div_iff₀ fk fd,one_mul]
    exact (mul_lt_mul_of_pos_right powlt fd).trans_le (by exact_mod_cast fac)
  exact ⟨lt.le,iff_of_false lt.ne (by simp [kz,ko])⟩

end
end KKEntropy.Questions
