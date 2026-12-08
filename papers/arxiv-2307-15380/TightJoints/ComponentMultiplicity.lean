import TightJoints.MultiplicityConstants

namespace TightJoints.Multiplicity
open Finset Real
open scoped Classical
noncomputable section
variable {I Q : Type*} [Fintype I] [Fintype Q]

private theorem component_share (s : ℕ) (large : 1<s) (m : I→ℕ) (arity : ∑ i,m i=s)
    (x : I→ℝ) (nonneg : ∀ i,0≤x i) (small : ∀ i,x i≤1) :
    (∏ i,(x i)^(m i))^((s-1:ℝ)⁻¹) ≤ ∑ i,(m i/(s:ℝ))*x i := by
  have hs : (1:ℝ)<s := by exact_mod_cast large
  have sp := zero_lt_one.trans hs
  have tpos := sub_pos.mpr hs
  have total : ∑ i,(m i:ℝ)=(s:ℝ) := by exact_mod_cast arity
  have unit : (∑ i,(m i:ℝ)/s)=1 := by simp [div_eq_mul_inv,←sum_mul,total,sp.ne']
  let a := (s:ℝ)/((s:ℝ)-1)
  have one : 1≤a := (one_le_div tpos).mpr (by linarith)
  have power (i : I) : (x i^(m i))^((s-1:ℝ)⁻¹) = (x i^a)^((m i:ℝ)/s) := by
    rw [←rpow_natCast_mul (nonneg i),←rpow_mul (nonneg i)]
    congr 1
    dsimp [a]
    field_simp
  rw [←Real.finsetProd_rpow univ _ (fun i _ => pow_nonneg (nonneg i) _) _,prod_congr rfl (fun i _ => power i)]
  exact (geom_mean_le_arith_mean_weighted univ (fun i => (m i:ℝ)/s) (fun i => x i^a)
    (fun i _ => div_nonneg (Nat.cast_nonneg _) sp.le) unit (fun i _ => rpow_nonneg (nonneg _) _)).trans
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (rpow_le_self_of_le_one (nonneg i) (small i) one)
      (div_nonneg (Nat.cast_nonneg _) sp.le))

/-- Combine component estimates without changing the constant when the
total degree in each class is split among the components. -/
theorem component_bound (s : ℕ) (large : 1<s) (m : I→ℕ) (arity : ∑ i,m i=s)
    (C : ℝ) (cpos : 0≤C) (D : I→ℝ) (dp : ∀ i,0<D i) (d : Q→I→ℝ) (localDeg : ∀ q i,0≤d q i)
    (budget : ∀ i,∑ q,d q i≤D i) (W : Q→ℝ)
    (localBound : ∀ q,W q≤C*(∏ i,(d q i)^(m i))^((s-1:ℝ)⁻¹)) :
    ∑ q,W q≤C*(∏ i,D i^(m i))^((s-1:ℝ)⁻¹) := by
  let t := ((s:ℝ)-1)⁻¹
  let x (q : Q) (i : I) := d q i/D i
  let h (q : Q) := (∏ i,x q i^(m i))^t
  let A := (∏ i,D i^(m i))^t
  have pos : 0≤A := rpow_nonneg (prod_nonneg fun i _ => pow_nonneg (dp i).le _) _
  have xp (q i) : 0≤x q i := div_nonneg (localDeg q i) (dp i).le
  have xn (i) : ∑ q,x q i≤1 := by
    simp only [x,div_eq_mul_inv,←sum_mul]
    simpa only [mul_inv_cancel₀ (dp i).ne'] using mul_le_mul_of_nonneg_right (budget i) (inv_nonneg.mpr (dp i).le)
  have small (q i) : x q i≤1 := (single_le_sum (fun p _ => xp p i) (mem_univ q)).trans (xn i)
  have bound : ∑ q,h q≤1 := by
    have first := sum_le_sum (s:=univ) fun q _ => component_share s large m arity (x q) (xp q) (small q)
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun q i => (m i/(s:ℝ))*x q i)] at first
    simp only [←mul_sum] at first
    refine first.trans ?_
    have sp : (0:ℝ)<s := Nat.cast_pos.mpr (by omega)
    have total : ∑ i,(m i:ℝ)=(s:ℝ) := by exact_mod_cast arity
    calc
      _ ≤ ∑ i,(m i/(s:ℝ))*1 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (xn i) (div_nonneg (Nat.cast_nonneg _) sp.le)
      _ = 1 := by simp [div_eq_mul_inv,←sum_mul,total,sp.ne']
  have prod (q : Q) : (∏ i,(d q i)^(m i))^t=A*h q := by
    have ids (i) : d q i=D i*x q i := by
      dsimp [x]
      field_simp [(dp i).ne']
    simp only [ids,mul_pow,prod_mul_distrib,A,h]
    rw [mul_rpow (prod_nonneg fun i _ => pow_nonneg (dp i).le _) (prod_nonneg fun i _ => pow_nonneg (xp q i) _)]
  calc
    ∑ q,W q ≤ ∑ q,C*(A*h q) := sum_le_sum fun q _ => (localBound q).trans_eq (congrArg (C*·) (prod q))
    _ = (C*A)*∑ q,h q := by simp only [←mul_assoc,←mul_sum]
    _ ≤ (C*A)*1 := mul_le_mul_of_nonneg_left bound (mul_nonneg cpos pos)
    _ = _ := mul_one _

end
end TightJoints.Multiplicity
