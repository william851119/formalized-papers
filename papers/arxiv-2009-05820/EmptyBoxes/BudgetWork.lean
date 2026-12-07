import EmptyBoxes.UpperEndgame

namespace EmptyBoxes
open Finset

/-- A dimension-only upper bound on the excess point count from
rounding the online construction parameter to a multiple of 2γ¹¹. -/
theorem budget_preprocessing_allowance {d : ℕ} (hd : 3≤d) :
    budgetFactor d*(2*(∏ i,basePrime d i)^11)≤d^(37*d) := by
  let γ := ∏ i,basePrime d i
  have d1 : 1≤d := by omega
  have pcap := prod_le_prod' (s:=univ) (fun i _ => basePrime_le_cube hd i)
  simp only [prod_const,card_univ,Fintype.card_fin,←pow_mul] at pcap
  have gamma : γ^11≤d^(33*d) := by
    have h := Nat.pow_le_pow_left pcap 11
    rwa [←pow_mul,show 3*d*11=33*d by omega] at h
  have a : 64≤d^4 := (show 64≤3^4 by decide).trans (Nat.pow_le_pow_left hd _)
  have c : d+1≤d^2 := by nlinarith [Nat.mul_le_mul_right d hd]
  have e : Nat.log 2 d+1≤d^2 := by have := Nat.log_le_self 2 d; omega
  have factor : budgetFactor d≤d^9 := by
    dsimp [budgetFactor]
    calc 64*d*(d+1)*(Nat.log 2 d+1)≤d^4*d*d^2*d^2 := by gcongr
         _ = d^9 := by ring
  calc budgetFactor d*(2*γ^11) ≤ d^9*(d*d^(33*d)) := by gcongr; omega
       _ = d^(33*d+10) := by rw [pow_add]; ring
       _ ≤ d^(37*d) := Nat.pow_le_pow_right d1 (by omega)

/-- The number of proposed points across all d+1 translates at the
integer scale used by Theorem 2. This includes attempts producing
duplicate points or lying outside the inset cube. -/
theorem translated_work_bound {d : ℕ} (hd : 3≤d) (b : ℕ) :
    ((d:ℝ)+1)*(900*Real.log ((∏ i,basePrime d i:ℕ):ℝ))*
      budgetScale d (2*(∏ i,basePrime d i)^11) b ≤
        43*((b:ℝ)+1+(d:ℝ)^(37*d)) := by
  let m := 2*(∏ i,basePrime d i)^11
  let q := budgetScale d m b
  have gp : 0<∏ i,basePrime d i := prod_pos (fun i _ => (basePrime_prime d i).pos)
  have mp : 0<m := by dsimp [m]; positivity
  have bound := (budgetScale_bounds (b:=b) (by omega : 0<d) mp).2.2.2
  have size : (budgetFactor d:ℝ)*q≤(b:ℝ)+1+(d:ℝ)^(37*d) := by
    exact_mod_cast (show budgetFactor d*q≤b+1+d^(37*d) from
      bound.trans (Nat.add_le_add_left (budget_preprocessing_allowance hd) _))
  have coef : ((d:ℝ)+1)*(900*Real.log ((∏ i,basePrime d i:ℕ):ℝ))≤43*budgetFactor d := by
    have h := mul_le_mul_of_nonneg_left (prime_product_log hd) (by positivity : 0≤(d:ℝ)+1)
    nlinarith only [h,(budgetFactor_bounds hd).2]
  change _*(q:ℝ)≤_
  nlinarith only [size,mul_le_mul_of_nonneg_right coef (Nat.cast_nonneg q)]

end EmptyBoxes
