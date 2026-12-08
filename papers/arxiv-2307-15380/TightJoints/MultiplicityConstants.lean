import TightJoints.MultiplicityBound

namespace TightJoints.Multiplicity
open Finset Real
open scoped Classical
noncomputable section
variable {I P V : Type*} [Fintype I] [Fintype P] [Fintype V]

/-- The sharp constant for the two joint multiplicities in §6. -/
def sharpConstant (d s : ℕ) (k m : I→ℕ) : ℝ :=
  ((d.factorial:ℝ)/(∏ i,(m i:ℝ)^(m i)*((k i).factorial:ℝ)^(m i)))^((s-1:ℝ)⁻¹)

theorem sharpConstant_pos (d s : ℕ) (k m : I→ℕ) (mp : ∀ i,0<m i) :
    0<sharpConstant d s k m := by
  apply rpow_pos_of_pos
  exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (prod_pos fun i _ =>
    mul_pos (pow_pos (Nat.cast_pos.mpr (mp i)) _) (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _))

private theorem isolate_bound {X K F B D : ℝ} (kp : 0<K) (fp : 0<F) (bp : 0<B) (dp : 0<D)
    (h : X*(K/F)*(B/D)≤1) : X≤F/(B*K)*D := by
  have eq : X*(K/F)*(B/D)=X*(B*K)/(F*D) := by ring
  rw [eq,div_le_one (mul_pos fp dp)] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos bp kp)]
  exact h

/-- The explicit constant after eliminating W for one connected component. -/
theorem connected_constant (d s : ℕ) (large : 1<s) (k m : I→ℕ) (mp : ∀ i,0<m i) (arity : ∑ i,m i=s)
    (kind : V→I) (deg : V→ℝ) (D : I→ℝ) (dp : ∀ i,0<D i)
    (total : ∀ i,∑ v∈univ.filter (kind ·=i),deg v=D i)
    (w b : P→V→ℝ) (ν : P→ℝ) (np : ∀ p,0<ν p)
    (wpos : ∀ p v,0≤w p v) (bpos : ∀ p v,0≤b p v) (ws : ∀ p,∑ v,w p v=s)
    (classMass : ∀ p i,∑ v∈univ.filter (kind ·=i),w p v=m i)
    (entropy : ∀ p,ν p=∏ v,w p v^(-w p v/(s:ℝ)))
    (W : ℝ) (wp : 0<W) (balance : ∀ p,jointWeight s (ν p)*W ≤ ∏ v,b p v^(w p v))
    (dimension : (∏ i,((k i).factorial:ℝ)^(m i))/(d.factorial:ℝ) ≤ (∑ p,jointWeight s (ν p))*W)
    (capacity : ∀ v,∑ p,b p v≤deg v) :
    (∑ p,jointWeight s (ν p)) ≤ sharpConstant d s k m * (∏ i,D i^(m i))^((s-1:ℝ)⁻¹) := by
  let scale (i : I) := (m i:ℝ)/D i
  have scale_pos (i) : 0<scale i := div_pos (Nat.cast_pos.mpr (mp i)) (dp i)
  have scale_id (i) : scale i*D i=m i := div_mul_cancel₀ _ (dp i).ne'
  have h := connected_bound s large m arity kind deg D scale scale_pos total scale_id w b ν np
    wpos bpos ws classMass entropy W _ wp balance dimension capacity
  let K := ∏ i,((k i).factorial:ℝ)^(m i)
  let B := ∏ i,(m i:ℝ)^(m i)
  let A := ∏ i,D i^(m i)
  have kp : 0<K := prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _
  have bp : 0<B := prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (mp i)) _
  have ap : 0<A := prod_pos fun i _ => pow_pos (dp i) _
  have fp : (0:ℝ)<d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ratio : (∏ i,(scale i)^(m i))=B/A := by simp [scale,B,A,div_pow,prod_div_distrib]
  rw [ratio] at h
  have upper := isolate_bound kp fp bp ap h
  have nonneg : 0≤∑ p,jointWeight s (ν p) := sum_nonneg fun p _ => (rpow_pos_of_pos (np p) _).le
  have t : s-1≠0 := by omega
  have exp : ((s-1:ℕ):ℝ)=(s:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤s)]; norm_num
  have out := rpow_le_rpow (pow_nonneg nonneg _) upper (inv_nonneg.mpr (Nat.cast_nonneg (s-1): (0:ℝ)≤_))
  rw [pow_rpow_inv_natCast nonneg t,exp,mul_rpow (div_pos fp (mul_pos bp kp)).le ap.le] at out
  simpa only [sharpConstant,prod_mul_distrib,B,K,A] using out

end
end TightJoints.Multiplicity
