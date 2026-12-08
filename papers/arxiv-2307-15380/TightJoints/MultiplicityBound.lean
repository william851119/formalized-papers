import TightJoints.AllocatedMultiplicity

namespace TightJoints.Multiplicity
open Finset Real
open scoped Classical
noncomputable section
variable {P I V : Type*} [Fintype P] [Fintype I] [Fintype V]

/-- The class scales mᵢ/Dᵢ have total budget s across all incidences. -/
private theorem scaled_budget (kind : V→I) (m : I→ℕ) (deg : V→ℝ)
    (D scale : I→ℝ) (pos : ∀ i,0<scale i) (total : ∀ i,∑ v∈univ.filter (kind ·=i),deg v=D i)
    (scale_id : ∀ i,scale i*D i=m i) (b : P→V→ℝ) (capacity : ∀ v,∑ p,b p v≤deg v) :
    (∑ p,∑ v,scale (kind v)*b p v) ≤ ∑ i,(m i:ℝ) := calc
  _ = ∑ v,scale (kind v)*(∑ p,b p v) := by rw [sum_comm]; simp only [mul_sum]
  _ ≤ ∑ v,scale (kind v)*deg v := sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (capacity _) (pos _).le
  _ = ∑ i,∑ v∈univ.filter (kind ·=i),scale (kind v)*deg v :=
    (sum_fiberwise_of_maps_to (s:=univ) (fun v _ => mem_univ (kind v)) _).symm
  _ = ∑ i,scale i*D i := by
    apply sum_congr rfl
    intro i _
    rw [←total i,mul_sum]
    apply sum_congr rfl
    intro v hv
    rw [(mem_filter.mp hv).2]
  _ = _ := by simp only [scale_id]

/-- Apply weighted AM–GM at a single joint, using the balanced product
of polynomial dimensions and the optimizing distribution on its edges. -/
private theorem joint_estimate (s : ℕ) (large : 1<s) (w b : V→ℝ)
    (kind : V→I) (m : I→ℕ) (scale : I→ℝ) (st : ∀ i,0<scale i)
    (wpos : ∀ v,0≤w v) (bpos : ∀ v,0≤b v) (ws : ∑ v,w v=s)
    (classMass : ∀ i,∑ v∈univ.filter (kind ·=i),w v=m i)
    (ν W : ℝ) (np : 0<ν) (wp : 0<W) (entropy : ν=∏ v,w v^(-w v/(s:ℝ)))
    (balance : jointWeight s ν*W ≤ ∏ v,b v^(w v)) :
    jointWeight s ν*((∏ i,(scale i)^(m i))*W)^((s:ℝ)⁻¹) ≤
      (∑ v,scale (kind v)*b v)/(s:ℝ) := by
  let c := ∏ i,(scale i)^(m i)
  let ω := jointWeight s ν
  have cp : 0<c := prod_pos fun i _ => pow_pos (st i) _
  have op : 0<ω := rpow_pos_of_pos np _
  have ip : 0≤(s:ℝ)⁻¹ := by positivity
  have point := allocation_amgm s (by omega) w (fun v => scale (kind v)*b v) wpos
    (fun v => mul_nonneg (st _).le (bpos _)) ws
  rw [←entropy,scaled_product kind m scale st w b bpos classMass] at point
  calc
    ω*(c*W)^((s:ℝ)⁻¹) = ν*(c*(ω*W))^((s:ℝ)⁻¹) := by
      rw [show c*(ω*W)=ω*(c*W) from by ring,mul_rpow op.le (mul_pos cp wp).le,←mul_assoc]
      rw [show ν*ω^((s:ℝ)⁻¹)=ω from weight_root s large np]
    _ ≤ ν*(c*(∏ v,b v^(w v)))^((s:ℝ)⁻¹) := by
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (mul_nonneg cp.le (mul_pos op wp).le)
        (mul_le_mul_of_nonneg_left balance cp.le) ip) np.le
    _ ≤ _ := point

/-- The analytic conclusion of Theorem 6.6 on a connected configuration.
The polynomial dimension lemma gives κ ≤ W·∑ω. Each variety has budget
equal to its degree, and each color i is scaled by mᵢ/Dᵢ. -/
theorem connected_bound (s : ℕ) (large : 1<s) (m : I→ℕ) (arity : ∑ i,m i=s)
    (kind : V→I) (deg : V→ℝ) (D scale : I→ℝ) (st : ∀ i,0<scale i)
    (total : ∀ i,∑ v∈univ.filter (kind ·=i),deg v=D i) (scale_id : ∀ i,scale i*D i=m i)
    (w b : P→V→ℝ) (ν : P→ℝ) (np : ∀ p,0<ν p)
    (wpos : ∀ p v,0≤w p v) (bpos : ∀ p v,0≤b p v) (ws : ∀ p,∑ v,w p v=s)
    (classMass : ∀ p i,∑ v∈univ.filter (kind ·=i),w p v=m i)
    (entropy : ∀ p,ν p=∏ v,w p v^(-w p v/(s:ℝ)))
    (W κ : ℝ) (wp : 0<W) (balance : ∀ p,jointWeight s (ν p)*W ≤ ∏ v,b p v^(w p v))
    (dimension : κ ≤ (∑ p,jointWeight s (ν p))*W) (capacity : ∀ v,∑ p,b p v≤deg v) :
    (∑ p,jointWeight s (ν p))^(s-1) * κ * (∏ i,(scale i)^(m i)) ≤ 1 := by
  let c := ∏ i,(scale i)^(m i)
  let Ω := ∑ p,jointWeight s (ν p)
  have cp : 0<c := prod_pos fun i _ => pow_pos (st i) _
  have op : 0≤Ω := sum_nonneg fun p _ => (rpow_pos_of_pos (np p) _).le
  have sp : (0:ℝ)<s := Nat.cast_pos.mpr (by omega)
  have pBound := sum_le_sum (s:=univ) fun p _ => joint_estimate s large (w p) (b p)
    kind m scale st (wpos p) (bpos p) (ws p) (classMass p) (ν p) W (np p) wp (entropy p) (balance p)
  have all := scaled_budget kind m deg D scale st total scale_id b capacity
  have msum : ∑ i,(m i:ℝ)=(s:ℝ) := by exact_mod_cast arity
  rw [msum] at all
  have normalized : Ω*(c*W)^((s:ℝ)⁻¹)≤1 := by
    rw [←sum_mul] at pBound
    refine pBound.trans ?_
    simp only [div_eq_mul_inv,←sum_mul]
    simpa only [mul_inv_cancel₀ sp.ne'] using mul_le_mul_of_nonneg_right all (inv_nonneg.mpr sp.le)
  have powered := pow_le_pow_left₀ (mul_nonneg op (rpow_nonneg (mul_pos cp wp).le _)) normalized s
  rw [mul_pow,rpow_inv_natCast_pow (mul_pos cp wp).le (by omega),one_pow] at powered
  calc
    Ω^(s-1)*κ*c ≤ Ω^(s-1)*(Ω*W)*c := by gcongr
    _ = Ω^s*(c*W) := by
      rw [show s=(s-1)+1 from by omega] at powered ⊢
      simp only [Nat.add_sub_cancel,pow_succ]
      ring
    _ ≤ 1 := powered

end
end TightJoints.Multiplicity
