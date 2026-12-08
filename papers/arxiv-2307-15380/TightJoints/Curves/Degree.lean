import TightJoints.Curves.Volume
import KKEntropy.Joints.PolytopeBound
import KKEntropy.Joints.Density
import Mathlib.Algebra.BigOperators.Intervals

namespace TightJoints.Curves
open Finset CliquePowers KKEntropy.Joints
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] {d : ℕ}

private theorem reverse_falling (x : ℝ) (d : ℕ) :
    falling (x+d-1) d = ∏ j : Fin d, (x+(j:ℝ)) := by
  rw [falling,Fin.prod_univ_eq_prod_range (fun j : ℕ => x+j) d,
    ← Finset.prod_range_reflect (fun j : ℕ => x+j) d]
  apply prod_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  rw [Nat.cast_sub (by omega : i≤d-1),Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
  ring

namespace Configuration
variable (C : TightJoints.Curves.Configuration K P L d)

/-- The equal mean of the priority parameters in a critical configuration
turns the volume product bound into a ratio of consecutive binomial coefficients. -/
theorem balanced_count [Nonempty P] (hd : 0<d) (e : ℕ) (ep : 0<e) (z : P→ℝ)
    (hz : ∀ p, 0<z p) (balanced : ∀ p, mean (C.beta z p) = (e:ℝ)/(d*(Fintype.card P))) :
    realChoose ((d:ℝ)*(Fintype.card P)/e+d-1) d ≤ Fintype.card P := by
  let J := Fintype.card P
  let Ls := e
  have jp : (0:ℝ)<J := Nat.cast_pos.mpr Fintype.card_pos
  have lp : (0:ℝ)<Ls := Nat.cast_pos.mpr ep
  have dp : (0:ℝ)<d := Nat.cast_pos.mpr hd
  let b := (Ls:ℝ)/(d*J)
  have bp : 0<b := div_pos lp (mul_pos dp jp)

  let D := ∏ i : Fin d, (b⁻¹+(i:ℝ))
  have Dpos : 0<D := prod_pos fun i _ => add_pos_of_pos_of_nonneg (inv_pos.mpr bp) (Nat.cast_nonneg _)
  have individual (p : P) : polyVolume (C.beta z p) 1≤D⁻¹ := by
    have avg : mean (C.beta z p)=b := balanced p
    have le (i : Fin d) : C.beta z p i≤1 := by
      unfold beta
      have nonnegative : 0≤(((C.curvePoints (C.pick p i)).card - C.cost (C.pick p i) : ℕ):ℝ)*z p /
          (∑ q∈C.curvePoints (C.pick p i), z q) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hz p).le) (C.sum_weight_pos z hz p i).le
      linarith
    simpa only [avg,Finset.prod_inv_distrib,D] using lemma3_9_bound hd le (avg ▸ bp)
  have vol := (C.corollary5_5 z hz).trans (sum_le_sum (fun p _ => individual p))
  simp only [sum_const,card_univ,nsmul_eq_mul] at vol
  change 1/(d.factorial:ℝ) ≤ (J:ℝ)*D⁻¹ at vol
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) Dpos,one_mul,mul_comm] at vol
  rw [realChoose,reverse_falling,div_le_iff₀ (by positivity)]
  have inv : b⁻¹=(d:ℝ)*J/Ls := by simp [b]
  simpa only [D,inv,mul_comm (d.factorial:ℝ)] using vol

theorem balanced_degree_bound [Nonempty P] (hd : 0<d) (e : ℕ) (ep : 0<e) (z : P→ℝ)
    (hz : ∀ p, 0<z p) (balanced : ∀ p, mean (C.beta z p) = (e:ℝ)/(d*(Fintype.card P)))
    {x : ℝ} (hx : (d:ℝ)≤x) (size : (Fintype.card P:ℝ)=realChoose x d) :
    realChoose x (d-1)≤e :=
  critical_line_bound hd Fintype.card_pos ep hx size (C.balanced_count hd e ep z hz balanced)

end Configuration
end
end TightJoints.Curves
