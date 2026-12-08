import KKEntropy.Joints.VolumeLower
import KKEntropy.Joints.PolytopeBound
import KKEntropy.Joints.Critical
import Mathlib.Algebra.BigOperators.Intervals

namespace KKEntropy.Joints
open Finset CliquePowers
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}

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
variable (C : Configuration K P L d)

/-- The equal mean of the priority parameters in a critical configuration
turns the volume product bound into a ratio of consecutive binomial coefficients. -/
theorem critical_count [Nonempty P] [Nonempty L] (hd : 0<d) (crit : C.Critical)
    (used : C.linesOn univ=univ) :
    realChoose ((d:ℝ)*(Fintype.card P)/(Fintype.card L)+d-1) d ≤ Fintype.card P := by
  let J := Fintype.card P
  let Ls := Fintype.card L
  have jp : (0:ℝ)<J := Nat.cast_pos.mpr Fintype.card_pos
  have lp : (0:ℝ)<Ls := Nat.cast_pos.mpr Fintype.card_pos
  have dp : (0:ℝ)<d := Nat.cast_pos.mpr hd
  let b := (Ls:ℝ)/(d*J)
  have bp : 0<b := div_pos lp (mul_pos dp jp)
  obtain ⟨z,hz,balanced⟩ := C.exists_balanced_beta crit used
  let D := ∏ i : Fin d, (b⁻¹+(i:ℝ))
  have Dpos : 0<D := prod_pos fun i _ => add_pos_of_pos_of_nonneg (inv_pos.mpr bp) (Nat.cast_nonneg _)
  have individual (p : P) : polyVolume (C.beta z p) 1≤D⁻¹ := by
    have avg : mean (C.beta z p)=b := balanced p
    have le (i : Fin d) : C.beta z p i≤1 := by
      unfold beta
      have nonnegative : 0≤(C.lineWeight (C.pick p i):ℝ)*z p /
          (∑ q∈C.linePoints (C.pick p i), z q) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hz p).le) (C.sum_weight_pos z hz p i).le
      linarith
    simpa only [avg,Finset.prod_inv_distrib,D] using lemma3_9_bound hd le (avg ▸ bp)
  have vol := (C.volume_sum_lower z hz).trans (sum_le_sum (fun p _ => individual p))
  simp only [sum_const,card_univ,nsmul_eq_mul] at vol
  change 1/(d.factorial:ℝ) ≤ (J:ℝ)*D⁻¹ at vol
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) Dpos,one_mul,mul_comm] at vol
  rw [realChoose,reverse_falling,div_le_iff₀ (by positivity)]
  have inv : b⁻¹=(d:ℝ)*J/Ls := by simp [b]
  simpa only [D,inv,mul_comm (d.factorial:ℝ)] using vol

end Configuration

/-- Lift the polynomial estimate on critical configurations to all joint sets.
For a configuration with extra unused line labels the same lower bound holds. -/
theorem sharp_lines (C : Configuration K P L d) (hd : 0<d)
    {x : ℝ} (hx : (d:ℝ)≤x) (card : (Fintype.card P:ℝ)=realChoose x d) :
    realChoose x (d-1)≤Fintype.card L := by
  classical
  have hp : 0<Fintype.card P := Nat.cast_pos.mp (card ▸ realChoose_positive (by linarith))
  haveI : Nonempty P := Fintype.card_pos_iff.mp hp
  haveI : Nonempty L := ⟨C.pick (Classical.arbitrary P) ⟨0,hd⟩⟩
  obtain ⟨S,nonempty,critical,denser⟩ := C.exists_critical hd
  have lines := C.linesOn_nonempty hd nonempty
  haveI : Nonempty ↥S := nonempty.to_subtype
  haveI : Nonempty ↥(C.linesOn S) := lines.to_subtype
  apply lift_line_bound hd nonempty.card_pos lines.card_pos (card_le_univ _) Fintype.card_pos
    hx card denser
  intro y hy hj
  apply critical_line_bound hd nonempty.card_pos lines.card_pos hy hj
  simpa only [Fintype.card_coe] using
    (C.induced S).critical_count hd critical (C.induced_uses_lines S)

end
end KKEntropy.Joints
