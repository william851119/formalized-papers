import ColorfulKK.TriangleMixtures
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace ColorfulKK
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
namespace Triangle
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

theorem claim4_2 (sym : G.Symmetric P) :
    nats (extension G P 2)-nats P=h3 G P ∧
    h3 G P-log ((r-1:ℕ):ℝ)≤nats (extension G P 1)-nats P ∧
    h3 G P-log (((r-1)*(r-2):ℕ):ℝ)≤nats (extension G P 0)-nats P := by
  simp only [extension_entropy G sym,colorInfo_zero]
  exact ⟨by ring,by linarith [colorInfo_one G P],by linarith [colorInfo_two G P]⟩

private theorem log_consequence {x y m n : ℝ} (mpos : 0<m) (npos : 0<n)
    (le : exp x*(m/n)≤exp y) : x≤y+log (n/m) := by
  apply exp_le_exp.mp
  rw [exp_add,exp_log (div_pos npos mpos)]
  calc
    _ = exp x*(m/n)*(n/m) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right le (div_pos npos mpos).le

private theorem recip_bounds (hr : 3≤r) :
    1/((r:ℝ)-1)≤1/exp (colorInfo G P 1) ∧
    1/(((r:ℝ)-1)*((r:ℝ)-2))≤1/exp (colorInfo G P 0) := by
  have castR : 3≤(r:ℝ) := by exact_mod_cast hr
  have a := exp_le_exp.mpr (colorInfo_one G P)
  have b := exp_le_exp.mpr (colorInfo_two G P)
  rw [Nat.cast_sub (show 1≤r by omega),Nat.cast_one,exp_log (by linarith)] at a
  rw [Nat.cast_mul,Nat.cast_sub (show 1≤r by omega),Nat.cast_sub (show 2≤r by omega),Nat.cast_one,
    Nat.cast_ofNat,exp_log (mul_pos (by linarith) (by linarith))] at b
  exact ⟨one_div_le_one_div_of_le (exp_pos _) a,one_div_le_one_div_of_le (exp_pos _) b⟩

theorem claim4_3 (hr : 3≤r) (sym : G.Symmetric P) :
    h3 G P≤h1 G P+log (((r:ℝ)-2)/((r:ℝ)-1)) := by
  have hR : 3≤(r:ℝ) := by exact_mod_cast hr
  apply log_consequence (by linarith) (by linarith)
  have low := recip_bounds G P hr
  have num : ((r:ℝ)-1)/((r:ℝ)-2)=1+1/((r:ℝ)-1)+1/(((r:ℝ)-1)*((r:ℝ)-2)) := by
    field_simp [show (r:ℝ)-1≠0 by linarith,show (r:ℝ)-2≠0 by linarith]
    ring
  rw [num]
  calc
    _ ≤ exp (h3 G P)*(1+1/exp (colorInfo G P 1)+1/exp (colorInfo G P 0)) :=
      mul_le_mul_of_nonneg_left (by linarith [low.1,low.2]) (exp_pos _).le
    _ = _ := (full_mix_power G P sym).symm
    _ ≤ _ := exp_le_exp.mpr (full_mix_bound G P sym)

theorem claim4_4 (hr : 3≤r) (sym : G.Symmetric P) :
    h3 G P≤h2 G P+log (((r:ℝ)-1)/r) := by
  have hR : 3≤(r:ℝ) := by exact_mod_cast hr
  apply log_consequence (by linarith) (by linarith)
  have num : (r:ℝ)/((r:ℝ)-1)=1+1/((r:ℝ)-1) := by
    field_simp [show (r:ℝ)-1≠0 by linarith]; ring
  rw [num]
  calc
    _ ≤ exp (h3 G P)*(1+1/exp (colorInfo G P 1)) :=
      mul_le_mul_of_nonneg_left (by linarith [(recip_bounds G P hr).1]) (exp_pos _).le
    _ = _ := (tail_mix_power G P sym).symm
    _ ≤ _ := exp_le_exp.mpr (tail_mix_bound G P sym)

end Triangle
open Triangle
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

theorem theorem1_3_nats (hr : 3≤r) (P : Law (Ω G)) (sym : G.Symmetric P) :
    2*nats P≤3*nats (push P (G.pair 0 1))+log (((r:ℝ)-2)/r) := by
  have hR : 3≤(r:ℝ) := by exact_mod_cast hr
  have logEq : log (((r:ℝ)-2)/r)=log (((r:ℝ)-2)/((r:ℝ)-1))+log (((r:ℝ)-1)/r) := by
    rw [log_div (by linarith) (by linarith),log_div (by linarith) (by linarith),log_div (by linarith) (by linarith)]
    ring
  have pair : h1 G P+h2 G P=nats (push P (G.pair 0 1)) := by
    change _+(nats (push P (G.pair 0 1))-nats (push P (G.vertex 0)))=_
    unfold h1
    ring
  linarith [claim4_3 G P hr sym,claim4_4 G P hr sym,full_entropy G P]

/-- Theorem 1.3 in base two, for every symmetric law on ordered rainbow triangles. -/
theorem theorem1_3 (hr : 3≤r) (P : Law (Ω G)) (sym : G.Symmetric P) :
    2*bits P≤3*bits (push P (G.pair 0 1))+Real.logb 2 (((r:ℝ)-2)/r) := by
  have h := div_le_div_of_nonneg_right (theorem1_3_nats G hr P sym) (log_pos (by norm_num : (1:ℝ)<2)).le
  simpa only [bits,Real.logb,add_div,mul_div_assoc] using h

end
end ColorfulKK
