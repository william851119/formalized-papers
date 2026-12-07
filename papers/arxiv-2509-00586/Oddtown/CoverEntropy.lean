import Oddtown.CoverVolume

namespace Oddtown
open Finset
open scoped Classical
noncomputable section

/-- Binary entropy measured in bits. -/
def entropy₂ (q : ℝ) := -(q*log₂ q) - (1-q)*log₂ (1-q)

theorem short_vector_entropy (I : Type*) [Fintype I] (p : ℕ) [NeZero p]
    {σ : ℝ} (sp : 0<σ) (dp : 0<Fintype.card I) :
    log₂ (shortVectors I p σ).card ≤
      σ+(σ+Fintype.card I)*entropy₂ (σ/(σ+Fintype.card I)) := by
  let d : ℝ := Fintype.card I
  let q := σ/(σ+d)
  have ds : 0<d := by dsimp [d]; exact_mod_cast dp
  have qp : 0<q := by dsimp only [q]; positivity
  have qu : q<1 := (div_lt_one (by positivity : 0<σ+d)).mpr (by linarith)
  have op : 0<1-q := by linarith
  have bp : 0<(shortVectors I p σ).card := card_pos.mpr ⟨0,by simpa [shortVectors] using sp.le⟩
  have bp' : (0:ℝ)<(shortVectors I p σ).card := by exact_mod_cast bp
  have wt := short_vector_weight I p σ q qp qu
  have logged := Real.logb_le_logb_of_le (b:=2) (by norm_num) (mul_pos bp' (Real.rpow_pos_of_pos (by positivity) σ)) wt
  rw [Real.logb_mul bp'.ne' (Real.rpow_pos_of_pos (by positivity) σ).ne',
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity),Real.logb_div qp.ne' (by norm_num),
    Real.logb_self_eq_one (by norm_num),Real.logb_pow,Real.logb_inv] at logged
  have qt : (σ+d)*q = σ := by dsimp only [q]; field_simp
  have ct : (σ+d)*(1-q)=d := by linarith
  have ident : (σ+d)*entropy₂ q = -(σ*log₂ q)-d*log₂ (1-q) := by
    calc
      _ = -(((σ+d)*q)*log₂ q)-((σ+d)*(1-q))*log₂ (1-q) := by unfold entropy₂; ring
      _ = _ := by rw [qt,ct]
  change log₂ (shortVectors I p σ).card ≤ σ+(σ+d)*entropy₂ q
  rw [ident]
  change Real.logb 2 (shortVectors I p σ).card+σ*(Real.logb 2 q-1) ≤ d*(-Real.logb 2 (1-q)) at logged
  unfold log₂
  linarith

/-- The numerical entropy estimate used at σ=d/36. Exponentiating
reduces it to the exact integer comparison 37^37 ≤ 2^8 36^36. -/
theorem entropy_one_thirty_sixth (d : ℝ) (pos : 0<d) :
    d/36+(d/36+d)*entropy₂ ((d/36)/(d/36+d)) ≤ d/4 := by
  have numbers : (37:ℝ)^37≤(2:ℝ)^8 * (36:ℝ)^36 := by norm_num
  have logs := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) numbers
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at logs
  norm_num only [Nat.cast_ofNat,mul_one] at logs
  have hq : (d/36)/(d/36+d)=(1:ℝ)/37 := by field_simp; ring
  rw [hq,entropy₂,show (1:ℝ)-1/37=36/37 by norm_num]
  simp only [log₂,Real.logb_div (by norm_num : (1:ℝ)≠0) (by norm_num : (37:ℝ)≠0),
    Real.logb_div (by norm_num : (36:ℝ)≠0) (by norm_num : (37:ℝ)≠0),Real.logb_one,zero_sub]
  nlinarith only [mul_le_mul_of_nonneg_left logs pos.le]

end
end Oddtown
