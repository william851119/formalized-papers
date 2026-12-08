import EvenDegeneracy.AsymptoticsRevealed
import Mathlib.Data.Nat.Choose.Cast

namespace EvenDegeneracy.Asymptotics
open Filter Real
open scoped Topology
noncomputable section

/-- Uniform bias bound for any history and either prospective auxiliary visit count in §4. -/
def rowBias (b pstar : ℝ) (n : ℕ) : ℝ :=
  4*(n:ℝ)^2*exp (-(pstar/16*(n:ℝ)^b))

theorem Ready.grid_lower {b : ℝ} (small : b<1/2) {n m R : ℕ} (h : Ready b n)
    (side : 9*(n:ℝ)/20≤m) (reserve : m/(blocks b n+1)≤R) :
    (n:ℝ)^b/32≤((min (min (blocks b n) R) (R.choose 2):ℕ):ℝ) := by
  have z : (n:ℝ)^b/32≤((m/(blocks b n+1):ℕ):ℝ) := by
    simpa only [Nat.zero_div,Nat.sub_zero] using h.active_block (N:=0) side (by simp; positivity)
  have zR : (n:ℝ)^b/32≤R := z.trans (by exact_mod_cast reserve)
  have three : 3≤(R:ℝ) := by linarith [h.power]
  have canon : (R:ℝ)≤R.choose 2 := by rw [Nat.cast_choose_two]; nlinarith [mul_nonneg (sub_nonneg.mpr three) (Nat.cast_nonneg (α:=ℝ) R)]
  have floor : (n:ℝ)^(1-b)<(blocks b n:ℝ)+1 := Nat.lt_floor_add_one _
  have pow := rpow_le_rpow_of_exponent_le h.one (show b≤1-b by linarith)
  push_cast
  exact le_min (le_min (by linarith [h.power]) zR) (zR.trans canon)

theorem raw_error_le {b pstar : ℝ} (hp : 0≤pstar) {n r η : ℕ} (one : 1≤(n:ℝ))
    (rows : r≤(n+1)^2) (grid : (n:ℝ)^b/32≤η) :
    (r:ℝ)*exp (-2*(η:ℝ)*pstar)≤rowBias b pstar n := by
  have count : (r:ℝ)≤((n:ℝ)+1)^2 := by exact_mod_cast rows
  have poly : (r:ℝ)≤4*(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
  unfold rowBias
  exact mul_le_mul poly (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right grid hp]))
    (exp_pos _).le (by positivity)

theorem eventually_row_small {b pstar : ℝ} (pos : 0<b) (hp : 0<pstar) :
    ∀ᶠ n : ℕ in atTop, 32*(n:ℝ)*rowBias b pstar n≤1 := by
  filter_upwards [polynomial_exp pos (show 0<pstar/16 by positivity) 128 3] with n hn
  have upper : exp (-(pstar/16/2*(n:ℝ)^b))≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) (rpow_nonneg (Nat.cast_nonneg n) b)))
  apply le_trans _ (hn.trans upper)
  unfold rowBias
  exact (by ring_nf : 32*(n:ℝ)*(4*(n:ℝ)^2*exp (-(pstar/16*(n:ℝ)^b)))=128*(n:ℝ)^3*exp (-(pstar/16*(n:ℝ)^b))).le

theorem row_probabilities {n : ℕ} {ε e : ℝ} (one : 1≤(n:ℝ)) (pos : 0≤ε) (raw : ε≤e)
    (small : 32*(n:ℝ)*e≤1) :
    ε<1/4 ∧ (n:ℝ)*(2*e)≤1 ∧ (1-2*ε)⁻¹/2≤1/2+2*e ∧
    (1-2*ε)⁻¹*(1-2*ε)⁻¹≤4 := by
  have ep : 0≤e := pos.trans raw
  have huge := mul_le_mul_of_nonneg_right one ep
  have tiny : e≤1/32 := by nlinarith
  have inv : (1-2*ε)⁻¹≤(2:ℝ) := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
  have invp : 0≤(1-2*ε)⁻¹ := inv_nonneg.mpr (by linarith)
  have next : (1-2*ε)⁻¹≤1+4*ε := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0<1-2*ε)]
    nlinarith [mul_nonneg pos (show 0≤1/4-ε by linarith)]
  exact ⟨by linarith,by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) ep],
    by linarith,by nlinarith [mul_le_mul inv inv invp (by norm_num : (0:ℝ)≤2)]⟩

theorem helper_loss {b p ε : ℝ} {n m : ℕ} (hp : 0≤p) (hq : p≤1)
    (factor : (1-2*ε)⁻¹*(1-2*ε)⁻¹≤4) (active : (n:ℝ)^b/32≤m) :
    (1-2*ε)⁻¹*(1-2*ε)⁻¹*(1-p/2)^m≤4*exp (-(p/64*(n:ℝ)^b)) := by
  have power : (1-p/2)^m≤exp (-(p/64*(n:ℝ)^b)) := calc
    _ ≤ (exp (-p/2))^m := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-p/2)]) _
    _ = exp ((m:ℝ)*(-p/2)) := (exp_nat_mul _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left active hp])
  exact mul_le_mul factor power (pow_nonneg (by linarith) _) (by norm_num)

end
end EvenDegeneracy.Asymptotics


