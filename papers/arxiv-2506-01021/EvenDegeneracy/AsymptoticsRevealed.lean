import EvenDegeneracy.AsymptoticsSizes

namespace EvenDegeneracy.Asymptotics
open Filter Real
open scoped Topology
noncomputable section

/-- Sizes of the early/late block unions, the revealed remainder, and its complement. -/
theorem Ready.region_sizes {b : ℝ} (pos : 0<b) (small : b<1/2) {n m kept : ℕ}
    (h : Ready b n) (side : m≤n) (lower : (n:ℝ)/8≤kept) :
    ((width b n*(m/(blocks b n+1)+1):ℕ):ℝ)≤(n:ℝ)^(2*b)/100 ∧
    ∀ A : ℕ, A≤(2*width b n+1)*(m/(blocks b n+1)+1) →
      (A:ℝ)≤(n:ℝ)^(2*b)/10 ∧ (A:ℝ)≤(kept:ℝ)^(2*b) ∧ width b n≤kept-A := by
  let z := (n:ℝ)^b
  have big : 20000≤z := h.power
  have rp : 0≤(n:ℝ) := by positivity
  have sq : (n:ℝ)^(2*b)=z^2 := by
    rw [mul_comm (2:ℝ) b,rpow_mul rp]; norm_num [z]
  have block : ((m/(blocks b n+1):ℕ):ℝ)+1≤2*z := by linarith [h.block_upper side]
  have count : 2*(width b n:ℝ)+1≤z/200 := by linarith [h.width_hi]
  have positive : 0≤z := by linarith
  have one := mul_le_mul (show (width b n:ℝ)≤z/1000 from h.width_hi) block
    (show 0≤((m/(blocks b n+1):ℕ):ℝ)+1 by positivity) (by positivity)
  have three := mul_le_mul count block (show 0≤((m/(blocks b n+1):ℕ):ℝ)+1 by positivity)
    (show 0≤z/200 by positivity)
  constructor
  · push_cast
    rw [sq]
    nlinarith
  · intro A Amax
    have Ahi : (A:ℝ)≤(2*(width b n:ℝ)+1)*(((m/(blocks b n+1):ℕ):ℝ)+1) := by exact_mod_cast Amax
    have cut : (A:ℝ)≤(n:ℝ)^(2*b)/10 := by rw [sq]; nlinarith [sq_nonneg z]
    have eight : (8:ℝ)^(2*b)≤8 := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by norm_num : 1≤(8:ℝ)) (show 2*b≤1 by linarith)
    have aux : (n:ℝ)^(2*b)≤(kept:ℝ)^(2*b)*8 := calc
      _ ≤ ((kept:ℝ)*8)^(2*b) := rpow_le_rpow rp (by linarith) (by linarith)
      _ ≤ _ := by rw [mul_rpow (by positivity) (by norm_num : 0≤(8:ℝ))]; gcongr
    have pow_le : (n:ℝ)^(2*b)≤n := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le h.one (show 2*b≤1 by linarith)
    have wlo : (width b n:ℝ)≤blocks b n := by exact_mod_cast h.width_le_blocks
    have add : (width b n:ℝ)+A≤kept := by linarith [h.blocks_small]
    have add' : width b n+A≤kept := by exact_mod_cast add
    exact ⟨cut,by linarith,by omega⟩

/-- The two small sides used in the last application of Lemma 3.16 have size η.
The ambient cardinality also satisfies the lemma's exponential upper bound. -/
theorem rectangle_size {b p : ℝ} (pos : 0<b) (small : b<1/2) (hp : 0<p) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)≤exp ((width b n:ℝ)*p^2/10) ∧
      exp (-(width b n:ℝ)*p^2/30)≤exp (-(p^2/60000*(n:ℝ)^b)) := by
  filter_upwards [eventually_ready pos small,
    exp_dominates_polynomial pos (show 0<p^2/20000 by positivity) 1] with n h poly
  have scale := mul_le_mul_of_nonneg_right h.width_lo (sq_nonneg p)
  refine ⟨le_trans (by simpa only [pow_one] using poly) (exp_le_exp.mpr ?_),exp_le_exp.mpr ?_⟩ <;>
    linarith

end
end EvenDegeneracy.Asymptotics
