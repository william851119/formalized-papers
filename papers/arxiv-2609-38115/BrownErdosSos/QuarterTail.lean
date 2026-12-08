import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace BrownErdosSos.Packing
noncomputable section

/-- The fourth root used for the relative error in the auxiliary degrees. -/
def quarterRoot (n : ℕ) : ℝ := Real.sqrt (Real.sqrt n)

theorem quarterRoot_pos {n : ℕ} (hn : 0<n) : 0<quarterRoot n :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn))

theorem quarterRoot_power (n a : ℕ) : quarterRoot n^(4*a)=(n:ℝ)^a := by
  have eq : quarterRoot n^4=(n:ℝ) := by
    rw [show 4=2*2 from rfl,pow_mul,quarterRoot,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [pow_mul,eq]

/-- A lower estimate for the injection count once n is at least twice the seed size. -/
theorem desc_lower {n m t : ℕ} (tm : t≤m) (large : 2*m≤n) :
    ((n:ℝ)/2)^(m-t)≤((n-t).descFactorial (m-t):ℝ) := by
  have le : n≤2*(n-t+1-(m-t)) := by omega
  have base : (n:ℝ)/2≤(n-t+1-(m-t):ℕ) := by
    have cast : (n:ℝ)≤2*(n-t+1-(m-t):ℕ) := by exact_mod_cast le
    linarith
  apply (pow_le_pow_left₀ (by positivity) base _).trans
  exact_mod_cast Nat.pow_sub_le_descFactorial (n-t) (m-t)

/-- A 4a-th moment with a two-a vertex deficit gives a tail of order n⁻ᵃ
at relative error n⁻¹ᐟ⁴. -/
theorem quarter_tail {n b a k : ℕ} (posN : 0<n) (posB : 0<b)
    (keq : k=4*a*b-2*a) {P D c C : ℝ} (posC : 0<c) (prob : 0≤P)
    (low : c*(n:ℝ)^b≤D) (moment : P*(D/quarterRoot n)^(4*a)≤C*(n:ℝ)^k) :
    P≤(C/c^(4*a))/(n:ℝ)^a := by
  have nn : (0:ℝ)<n := by exact_mod_cast posN
  have qq := quarterRoot_pos posN
  have enough : 2*a≤4*a*b := by nlinarith [Nat.mul_le_mul_left (4*a) posB]
  have ex : b*(4*a)=k+a+a := by rw [Nat.mul_comm]; omega
  have power : (c*(n:ℝ)^b/quarterRoot n)^(4*a)=c^(4*a)*(n:ℝ)^k*(n:ℝ)^a := by
    rw [div_pow,mul_pow,←pow_mul,quarterRoot_power,ex,pow_add,pow_add]
    field_simp
  have hpow := pow_le_pow_left₀ (by positivity : 0≤c*(n:ℝ)^b/quarterRoot n)
    (div_le_div_of_nonneg_right low qq.le) (4*a)
  rw [power] at hpow
  have all := (mul_le_mul_of_nonneg_left hpow prob).trans moment
  apply (le_div_iff₀ (pow_pos nn _)).mpr
  apply (le_div_iff₀ (pow_pos posC _)).mpr
  exact (mul_le_mul_iff_left₀ (pow_pos nn k)).mp (by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using all)

end
end BrownErdosSos.Packing
