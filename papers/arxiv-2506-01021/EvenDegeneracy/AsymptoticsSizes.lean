import EvenDegeneracy.Asymptotics

namespace EvenDegeneracy.Asymptotics
open Filter Real
open scoped Topology
noncomputable section

structure Ready (b : ℝ) (n : ℕ) : Prop where
  one : 1≤(n:ℝ)
  power : 20000≤(n:ℝ)^b
  many : 10≤blocks b n
  width_lo : (n:ℝ)^b/2000≤width b n
  width_hi : (width b n:ℝ)≤(n:ℝ)^b/1000
  width_le_blocks : width b n≤blocks b n
  blocks_hi : (blocks b n:ℝ)≤(n:ℝ)^(1-b)
  blocks_small : (blocks b n:ℝ)≤n/64
  window_small : window b n≤n/64

theorem eventually_ready {b : ℝ} (pos : 0<b) (small : b<1/2) :
    ∀ᶠ n : ℕ in atTop, Ready b n := by
  have σ := power_sublinear (show 1-b<1 by linarith)
  have ω := window_sublinear small
  filter_upwards [(power_grows pos).eventually_ge_atTop 20000,eventually_ge_atTop (1:ℕ),
    σ.eventually_lt_const (show (0:ℝ)<1/64 by norm_num),
    ω.eventually_lt_const (show (0:ℝ)<1/64 by norm_num)] with n pow hn sub win
  have one : 1≤(n:ℝ) := by exact_mod_cast hn
  have np : 0<(n:ℝ) := by linarith
  have larger := rpow_le_rpow_of_exponent_le one (show b≤1-b by linarith)
  have hi : (blocks b n:ℝ)≤(n:ℝ)^(1-b) := Nat.floor_le (by positivity)
  have lo : (n:ℝ)^(1-b)<(blocks b n:ℝ)+1 := Nat.lt_floor_add_one _
  have wlo : (n:ℝ)^b/1000<(width b n:ℝ)+1 := Nat.lt_floor_add_one _
  have whi : (width b n:ℝ)≤(n:ℝ)^b/1000 := Nat.floor_le (by positivity)
  exact ⟨one,pow,by exact_mod_cast (by linarith : (10:ℝ)≤blocks b n),
    by linarith,whi,by exact_mod_cast (by linarith : (width b n:ℝ)≤blocks b n),
    hi,by linarith [(div_lt_iff₀ np).mp (show (n:ℝ)^(1-b)/n<1/64 from sub)],
    by linarith [(div_lt_iff₀ np).mp win]⟩

theorem width_grows {b : ℝ} (pos : 0<b) (small : b<1/2) :
    Tendsto (width b) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ready pos small,(power_grows pos).eventually_ge_atTop (2000*(k:ℝ))] with n ready pow
  exact_mod_cast (by linarith [ready.width_lo] : (k:ℝ)≤width b n)

theorem complement_power {b : ℝ} {n : ℕ} (pos : 0<(n:ℝ)) :
    (n:ℝ)^b*(n:ℝ)^(1-b)=n := by
  rw [←rpow_add pos,show b+(1-b)=1 by ring,rpow_one]

theorem Ready.balanced_side {b : ℝ} {n a u w : ℕ} (h : Ready b n)
    (total : n=a+u+w) (balanced : |(u:ℝ)-w|≤1) (revealed : (a:ℝ)≤(n:ℝ)^(2*b)) :
    9*(n:ℝ)/20≤w := by
  have eq : (n:ℝ)=a+u+w := by exact_mod_cast total
  have ws := h.window_small
  unfold window at ws
  linarith [(abs_le.mp balanced).2,rpow_nonneg (show 0≤(n:ℝ) by positivity) (3/4)]

theorem Ready.prefix_size {b : ℝ} {n N : ℕ} (h : Ready b n)
    (range : (N:ℝ)≤n/4+window b n) : (N:ℝ)≤n/3 := by linarith [h.window_small]

theorem Ready.terminal_size {b : ℝ} {n N : ℕ} (h : Ready b n)
    (range : |(N:ℝ)-n/4|≤window b n) :
    (n:ℝ)/8≤N ∧ blocks b n≤N ∧ 2*width b n≤N ∧ 2*blocks b n<N-width b n+1 := by
  have lo := (abs_le.mp range).1
  have w : (width b n:ℝ)≤blocks b n := by exact_mod_cast h.width_le_blocks
  have sep : (2:ℝ)*(blocks b n:ℝ)+width b n≤N := by linarith [h.window_small,h.blocks_small]
  have sep' : 2*blocks b n+width b n≤N := by exact_mod_cast sep
  have wnat := h.width_le_blocks
  exact ⟨by linarith [h.window_small],by omega,by omega,by omega⟩

/-- Every block has width at most n^b+1, including the reserved block. -/
theorem Ready.block_upper {b : ℝ} {n m : ℕ} (h : Ready b n) (side : m≤n) :
    (m/(blocks b n+1):ℕ)≤(n:ℝ)^b := by
  have np : 0<(n:ℝ) := lt_of_lt_of_le zero_lt_one h.one
  have q : (((blocks b n:ℝ)+1)*(m/(blocks b n+1):ℕ):ℝ)≤m := by
    exact_mod_cast Nat.mul_div_le m (blocks b n+1)
  have lt : (n:ℝ)^(1-b)<(blocks b n:ℝ)+1 := Nat.lt_floor_add_one _
  have p := mul_le_mul_of_nonneg_right lt.le (rpow_nonneg np.le b)
  have eq := complement_power (b:=b) np
  have sn : (m:ℝ)≤n := by exact_mod_cast side
  apply le_of_mul_le_mul_left _ (show 0<(blocks b n:ℝ)+1 by positivity)
  linarith [mul_comm ((n:ℝ)^(1-b)) ((n:ℝ)^b)]

/-- Even late in a good prefix the next tested block retains at least n^b/32 vertices. -/
theorem Ready.active_block {b : ℝ} {n m N : ℕ} (h : Ready b n)
    (side : 9*(n:ℝ)/20≤m) (used : (N:ℝ)≤n/3) :
    (n:ℝ)^b/32 ≤ ((m/(blocks b n+1)-N/blocks b n:ℕ):ℝ) := by
  let s := blocks b n
  let x := m/(s+1)
  let y := N/s
  have sp : 0<s := by have := h.many; dsimp [s]; omega
  have sr : (10:ℝ)≤s := by exact_mod_cast h.many
  have np : 0<(n:ℝ) := lt_of_lt_of_le zero_lt_one h.one
  have hq : m≤(s+1)*x+(s+1) := by
    calc
      m = (s+1)*x+m%(s+1) := (Nat.div_add_mod m (s+1)).symm
      _ ≤ _ := Nat.add_le_add_left (Nat.mod_lt m (show 0<s+1 by omega)).le _
  have q : (m:ℝ)≤((s:ℝ)+1)*((x:ℝ)+1) := by
    rw [mul_add,mul_one]
    exact_mod_cast hq
  have ry : (s:ℝ)*(y:ℝ)≤N := by exact_mod_cast Nat.mul_div_le N s
  have lx : ((s:ℝ)+1)*((x:ℝ)+1)≤(11/10)*(s:ℝ)*((x:ℝ)+1) := by
    gcongr
    linarith
  have prod := mul_le_mul_of_nonneg_left h.blocks_hi (rpow_nonneg np.le b)
  have prod' : (n:ℝ)^b*(s:ℝ)≤n := (le_trans prod (complement_power (b:=b) np).le)
  have enough : 32*(s:ℝ)≤(s:ℝ)*(n:ℝ)^b := by
    have := h.power
    rw [mul_comm 32]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have cast : (x:ℝ)-(y:ℝ)≤((x-y:ℕ):ℝ) := by
    by_cases hy : y≤x
    · rw [Nat.cast_sub hy]
    · have hxy : (x:ℝ)≤y := by exact_mod_cast le_of_not_ge hy
      exact le_trans (sub_nonpos.mpr hxy) (Nat.cast_nonneg _)
  change _ ≤ ((x-y:ℕ):ℝ)
  apply le_trans _ cast
  apply le_of_mul_le_mul_left _ (show 0<(s:ℝ) by exact_mod_cast sp)
  linarith [mul_comm ((n:ℝ)^b) (s:ℝ)]

end
end EvenDegeneracy.Asymptotics
