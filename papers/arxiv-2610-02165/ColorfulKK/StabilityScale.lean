import ColorfulKK.CellSupports

namespace ColorfulKK.Stability
open Real
noncomputable section

/-- The square-root form of the source threshold, in natural entropy units. -/
structure Scale (r : ℕ) (ε : ℝ) : Prop where
  colors : 3≤r
  nonneg : 0≤ε
  tiny : sqrt ε*(r:ℝ)^8≤1/10^12

namespace Scale
variable {r : ℕ} {ε : ℝ} (h : Scale r ε)
include h
theorem cast : (3:ℝ)≤r := by exact_mod_cast h.colors
theorem power (n : ℕ) (hn : n≤8) : sqrt ε*(r:ℝ)^n≤1/10^12 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [h.cast] : 1≤(r:ℝ)) hn) (sqrt_nonneg _)).trans h.tiny
theorem root_small : sqrt ε≤1/10^12 := by simpa using h.power 0 (by decide)
theorem error_le_root : ε≤sqrt ε := by nlinarith [sq_sqrt h.nonneg,h.root_small,sqrt_nonneg ε]
theorem half : ε≤1/2 := by linarith [h.error_le_root,h.root_small]
theorem root_half : sqrt (ε/2)≤sqrt ε := sqrt_le_sqrt (by linarith [h.nonneg])
theorem palette : sqrt ((4*((r:ℝ)-2)*((r:ℝ)-1)*ε)/2)≤2*r*sqrt ε := by
  have c := h.cast
  apply (sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt h.nonneg]
  nlinarith [mul_nonneg h.nonneg (show 0≤(r:ℝ)^2+3*r-2 by nlinarith [sq_nonneg (r:ℝ)])]
omit h in
theorem from_slack (hr : 3≤r) (zero : 0≤ε) (tiny : ε≤1/(10^24*(r:ℝ)^16)) : Scale r ε := by
  have c : (3:ℝ)≤r := by exact_mod_cast hr
  refine ⟨hr,zero,?_⟩
  have t := (le_div_iff₀ (by positivity : (0:ℝ)<10^24*(r:ℝ)^16)).mp tiny
  have sq : (sqrt ε*(r:ℝ)^8)^2=ε*(r:ℝ)^16 := by rw [mul_pow,sq_sqrt zero,←pow_mul]
  have u : (sqrt ε*(r:ℝ)^8)^2≤(1/10^12:ℝ)^2 := by rw [sq]; linarith
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp u
end Scale
end
end ColorfulKK.Stability

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture Finset Real Stability
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (Ω G))
variable (sym : G.Symmetric P) (s : Scale r (slack G P))
include sym s

theorem first_weight_bounds : (1:ℝ)/(2*(r:ℝ)^2)≤(fullWeights G P).mass 0 ∧ (fullWeights G P).mass 0≤1/2 := by
  have cast := s.cast
  have pos : 0<((r:ℝ)-1)^2 := by exact sq_pos_of_pos (by linarith)
  have posr : 0<(r:ℝ)^2 := by positivity
  have est := abs_le.mp (lemma6_5c G P s.colors sym s.half).1
  have cap := s.power 2 (by decide)
  have e2 := (mul_le_mul_of_nonneg_right s.error_le_root posr.le).trans cap
  constructor
  · have low : 1/(r:ℝ)^2≤1/((r:ℝ)-1)^2 := one_div_le_one_div_of_le pos (by nlinarith)
    have step : 4*slack G P≤1/(2*(r:ℝ)^2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have id : 1/(r:ℝ)^2=2*(1/(2*(r:ℝ)^2)) := by field_simp
    linarith
  · have inv : 1/((r:ℝ)-1)^2≤1/4 := (div_le_div_iff₀ pos (by norm_num)).mpr (by nlinarith)
    linarith [s.error_le_root,s.root_small]

theorem goodError_bound : goodError G P ≤ 12*(r:ℝ)^2*sqrt (slack G P) := by
  have wp := (first_weight_bounds G P sym s).1
  have c := s.cast
  have Rp : 0<2*(r:ℝ)^2 := by positivity
  have wpos := lt_of_lt_of_le (one_div_pos.mpr Rp) wp
  have recip := (div_le_iff₀ Rp).mp wp
  have tr : 2*sqrt (slack G P/2)/(fullWeights G P).mass 0≤4*(r:ℝ)^2*sqrt (slack G P) := by
    apply (div_le_iff₀ wpos).mpr
    nlinarith [s.root_half,mul_le_mul_of_nonneg_right recip (sqrt_nonneg (slack G P))]
  unfold goodError companionError paletteError
  have sr := sqrt_nonneg (slack G P)
  nlinarith [s.palette,s.root_half,mul_nonneg sr (show 0≤(r:ℝ)^2-1 by nlinarith),
    mul_nonneg sr (show 0≤(r:ℝ)^2-r by nlinarith)]

theorem goodError_small (i : Fin 3) (a : Ω G) : goodError G P<((marks G i a).card:ℝ)⁻¹ := by
  have c := s.cast
  have n := (marks_nonempty G s.colors i a).card_pos
  have bound : (marks G i a).card≤r^2 := by
    rw [marks_card]; fin_cases i
    · change 1≤r^2; nlinarith [s.colors]
    · change r-2≤r^2; nlinarith [s.colors,Nat.sub_le r 2]
    · exact (Nat.mul_le_mul (Nat.sub_le r 1) (Nat.sub_le r 2)).trans_eq (sq r).symm
  have boundR : ((marks G i a).card:ℝ)≤(r:ℝ)^2 := by exact_mod_cast bound
  apply lt_of_lt_of_le _ (inv_anti₀ (by exact_mod_cast n) boundR)
  rw [←one_div]; apply (lt_div_iff₀ (by positivity)).mpr
  have e := mul_le_mul_of_nonneg_right (goodError_bound G P sym s) (sq_nonneg (r:ℝ))
  nlinarith [s.power 4 (by decide)]

end
end ColorfulKK.Triangle
