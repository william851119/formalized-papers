import VertexMinor.DenseTheorem
import VertexMinor.SparseUniversal

namespace VertexMinor
open Real Filter Finset EvenDegeneracy.Random
open scoped Classical Topology
noncomputable section

private theorem regime_overlap : ∀ᶠ n : ℕ in atTop,
    100*log n/sqrt n≤(n:ℝ)^(-(1/3:ℝ))/2 := by
  have logSmall := (isLittleO_log_rpow_atTop (r:=1/6) (by norm_num)).bound (by norm_num : (0:ℝ)<1/200)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually logSmall,eventually_ge_atTop (1:ℕ)] with n bound hn
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn
  have np : 0<(n:ℝ) := by linarith
  change ‖log (n:ℝ)‖≤(1/200:ℝ)*‖(n:ℝ)^(1/6:ℝ)‖ at bound
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg n1),abs_of_nonneg (rpow_nonneg np.le _)] at bound
  apply (div_le_iff₀ (sqrt_pos.mpr np)).mpr
  rw [sqrt_eq_rpow,div_mul_eq_mul_div,←rpow_add np,show -(1/3:ℝ)+1/2=1/6 by norm_num]
  linarith

/-- Both laws share a quantitative error bound diverging away from the critical window. -/
theorem all_regime_bound : ∀ᶠ n : ℕ in atTop, ∀p : ℝ, (hp : 0≤p) → (hh : p≤1/2) →
    1≤p*sqrt n → let k := ⌊p*sqrt n/100⌋₊
    let low := 1-2*exp (-(p*sqrt n)/200)
    low ≤ prob (graphLaw (Fin n) p hp (by linarith)) (fun G=>Universal G k) ∧
    low ≤ prob (graphLaw (Fin n) (1-p) (by linarith) (by linarith)) (fun G=>Universal G k) := by
  filter_upwards [theorem1_3,theorem1_4,regime_overlap,eventually_ge_atTop (1:ℕ)] with n dense sparse overlap one
  intro p hp hh large k low
  have n1 : (1:ℝ)≤n := by exact_mod_cast one
  have np : 0<(n:ℝ) := by linarith
  have rt : 1≤sqrt n := by simpa using sqrt_le_sqrt n1
  have sq := sq_sqrt np.le
  have cut : min p (1-p)=p := min_eq_left (by linarith)
  have rev : min (1-p) (1-(1-p))=p := by rw [sub_sub_cancel,min_eq_right (by linarith)]
  have kp : (k:ℝ)≤p*sqrt n/100 := Nat.floor_le (by positivity)
  by_cases middle : 100*log n/sqrt n≤p
  · have first := dense p hp (by linarith) (by rwa [cut]) k (by rwa [cut])
    have other := dense (1-p) (by linarith) (by linarith) (by rwa [rev]) k (by rwa [rev])
    rw [cut] at first
    rw [rev] at other
    have ll : 1/2≤log 2 := by
      have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
      rw [log_inv] at h
      norm_num at h
      linarith
    have pb : (2:ℝ)^(-p^2*n/100)≤exp (-(p*sqrt n)/200) := by
      rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      apply exp_le_exp.mpr
      have eq : (p*sqrt n)^2=p^2*n := by rw [mul_pow,sq]
      have h1 : p*sqrt n≤p^2*n := by nlinarith [sq_nonneg (p*sqrt n-1)]
      nlinarith [mul_nonneg (show 0≤p^2*n by positivity) (show 0≤log 2-1/2 by linarith)]
    have le : low≤1-(2:ℝ)^(-p^2*n/100) := by dsimp [low]; linarith [exp_pos (-(p*sqrt n)/200)]
    exact ⟨le.trans first,le.trans other⟩
  · have ps : 0<p := by by_contra! h; have := mul_nonpos_of_nonpos_of_nonneg h (sqrt_nonneg n); linarith
    have pu : p<1 := by linarith
    have events := sparse p ps pu ((div_le_iff₀ (sqrt_pos.mpr np)).mpr large) ((le_of_not_ge middle).trans overlap)
    have floorle : k≤⌊p*sqrt n⌋₊ := Nat.floor_mono (by linarith)
    have room : ⌊p*sqrt n⌋₊ ≤ n := by
      have h := Nat.floor_le (mul_nonneg hp (sqrt_nonneg n))
      have sqrt_le : sqrt n≤n := by nlinarith [mul_nonneg (sqrt_nonneg (n:ℝ)) (sub_nonneg.mpr rt)]
      have fit := mul_le_mul hh sqrt_le (sqrt_nonneg _) (by norm_num : (0:ℝ)≤1/2)
      exact_mod_cast (show (⌊p*sqrt n⌋₊:ℝ)≤n by linarith)
    have down (G : SimpleGraph (Fin n)) (h : Universal G ⌊p*sqrt n⌋₊) : Universal G k :=
      universal_down_closed G h floorle (by simpa using room)
    have bound : low≤1-2*exp (-p*n/200) := by
      dsimp [low]
      have sqle : sqrt n≤n := by nlinarith [mul_nonneg (sqrt_nonneg (n:ℝ)) (sub_nonneg.mpr rt)]
      have h := exp_le_exp.mpr (show -p*n/200≤ -(p*sqrt n)/200 by nlinarith [mul_le_mul_of_nonneg_left sqle hp])
      linarith
    exact ⟨bound.trans (events.1.trans (prob_mono _ _ _ down)),bound.trans (events.2.trans (prob_mono _ _ _ down))⟩

/-- Conjecture 1.2. For p√n tending to infinity and 0≤p≤1/2, the explicit choice
k=floor(p√n/100) is eventually at least p√n/200, and both probabilities tend to one. -/
theorem conjecture1_2 (p : ℕ→ℝ) (nonneg : ∀n,0≤p n) (half : ∀n,p n≤1/2)
    (large : Tendsto (fun n:ℕ=>p n*sqrt n) atTop atTop) :
    let k (n : ℕ) := ⌊p n*sqrt n/100⌋₊
    (∀ᶠ n : ℕ in atTop, p n*sqrt n/200≤k n) ∧
    Tendsto (fun n:ℕ=>prob (graphLaw (Fin n) (p n) (nonneg n) (by linarith [half n])) (fun G=>Universal G (k n))) atTop (𝓝 1) ∧
    Tendsto (fun n:ℕ=>prob (graphLaw (Fin n) (1-p n) (by linarith [half n]) (by linarith [nonneg n])) (fun G=>Universal G (k n))) atTop (𝓝 1) := by
  intro k
  have lim : Tendsto (fun n:ℕ=>-(p n*sqrt n)/200) atTop atBot := by
    simpa [div_eq_mul_inv,neg_mul,mul_neg] using large.atTop_mul_const_of_neg (by norm_num : -(200:ℝ)⁻¹<0)
  have low : Tendsto (fun n:ℕ=>1-2*exp (-(p n*sqrt n)/200)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((tendsto_exp_atBot.comp lim).const_mul 2)
  have both := all_regime_bound.and (large.eventually_ge_atTop 1)
  refine ⟨?_,?_,?_⟩
  · filter_upwards [large.eventually_ge_atTop 200] with n hn
    have h := Nat.lt_floor_add_one (p n*sqrt n/100)
    change 200≤p n*sqrt n at hn
    dsimp only [k]
    linarith
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds _ (Eventually.of_forall (fun _=>prob_le_one ..))
    filter_upwards [both] with n h
    exact (h.1 (p n) (nonneg n) (half n) h.2).1
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds _ (Eventually.of_forall (fun _=>prob_le_one ..))
    filter_upwards [both] with n h
    exact (h.1 (p n) (nonneg n) (half n) h.2).2

end
end VertexMinor
