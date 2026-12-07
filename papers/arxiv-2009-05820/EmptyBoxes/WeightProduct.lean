import EmptyBoxes.Averaging
import EmptyBoxes.Shaving
import EmptyBoxes.WeightFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace EmptyBoxes
open Real Finset
open scoped Classical
noncomputable section
variable {d n : ℕ}

/-- On a nonzero radius where the cap is inactive, the logarithmic
weight is d times the logarithm of the relative radius. -/
private theorem weight_at_radius (hn : 0<n) {δ : ℝ} (hδ : 0<δ) {T : ℝ} (x : Point d)
    (hx : 0<‖x‖) (inside : ‖x‖≤δ) (above : T≤radialParameter n x) :
    logWeight ((n:ℝ)*(2*δ)^d) T (radialParameter n x) = (d:ℝ)*(log δ-log ‖x‖) := by
  have zero : (0:ℝ)<n := by exact_mod_cast hn
  have inR : radialParameter n x≤(n:ℝ)*(2*δ)^d := by
    unfold radialParameter
    gcongr
  rw [logWeight,if_pos inR,max_eq_right above,radialParameter,
    Real.log_div (by positivity) (by positivity),
    Real.log_mul zero.ne' (by positivity),Real.log_mul zero.ne' (by positivity),
    Real.log_pow,Real.log_pow,Real.log_mul (by norm_num) hδ.ne',
    Real.log_mul (by norm_num) hx.ne']
  ring

/-- The product in Lemma 4 is an exponential of the sum in (2).
The cap hypothesis includes both the uncapped and the capped weight. -/
theorem weight_product (hd : 0<d) (hn : 0<n) (P : Finset (Point d)) (t : Point d)
    (avoid : t∉P) {δ T : ℝ} (hδ : 0<δ)
    (above : ∀ p∈P, T≤radialParameter n (p-t)) :
    (∏ p∈P.filter (fun p => ‖p-t‖≤δ), Real.sqrt (‖p-t‖/δ)) =
      exp (-(∑ p∈P, logWeight ((n:ℝ)*(2*δ)^d) T (radialParameter n (p-t)))/(2*d)) := by
  classical
  let w (p : Point d) := logWeight ((n:ℝ)*(2*δ)^d) T (radialParameter n (p-t))
  let Q := P.filter (fun p => ‖p-t‖≤δ)
  have outside (p : Point d) (h : ¬‖p-t‖≤δ) : w p=0 := by
    have greater : (n:ℝ)*(2*δ)^d < radialParameter n (p-t) :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left (lt_of_not_ge h) (by norm_num)) (by positivity) hd.ne')
        (by exact_mod_cast hn)
    exact if_neg (not_le_of_gt greater)
  have sumQ : ∑ p∈Q,w p=∑ p∈P,w p := by
    apply sum_subset (filter_subset _ _)
    intro p hp h
    exact outside p (fun le => h (mem_filter.mpr ⟨hp,le⟩))
  change _=exp (-(∑ p∈P,w p)/(2*d))
  rw [←sumQ,←sum_neg_distrib,sum_div,Real.exp_sum]
  apply prod_congr rfl
  intro p hp
  obtain ⟨pm,inside⟩ := mem_filter.mp hp
  have ne : p≠t := fun eq => avoid (eq ▸ pm)
  have hx : 0<‖p-t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  rw [show w p=_ from weight_at_radius hn hδ (p-t) hx inside (above p pm),
    Real.sqrt_eq_rpow,Real.rpow_def_of_pos (div_pos hx hδ),Real.log_div hx.ne' hδ.ne']
  congr 1
  field_simp
  ring

/-- The small total weight excludes every radius below the positive cap. -/
theorem cap_inactive (P : Finset (Point d)) (t : Point d) {T R : ℝ} (tr : T≤R) (t0 : 0≤T)
    (small : (∑ p∈P, logWeight R T (radialParameter n (p-t))) < log (R/T)) :
    ∀ p∈P, T≤radialParameter n (p-t) := by
  intro p hp
  by_contra! low
  have eq : logWeight R T (radialParameter n (p-t))=log (R/T) := by
    simp [logWeight,low.le.trans tr,max_eq_left low.le]
  have single := Finset.single_le_sum (s:=P)
    (f:=fun q => logWeight R T (radialParameter n (q-t)))
    (fun q _ => logWeight_nonneg t0 tr _) hp
  linarith

end
end EmptyBoxes
