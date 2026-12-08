import NearlyEven.GraphTransfer
import NearlyEven.ScalarDecay

namespace NearlyEven
open Finset EvenDegeneracy EvenDegeneracy.Random CliquePowers.Entropy Real Filter
open scoped Topology
noncomputable section

private theorem rate_shift {n : ℕ} (hn : 18≤n) : Scalar.R n≤2*Scalar.R (n-2) := by
  let m := n-2
  have big : 16≤m := by dsimp [m]; omega
  have pos : 0<Scalar.L m := zero_lt_one.trans_le (Scalar.one_le_L big)
  have mp : 1<(m:ℝ) := by exact_mod_cast (show 1<m by omega)
  have mn : (m:ℝ)≤n := Nat.cast_le.mpr (Nat.sub_le ..)
  have grow : Scalar.L m≤Scalar.L n := log_le_log (log_pos mp) (log_le_log (by linarith) mn)
  have size : (n:ℝ)≤2*(m:ℝ) := by exact_mod_cast (show n≤2*m by dsimp [m]; omega)
  calc
    Scalar.R n ≤ (n:ℝ)/Scalar.L m := div_le_div_of_nonneg_left (Nat.cast_nonneg _) pos grow
    _ ≤ _ := by rw [Scalar.R,←mul_div_assoc]; exact div_le_div_of_nonneg_right size pos.le

private theorem power_exp {p : ℝ} (hp : 0≤p) (n : ℕ) :
    p^n ≤ exp (-((1-p)*n)) := by
  have bound : p≤exp (-(1-p)) := by linarith [add_one_le_exp (-(1-p))]
  calc
    _ ≤ exp (-(1-p))^n := pow_le_pow_left₀ hp bound n
    _ = _ := by rw [←exp_nat_mul]; congr 1; ring

/-- The finite prefix bound and Proposition 2.10 give the source's rate on
the actual independent-edge graph law, absorbing the shift and all constants. -/
theorem graph_upper_of_decay {p c : ℝ} (hp : 0<p) (hq : p<1) (cp : 0<c) {N : ℕ}
    (decay : ∀m≥N,failureRate p m≤exp (-(c*(m:ℝ)/log (log m)))) :
    ∃k : ℝ,0<k ∧ ∀ᶠ n : ℕ in atTop,
      prob (graphLaw (Fin n) p hp.le hq.le) (fun G=>¬EvenDegenerate G)
        ≤ exp (-(k*(n:ℝ)/log (log n))) := by
  let q := min p (1-p)
  let k := min q c/4
  have qp : 0<q := lt_min hp (sub_pos.mpr hq)
  have kp : 0<k := div_pos (lt_min qp cp) (by norm_num)
  refine ⟨k,kp,?_⟩
  filter_upwards [eventually_ge_atTop (max 18 (N+2)),
    Scalar.R_grows.eventually_ge_atTop (log 4/k)] with n large high
  have n18 : 18≤n := (le_max_left ..).trans large
  have nN : N≤n-2 := by have := (le_max_right ..).trans large; omega
  have rr := Scalar.rate_bounds (show 16≤n by omega)
  have shift := rate_shift n18
  have mR : 0≤Scalar.R (n-2) := zero_le_one.trans (Scalar.rate_bounds (show 16≤n-2 by omega)).1
  have d1 := (min_le_left q c)
  have d2 := (min_le_right q c)
  have kq : 4*k≤q := by dsimp [k]; linarith
  have kc : 4*k≤c := by dsimp [k]; linarith
  have R0 := zero_le_one.trans rr.1
  have time : Scalar.R n≤2*((n-1:ℕ):ℝ) := rr.2.trans (by exact_mod_cast (show n≤2*(n-1) by omega))
  have rates (z : ℝ) (z0 : 0≤z) (zq : q≤1-z) : z^(n-1)≤exp (-(2*k*Scalar.R n)) := by
    refine (power_exp z0 _).trans (exp_le_exp.mpr ?_)
    nlinarith only [mul_le_mul_of_nonneg_left time (by positivity : 0≤2*k),
      mul_le_mul_of_nonneg_right (kq.trans zq) (Nat.cast_nonneg (n-1))]
  have f := decay (n-2) nN
  change failureRate p (n-2) ≤ exp (-(c*↑(n-2:ℕ)/Scalar.L (n-2))) at f
  rw [mul_div_assoc] at f
  have f' : failureRate p (n-2)≤exp (-(2*k*Scalar.R n)) := f.trans (exp_le_exp.mpr (by
    change -(c*Scalar.R (n-2))≤_
    nlinarith only [mul_le_mul_of_nonneg_left shift (by positivity : 0≤2*k),mul_le_mul_of_nonneg_right kc mR]))
  have absorb : 4≤exp (k*Scalar.R n) := by
    rw [←log_le_iff_le_exp (by norm_num : (0:ℝ)<4)]
    exact (div_le_iff₀ kp).mp high |>.trans_eq (mul_comm ..)
  have h := Prefix.graph_transfer (⟨0,by omega⟩ : Fin n) hp.le hq.le
  simp only [Fintype.card_fin] at h
  have first := rates p hp.le (min_le_right ..)
  have second := rates (1-p) (sub_nonneg.mpr hq.le) (by dsimp [q]; linarith [min_le_left p (1-p)])
  calc
    _ ≤ _ := h
    _ ≤ 4*exp (-(2*k*Scalar.R n)) := by linarith
    _ ≤ exp (k*Scalar.R n)*exp (-(2*k*Scalar.R n)) := mul_le_mul_of_nonneg_right absorb (exp_pos _).le
    _ = _ := by rw [←exp_add]; congr 1; change _= -(k*(n:ℝ)/Scalar.L n); unfold Scalar.R; ring

theorem graph_upper_of_recursion {p : ℝ} (hp : 0<p) (hq : p<1)
    (rec : Scalar.Recurrence (failureRate p) (min p (1-p)))
    (strict : ∀ᶠ n in atTop,failureRate p n<1) :
    ∃k : ℝ,0<k ∧ ∀ᶠ n : ℕ in atTop,
      prob (graphLaw (Fin n) p hp.le hq.le) (fun G=>¬EvenDegenerate G)
        ≤ exp (-(k*(n:ℝ)/log (log n))) := by
  obtain ⟨B,base⟩ := eventually_atTop.mp strict
  obtain ⟨c,cp,decay⟩ := Scalar.proposition2_10 (lt_min hp (sub_pos.mpr hq))
    ((min_le_left p (1-p)).trans_lt hq) (fun n=>⟨failureRate_nonneg ..,failureRate_le_one ..⟩)
    rec (le_max_left 16 B) (fun n hn=>base n ((le_max_right ..).trans hn))
  exact graph_upper_of_decay hp hq cp decay

end
end NearlyEven
