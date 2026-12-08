import BrownErdosSos.Densities
import BrownErdosSos.QuarterTail
import Mathlib.Tactic.Positivity

namespace BrownErdosSos.Packing.Thin
open Finset Filter
open scoped Topology
noncomputable section

def fraction (η : ℝ) (D : ℕ) (K : ℝ) := (1-2*η)*(D:ℝ)/K

/-- Lose at most one half in the elementary lower estimate on the binomial coefficient. -/
theorem choose_scale (t : ℕ) : ∀ᶠ n : ℕ in atTop,(n:ℝ)^t ≤ (2*t.factorial:ℝ)*(n.choose t:ℝ) := by
  have h : 1/(2*t.factorial:ℝ)<1/(t.factorial:ℝ) := by
    have pos : (0:ℝ)<t.factorial := by positivity
    field_simp; linarith
  filter_upwards [(choose_density_limit t).eventually_const_lt h,eventually_gt_atTop (0:ℕ)] with n cap pos
  have h' := (lt_div_iff₀ (by positivity)).mp cap
  have f : (0:ℝ)<t.factorial := by positivity
  change 1/(2*t.factorial:ℝ)*(n:ℝ)^t<(n.choose t:ℝ) at h'
  field_simp at h'
  linarith

theorem scaled_degree {η K R : ℝ} {D : ℕ} (pos : 0<η) (small : η≤1/8) (kp : 0<K)
    (up : R≤(1+η)*K) : R*fraction η D K + η*D ≤ D := by
  have nonneg : 0≤(1-2*η)*(D:ℝ) := mul_nonneg (by linarith) (by positivity)
  have h := mul_le_mul_of_nonneg_right up (div_nonneg nonneg kp.le)
  have eq : (1+η)*K*fraction η D K=(1+η)*(1-2*η)*D := by dsimp [fraction]; field_simp
  change R*fraction η D K≤(1+η)*K*fraction η D K at h
  rw [eq] at h
  nlinarith [mul_nonneg (sq_nonneg η) (Nat.cast_nonneg (α:=ℝ) D)]

theorem raw_plentiful {η K R B N J : ℝ} {D : ℕ} (pos : 0<η) (small : η≤1/8) (kp : 0<K)
    (n0 : 0≤N) (blue : (1-η)*N≤B) (count : B*((1-η)*K)≤R*J) :
    (1-4*η)*N*D≤R*fraction η D K*J := by
  have f0 : 0≤fraction η D K := div_nonneg (mul_nonneg (by linarith) (by positivity)) kp.le
  have b := mul_le_mul_of_nonneg_right blue (mul_nonneg (by linarith : 0≤1-η) kp.le)
  have c := mul_le_mul_of_nonneg_right (b.trans count) f0
  have eq : ((1-η)*N*((1-η)*K))*fraction η D K = ((1-η)^2*(1-2*η))*N*D := by dsimp [fraction]; field_simp
  rw [eq] at c
  have improve : 1-4*η≤(1-η)^2*(1-2*η) := by nlinarith [mul_nonneg (sq_nonneg η) (show 0≤5-2*η by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right improve n0) (Nat.cast_nonneg (α:=ℝ) D)]

/-- The fixed degree cutoff makes all resource trimming costs at most ηDN/J. -/
theorem trim_scale {Y : Type*} (F : Finset Y) (R : Y→ℝ) {η K J N : ℝ} {D : ℕ}
    (pos : 0<η) (dp : 0<D) (upper : ∀y∈F,R y*fraction η D K+η*D≤D)
    (few : (F.card:ℝ)≤N) (size : J≤η^2*D) (jp : 0≤J) (np : 0≤N) :
    (∑y∈F,R y*fraction η D K/(η*D))*J ≤ η*D*N := by
  have dd : (0:ℝ)<D := by exact_mod_cast dp
  have ub (y : Y) (hy : y∈F) : R y*fraction η D K/(η*D)≤1/η := by
    rw [div_le_div_iff₀ (by positivity) pos]
    nlinarith [mul_le_mul_of_nonneg_right (upper y hy) pos.le,sq_nonneg η,
      mul_nonneg (sq_nonneg η) dd.le]
  have s := sum_le_card_nsmul _ _ _ ub
  simp only [nsmul_eq_mul] at s
  have a := (mul_le_mul_of_nonneg_right s jp).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right few (by positivity)) jp)
  have b := mul_le_mul_of_nonneg_left size (by positivity : 0≤N*(1/η))
  have eq : N*(1/η)*(η^2*D)=η*D*N := by field_simp
  exact a.trans (b.trans_eq eq)

theorem scale_fraction {η ρ K : ℝ} {n D a : ℕ} (pos : 0<η) (es : η≤1/8) (rp : 0<ρ)
    (np : 0<n) (lower : ρ*(n:ℝ)^a≤K) :
    0≤fraction η D K ∧ fraction η D K ≤ (D:ℝ)/(ρ*n^a) := by
  have low : 0<ρ*(n:ℝ)^a := by positivity
  have kp := low.trans_le lower
  constructor
  · exact div_nonneg (mul_nonneg (by linarith) (by positivity)) kp.le
  · refine (div_le_div_of_nonneg_right ?_ kp.le).trans (div_le_div_of_nonneg_left (by positivity) low lower)
    nlinarith [mul_nonneg pos.le (Nat.cast_nonneg (α:=ℝ) D)]

end
end BrownErdosSos.Packing.Thin
