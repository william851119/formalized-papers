import BoxDichotomy.PlanarCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace BoxDichotomy.DigitLines
open Filter Real
open scoped Topology
noncomputable section

private theorem choose_block {e n : ℕ} (he : 0<e) (en : e≤n) :
    ∃ h,blockSize h*e ≤ n ∧ n<blockSize (h+1)*e := by
  have fail : ∃ h,n<blockSize (h+1)*e := by
    refine ⟨n,?_⟩
    have a : n+2≤blockSize (n+1) := le_self_pow₀ (by omega) (by omega)
    exact lt_of_lt_of_le (by omega : n<n+2) (a.trans (Nat.le_mul_of_pos_right _ he))
  let h := Nat.find fail
  refine ⟨h,?_,Nat.find_spec fail⟩
  by_cases zero : h=0
  · simpa [zero,blockSize] using en
  · obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero zero
    have before := Nat.find_min fail (m:=j) (show j<h by omega)
    rw [eq]
    exact le_of_not_gt before

private theorem log_width {h n e : ℕ} (he : 0<e) (hn : e^2≤n)
    (large : 1≤log (log n)) (pos : 0<log n) (endblock : n<blockSize (h+1)*e) :
    log n ≤ 8*((h:ℝ)+1)*log (log n) := by
  let q : ℝ := h+1
  let x := log (n:ℝ)
  let y := log x
  have qone : 1≤q := by dsimp [q]; linarith [Nat.cast_nonneg (α:=ℝ) h]
  have xPos : 0<x := pos
  have yOne : 1≤y := large
  have ep : 0<(e:ℝ) := by exact_mod_cast he
  have np : 0<(n:ℝ) := by exact_mod_cast ((pow_pos he 2).trans_le hn)
  have elog : 2*log e ≤ x := by
    have b := log_le_log (pow_pos ep 2) (show (e:ℝ)^2≤n by exact_mod_cast hn)
    simpa [x,log_pow] using b
  change x ≤ 8*q*y
  by_cases small : x≤q
  · nlinarith [mul_le_mul_of_nonneg_left yOne (by linarith : 0≤q)]
  have qal : 0<q+1 := by linarith
  have head : x ≤ (q+1)*log (q+1)+log e := by
    have first := log_le_log np (show (n:ℝ)≤((h+1+1:ℕ):ℝ)^(h+1+1)*e by exact_mod_cast endblock.le)
    rw [log_mul (pow_ne_zero _ (by positivity)) ep.ne', log_pow] at first
    push_cast at first
    exact first
  have qlog : log (q+1)≤2*y := by
    have le := log_le_log qal (show q+1≤2*x by linarith)
    rw [log_mul (by norm_num) xPos.ne'] at le
    have two := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    change log (q+1)≤log 2+y at le
    linarith
  nlinarith [mul_le_mul_of_nonneg_left qlog qal.le,
    mul_nonneg (sub_nonneg.mpr qone) (by linarith : 0≤y)]

private theorem packed_half {D n : ℕ} (fit : D≤n) (pos : 0<D) : n≤2*(n/D*D) := by
  have one : 1≤n/D := Nat.div_pos fit pos
  have enough := Nat.mul_le_mul_right D one
  have rest := Nat.mod_lt n pos
  have identity := Nat.mod_add_div n D
  rw [Nat.mul_comm D] at identity
  omega

theorem finite_grid_bound (t n : ℕ) (ht : 2≤t) (square : (t-1)^2≤n)
    (large : 1≤log (log n)) (pos : 0<log n) :
    ∃ G : Grid (Fin n) (Fin n),G.Avoids t ∧
      (1/32:ℝ)*t*n*log n/log (log n) ≤ G.incidenceCount := by
  let e := t-1
  have ep : 0<e := by dsimp [e]; omega
  have tt : t=e+1 := by dsimp [e]; omega
  have fits : e≤n := (le_self_pow₀ ep (by decide : 2≠0)).trans square
  obtain ⟨h,under,over⟩ := choose_block ep fits
  obtain ⟨G,free,count⟩ := finite_planar n h e
  refine ⟨G,tt ▸ free,?_⟩
  let D := blockSize h*e
  have Dpos : 0<D := Nat.mul_pos (pow_pos (Nat.succ_pos _) _) ep
  have pack := packed_half under Dpos
  have hlog := log_width ep square large pos over
  have flat : n*e*(h+1) ≤ 2*G.incidenceCount := by
    calc _ ≤ (2*(n/D*D))*e*(h+1) := Nat.mul_le_mul_right (h+1) (Nat.mul_le_mul_right e pack)
         _ = 2*(n/(blockSize h*e)*blockSize h*e^2*(h+1)) := by unfold D; ring
         _ ≤ _ := Nat.mul_le_mul_left 2 count
  have realFlat : (n:ℝ)*e*((h:ℝ)+1) ≤ 2*G.incidenceCount := by exact_mod_cast flat
  have hr : (t:ℝ)≤2*(e:ℝ) := by exact_mod_cast (show t≤2*e by omega)
  have non : 0<log (log n) := by linarith
  apply (div_le_iff₀ non).mpr
  have hlog' := mul_le_mul_of_nonneg_left hlog (show 0≤(1/32:ℝ)*t*n by positivity)
  have hr' := mul_le_mul_of_nonneg_right hr (show 0≤(n:ℝ)*((h:ℝ)+1)*log (log n) by positivity)
  have hflat := mul_le_mul_of_nonneg_right realFlat non.le
  nlinarith only [hlog',hr',hflat]

theorem theorem2_2_grid (t : ℕ) (ht : 2≤t) : ∀ᶠ n : ℕ in atTop,
    ∃ G : Grid (Fin n) (Fin n),G.Avoids t ∧
      (1/32:ℝ)*t*n*log n/log (log n) ≤ G.incidenceCount := by
  have lim := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [(tendsto_log_atTop.comp lim).eventually_ge_atTop 1,lim.eventually_gt_atTop 0,
    eventually_ge_atTop ((t-1)^2)] with n large pos square
  exact finite_grid_bound t n ht square large pos

end
end BoxDichotomy.DigitLines
