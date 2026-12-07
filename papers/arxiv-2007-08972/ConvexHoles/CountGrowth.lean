import ConvexHoles.Recurrence
import ConvexHoles.SlabCount
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ConvexHoles
open Filter Real
noncomputable section

/-- The lower estimates for the least number of holes in §3. The power of
the logarithm is zero in all but the pentagon-based estimate. -/
def HoleCountLower (d l p : ℕ) (r : ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
    c*(n:ℝ)^p*(log n)^r ≤ leastHoleCount d l n

theorem holeCountLower_of_linear {d l : ℕ} (hd : 0<d) (hl : 0<l)
    (guaranteed : l≤guaranteedSize d) : HoleCountLower d l 1 0 := by
  simpa [HoleCountLower] using linear_hole_count hd hl guaranteed

/-- Passage from a bound for f(d,l) to the bound for f(d+1,l+1).
At size n the smaller set has ⌊n/2⌋ points. Both its size and its
logarithm remain within a constant factor of those for n. -/
theorem holeCountLower_step {d l p : ℕ} {r : ℝ} (hd : 0<d) (hr : 0≤r)
    (lower : HoleCountLower d l p r) : HoleCountLower (d+1) (l+1) (p+1) r := by
  obtain ⟨c,hc,N,hN⟩ := (show ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n≥N,
      c*(n:ℝ)^p*(log n)^r ≤ leastHoleCount d l n from by
    simpa [HoleCountLower,eventually_atTop] using lower)
  let K := (3:ℝ)^p*(2:ℝ)^r
  have Kpos : 0<K := by dsimp [K]; positivity
  refine ⟨c/(K*((l:ℝ)+1)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*N+6)] with n big
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  let m := (n+1)/2
  have high : N≤m := by dsimp [m]; omega
  have m3 : 3≤m := by dsimp [m]; omega
  have triple : n+1 ≤ 3*m := by dsimp [m]; omega
  have tripleR : (n:ℝ)+1 ≤ 3*(m:ℝ) := by exact_mod_cast triple
  have m3R : (3:ℝ)≤m := by exact_mod_cast m3
  have lg : 0≤log ((n:ℝ)+1) := log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have lp : log ((n:ℝ)+1) ≤ 2*log m := by
    have h := log_le_log (by positivity : 0<(n:ℝ)+1)
      (show (n:ℝ)+1 ≤ (m:ℝ)^2 by nlinarith)
    simpa [log_pow] using h
  have a := pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)+1) tripleR p
  have b := rpow_le_rpow lg lp hr
  have scaled : ((n:ℝ)+1)^p*(log ((n:ℝ)+1))^r ≤ K*((m:ℝ)^p*(log m)^r) := by
    have bound := mul_le_mul a b (rpow_nonneg lg _) (by positivity)
    rw [mul_pow, mul_rpow (by norm_num) (log_nonneg (by linarith))] at bound
    simpa only [K,mul_comm,mul_left_comm,mul_assoc] using bound
  have recN := hole_count_recurrence hd l n
  have recR : ((n:ℝ)+1)*(leastHoleCount d l m:ℝ) ≤
      ((l:ℝ)+1)*(leastHoleCount (d+1) (l+1) (n+1):ℝ) := by exact_mod_cast recN
  have scaledC := mul_le_mul_of_nonneg_left scaled hc.le
  have base := hN m high
  have small : c*(((n:ℝ)+1)^p*(log ((n:ℝ)+1))^r) ≤ K*(leastHoleCount d l m:ℝ) := by
    calc
      _ ≤ c*(K*((m:ℝ)^p*(log m)^r)) := scaledC
      _ = K*(c*(m:ℝ)^p*(log m)^r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left base Kpos.le
  push_cast
  rw [pow_succ, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ = ((n:ℝ)+1)*(c*(((n:ℝ)+1)^p*(log ((n:ℝ)+1))^r)) := by ring
    _ ≤ ((n:ℝ)+1)*(K*(leastHoleCount d l m:ℝ)) := mul_le_mul_of_nonneg_left small (by positivity)
    _ = K*(((n:ℝ)+1)*(leastHoleCount d l m:ℝ)) := by ring
    _ ≤ K*(((l:ℝ)+1)*(leastHoleCount (d+1) (l+1) (n+1):ℝ)) := mul_le_mul_of_nonneg_left recR Kpos.le
    _ = _ := by ring

theorem holeCountLower_iterate {d l p : ℕ} {r : ℝ} (hd : 0<d) (hr : 0≤r)
    (lower : HoleCountLower d l p r) (k : ℕ) : HoleCountLower (d+k) (l+k) (p+k) r := by
  induction k with
  | zero => simpa using lower
  | succ k ih => exact holeCountLower_step (d := d+k) (by omega) hr ih

/-- Dimension induction for the four estimates arising from the planar
triangle, quadrilateral, pentagon and hexagon bounds in §3. -/
theorem counts_from_planar {d : ℕ} (hd : 2≤d)
    (tri : HoleCountLower 2 3 2 0) (quad : HoleCountLower 2 4 2 0)
    (pent : HoleCountLower 2 5 1 (4/5)) (hexagon : HoleCountLower 2 6 1 0) :
    HoleCountLower d (d+1) d 0 ∧ HoleCountLower d (d+2) d 0 ∧
    HoleCountLower d (d+3) (d-1) (4/5) ∧ HoleCountLower d (d+4) (d-1) 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · convert holeCountLower_iterate (by decide : 0<2) (by norm_num) tri (d-2) using 1 <;> omega
  · convert holeCountLower_iterate (by decide : 0<2) (by norm_num) quad (d-2) using 1 <;> omega
  · convert holeCountLower_iterate (by decide : 0<2) (by norm_num) pent (d-2) using 1 <;> omega
  · convert holeCountLower_iterate (by decide : 0<2) (by norm_num) hexagon (d-2) using 1 <;> omega

/-- The last family in §3 starts with Valtr's guarantee of (2j+1)-holes
in dimension j=k−1 and gains one power of n per dimension. -/
theorem counts_from_valtr {d k : ℕ} (hk : 5≤k) (hdk : k≤d+1)
    (guarantee : 2*(k-1)+1 ≤ guaranteedSize (k-1)) :
    HoleCountLower d (d+k) (d+2-k) 0 := by
  have linear := holeCountLower_of_linear (d := k-1) (by omega) (by omega) guarantee
  convert holeCountLower_iterate (d := k-1) (by omega) (by norm_num) linear (d-(k-1)) using 1 <;> omega

end
end ConvexHoles
