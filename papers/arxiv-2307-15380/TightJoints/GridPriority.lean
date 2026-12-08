import TightJoints.Grid
import TightJoints.RecordedTests
import Mathlib.Analysis.SpecificLimits.Basic

namespace TightJoints.Grid
open KKEntropy.Joints Kakeya Finset Filter
open scoped Topology
noncomputable section

def tieOrder (p : Point) := 2*p.1.val+p.2.val

theorem tieOrder_injective : Function.Injective tieOrder := by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  change 2*x.val+y.val=2*z.val+w.val at h
  have ex : x.val=z.val := by omega
  have ey : y.val=w.val := by omega
  exact Prod.ext (Fin.ext ex) (Fin.ext ey)

def cutoffScore (n : ℕ) : ℝ := -9*n/40
def cutoff (n : ℕ) := scoreCut n weight (cutoffScore n)
def fraction (p : Point) : ℝ := max 0 (1-9*weight p/40)

theorem recorded_cutoff (n : ℕ) (p : Point) :
    visits n weight tieOrder (cutoff n) p=
      if 0≤(n:ℝ)*(1-9*weight p/40) then ⌊(n:ℝ)*(1-9*weight p/40)⌋₊+1 else 0 := by
  have cut : cutoffScore n≤0 := by unfold cutoffScore; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [cutoff,visits_cut_exact _ _ _ _ _ (weight_pos _) cut]
  rw [show (n:ℝ)+cutoffScore n*weight p=n*(1-9*weight p/40) by unfold cutoffScore; ring]

theorem cutoff_counts (m : ℕ) (hm : 0<m) (p : Point) :
    visits (40*m) weight tieOrder (cutoff (40*m)) p =
      if weight p=10 then 0 else if weight p=4 then 4*m+1 else 31*m+1 := by
  have cases : weight p=1 ∨ weight p=4 ∨ weight p=10 := by
    obtain ⟨x,y⟩ := p
    fin_cases x <;> fin_cases y <;> norm_num [weight]
  have mr : (0:ℝ)<m := Nat.cast_pos.mpr hm
  rw [recorded_cutoff,Nat.cast_mul,Nat.cast_ofNat]
  rcases cases with e|e|e <;> rw [e] <;> norm_num
  · rw [show (40:ℝ)*m*(31/40)=(31*m:ℕ) by push_cast; ring]
    simp only [Nat.floor_natCast]
  · rw [show (40:ℝ)*m*(1/10)=(4*m:ℕ) by push_cast; ring]
    simp only [Nat.floor_natCast]
  · exact hm

theorem cutoff_fraction (p : Point) :
    Tendsto (fun n : ℕ => (visits n weight tieOrder (cutoff n) p:ℝ)/n) atTop (𝓝 (fraction p)) := by
  let c := 1-9*weight p/40
  have bound (n : ℕ) (hn : 0<n) :
      fraction p ≤ (visits n weight tieOrder (cutoff n) p:ℝ)/n ∧
      (visits n weight tieOrder (cutoff n) p:ℝ)/n ≤ fraction p+1/n := by
    have nr : (0:ℝ)<n := Nat.cast_pos.mpr hn
    let count := if 0≤(n:ℝ)*c then ⌊(n:ℝ)*c⌋₊+1 else 0
    have eq : visits n weight tieOrder (cutoff n) p=count := recorded_cutoff n p
    rw [eq]
    change max 0 c≤(count:ℝ)/n ∧ (count:ℝ)/n≤max 0 c+1/n
    by_cases h : 0≤c
    · simp only [count,if_pos (mul_nonneg nr.le h),max_eq_right h,Nat.cast_add,Nat.cast_one]
      constructor
      · apply (le_div_iff₀ nr).mpr; linarith [Nat.lt_floor_add_one ((n:ℝ)*c)]
      · apply (div_le_iff₀ nr).mpr
        rw [add_mul,div_mul_cancel₀ _ nr.ne']
        linarith only [Nat.floor_le (mul_nonneg nr.le h)]
    · have negative := mul_neg_of_pos_of_neg nr (lt_of_not_ge h)
      simp only [count,if_neg negative.not_ge,max_eq_left (le_of_not_ge h),Nat.cast_zero,zero_div,le_refl,true_and,zero_add]
      positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h := fun n : ℕ => fraction p+1/(n:ℝ)) tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := fraction p)).add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)))
  · filter_upwards [eventually_gt_atTop 0] with n hn using (bound n hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn using (bound n hn).2

/-- The prior counts at the two light joints precede even the earliest test at the origin. -/
theorem light_before {n : ℕ} (r : Fin (n+1)) (q : Point) (light : weight q=1) :
    (3:ℝ)*n/4 ≤ visits n weight tieOrder (stage weight tieOrder (origin,r)) q := by
  let t := priority n (weight origin) r.val
  have v := previous_le_recorded weight_pos tieOrder (origin,r) q
  have pre : (n:ℝ)+t*weight q ≤ previous n (weight q) t := Nat.le_ceil _
  have vr : (previous n (weight q) t:ℝ)≤ visits n weight tieOrder (stage weight tieOrder (origin,r)) q :=
    Nat.cast_le.mpr v
  have weight0 : weight origin=4 := rfl
  apply le_trans _ (pre.trans vr)
  dsimp only [t,priority]
  rw [weight0,light,mul_one]
  linarith [Nat.cast_nonneg (α := ℝ) r.val]

/-- Every visited test at the origin, at any terminating time, has degree at least n/6. -/
theorem test_degree_floor {n t : ℕ} {a : Exponent 2} (h : a∈recordedTests grid n weight tieOrder origin t) :
    n≤6*a.degree := by
  obtain ⟨_,r,hr,_,lines⟩ := mem_filter.mp h
  have line := lines 0
  rw [horizontal, show ({(0,0),(1,0),(2,0),(3,0)} : Finset Point).card=4 by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide), Finset.sum_singleton] at line
  have x := light_before r (1,0) (by rfl)
  have y := light_before r (2,0) (by rfl)
  have x' : 3*n ≤ 4*visits n weight tieOrder (stage weight tieOrder (origin,r)) (1,0) := by
    exact_mod_cast (show (3:ℝ)*n ≤ 4*visits n weight tieOrder (stage weight tieOrder (origin,r)) (1,0) by linarith)
  have y' : 3*n ≤ 4*visits n weight tieOrder (stage weight tieOrder (origin,r)) (2,0) := by
    exact_mod_cast (show (3:ℝ)*n ≤ 4*visits n weight tieOrder (stage weight tieOrder (origin,r)) (2,0) by linarith)
  omega

theorem cutoff_tests_empty (n : ℕ) (hn : 0<n) :
    recordedTests grid n weight tieOrder origin (cutoff n)=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨_,r,hr,t,_⟩ := mem_filter.mp ha
  have visit := (visited_at_cut weight tieOrder (cutoffScore n) (origin,r)).mp t
  have key : weight origin=4 := rfl
  change ((r.val:ℝ)-n)/weight origin≤ -9*(n:ℝ)/40 at visit
  rw [key] at visit
  have cap : 10*r.val≤n := by exact_mod_cast (show (10:ℝ)*r.val≤n by linarith)
  have floor := test_degree_floor ha
  omega

/-- At n=40m, the bottom row already records at least 60m visits, whereas
the horizontal test permits at most 52m at any event retained by the cutoff. -/
theorem row_obstruction (m : ℕ) (r : Fin (40*m+1)) (h : stage weight tieOrder (origin,r)<cutoff (40*m))
    (a : Exponent 2) (degree : a.degree=r.val) :
    60*m ≤ ∑ q∈grid.linePoints (grid.pick origin 0), visits (40*m) weight tieOrder (stage weight tieOrder (origin,r)) q
    ∧ 40*m+((grid.linePoints (grid.pick origin 0)).card-1)*(a.degree-a 0)≤52*m := by
  have lower (q : Point) (light : weight q=1) :
      30*m≤visits (40*m) weight tieOrder (stage weight tieOrder (origin,r)) q := by
    have h' := light_before r q light
    push_cast at h'
    exact_mod_cast (show (30:ℝ)*m≤visits (40*m) weight tieOrder (stage weight tieOrder (origin,r)) q by linarith)
  have t := (visited_at_cut weight tieOrder (cutoffScore (40*m)) (origin,r)).mp h
  change ((r.val:ℝ)-(40*m:ℕ))/4≤ -9*((40*m:ℕ):ℝ)/40 at t
  push_cast at t
  have small : r.val≤4*m := by exact_mod_cast (show (r.val:ℝ)≤4*m by linarith)
  rw [horizontal,show ({(0,0),(1,0),(2,0),(3,0)} : Finset Point).card=4 by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  have := lower (1,0) (by rfl)
  have := lower (2,0) (by rfl)
  omega

end
end TightJoints.Grid
