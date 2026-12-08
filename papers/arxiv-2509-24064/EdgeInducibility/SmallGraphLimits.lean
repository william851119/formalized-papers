import EdgeInducibility.TwoPartCopies
import EdgeInducibility.TwoPartMatchings
import EdgeInducibility.PowerLimit
import Mathlib.Data.Nat.Choose.Bounds

namespace EdgeInducibility
open Filter Real Finset
open scoped Classical Topology
noncomputable section

/-- Moving the automorphism and power-of-two factors out of the limsup at
an integral fractional independence number. -/
theorem integer_normalization {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (frac : fractionalNumber G=k) (bound : ∀m,edgeExtremum G m≤m.choose k) :
    edgeInducibility G=limsup (fun m : ℕ => (edgeExtremum G m:ℝ)/(m:ℝ)^k) atTop*
      ((aut G:ℝ)/(2:ℝ)^k) := by
  let u (m : ℕ) := (edgeExtremum G m:ℝ)/(m:ℝ)^k
  have ub : IsBoundedUnder (·≤·) atTop u := isBoundedUnder_of_eventually_le (a:=1) (Eventually.of_forall (fun m =>
    div_le_one_of_le₀ (by exact_mod_cast (bound m).trans (Nat.choose_le_pow m k)) (by positivity)))
  have limits := limsup_times_limit u (fun _ => (aut G:ℝ)/(2:ℝ)^k) _ tendsto_const_nhds
    (fun m => by dsimp [u]; positivity) ub (fun _ => by positivity)
  rw [←limits]
  apply limsup_congr
  filter_upwards with m
  simp only [frac,rpow_natCast,mul_pow,u]
  ring

namespace TwoParts

private def size (c : Bool) (n : ℕ) := n*n^2+(if c then n.choose 2 else 0)

private theorem size_bounds (c : Bool) (n : ℕ) :
    1*n^3≤size c n ∧ size c n ≤1*n^3+1*n^(3-1) := by
  have h := Nat.choose_le_pow n 2
  cases c <;> simp [size,pow_succ,mul_assoc] at *
  omega

/-- Normalized copy count in the counting and host bounds for the balanced
bipartite and split-graph examples. The left part has n vertices, the right n². -/
theorem balanced_raw (c : Bool) (k : ℕ) (hk : 0<k) :
    limsup (fun m : ℕ => (edgeExtremum (graph c (Fin k) (Fin k)) m:ℝ)/(m:ℝ)^k) atTop =
      (1/(k.factorial:ℝ))^2 := by
  let f (m : ℕ) := edgeExtremum (graph c (Fin k) (Fin k)) m
  let g (m : ℕ) := (f m:ℝ)/(m:ℝ)^k
  let F := (k.factorial:ℝ)
  have fp : 0<F := Nat.cast_pos.mpr k.factorial_pos
  have upper (m : ℕ) : F * (f m:ℝ) ≤ m.choose k := by dsimp [F,f]; exact_mod_cast balanced_count c k m
  have bound : IsBoundedUnder (·≤·) atTop g := by
    refine isBoundedUnder_of_eventually_le (a:=1) (Eventually.of_forall ?_)
    intro m
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast (Nat.le_mul_of_pos_left _ k.factorial_pos).trans ((balanced_count c k m).trans (Nat.choose_le_pow m k))
  have nonneg (m : ℕ) : 0≤g m := by dsimp [g]; positivity
  apply le_antisymm
  · have limit := (choose_ratio_limit k).div_const F
    have h : limsup g atTop ≤ _ := limsup_le_limsup (v:=(fun m : ℕ => (m.choose k:ℝ)/(m:ℝ)^k/F))
      (Eventually.of_forall (fun m => by
        dsimp [g]
        rw [div_right_comm]
        exact div_le_div_of_nonneg_right ((le_div_iff₀ fp).mpr (by simpa [mul_comm] using upper m)) (by positivity)))
      (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall nonneg)) limit.isBoundedUnder_le
    rw [limit.limsup_eq] at h
    exact h.trans_eq (by dsimp [F]; ring)
  · have growth : Tendsto (size c) atTop atTop := tendsto_atTop_mono' atTop
      (Eventually.of_forall (fun n => (Nat.le_pow (by decide : 0<3)).trans (by simpa using (size_bounds c n).1))) tendsto_id
    have squared : Tendsto (fun n : ℕ => n^2) atTop atTop :=
      tendsto_atTop_mono' atTop (Eventually.of_forall (fun n => Nat.le_pow (by decide : 0<2))) tendsto_id
    let part (n : ℕ) := (n.choose k:ℝ)/(n:ℝ)^k
    let density (n : ℕ) := part n * part (n^2) / (((size c n:ℝ)/(n:ℝ)^3)^k)
    have l : Tendsto density atTop (𝓝 ((1/F)^2)) := by
      have vol := edgeCount_power_limit (n:=1) (d:=3) (c:=1) (by decide) (size c) (fun n _ => size_bounds c n)
      have lim := ((choose_ratio_limit k).mul ((choose_ratio_limit k).comp squared)).div (vol.pow k) (by norm_num)
      simpa only [density,part,F,Function.comp_def,Pi.div_def,Nat.cast_one,one_pow,div_one,pow_two] using lim
    have le : ∀ᶠ n : ℕ in atTop,density n≤g (size c n) := by
      filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have pos : (n:ℝ)≠0 := by positivity
      have hp : (0:ℝ)<size c n := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) (size_bounds c n).1)
      have cp : (n.choose k:ℝ)*((n^2).choose k:ℝ) ≤ f (size c n) := by exact_mod_cast host_lower c hk hk n (n^2)
      have id : density n=(n.choose k:ℝ)*((n^2).choose k:ℝ)/(size c n:ℝ)^k := by
        dsimp [density,part]
        push_cast
        rw [div_pow,div_div_eq_mul_div]
        field_simp
        ring
      rw [id]
      exact div_le_div_of_nonneg_right cp (by positivity)
    have subBound : IsBoundedUnder (·≤·) atTop (g ∘ size c) := by
      obtain ⟨b,upper⟩ := bound
      exact ⟨b,growth.eventually upper⟩
    calc
      _ = limsup density atTop := l.limsup_eq.symm
      _ ≤ limsup (g ∘ size c) atTop := limsup_le_limsup le
        (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall (fun n => show 0≤density n by
          dsimp [density,part]; positivity))) subBound
      _ ≤ _ := growth.limsup_comp_le_limsup
        (isCoboundedUnder_le_of_eventually_le _ (Eventually.of_forall nonneg)) bound

end TwoParts
end
end EdgeInducibility
