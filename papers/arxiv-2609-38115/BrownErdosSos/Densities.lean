import BrownErdosSos.LinkBound
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp

namespace BrownErdosSos
open Asymptotics Filter
open scoped Topology
noncomputable section

/-- The sequence whose ordinary limit defines the coefficient π in the paper. -/
def density (r t k n : ℕ) : ℝ := (f r n ((r-t)*k+t) k : ℝ)/(n:ℝ)^t

def strictDensity (r t k n : ℕ) : ℝ := (xi r t k n : ℝ)/(n:ℝ)^t

theorem choose_density_limit (t : ℕ) :
    Tendsto (fun n : ℕ=>(n.choose t:ℝ)/(n:ℝ)^t) atTop (𝓝 (1/(t.factorial:ℝ))) := by
  have nz : ∀ᶠ n : ℕ in atTop,((n:ℝ)^t/(t.factorial:ℝ))≠0 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    positivity
  have one := (isEquivalent_iff_tendsto_one nz).mp (isEquivalent_choose t)
  have scaled := one.mul_const (1/(t.factorial:ℝ))
  rw [one_mul] at scaled
  apply scaled.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change ((n.choose t:ℝ)/((n:ℝ)^t/(t.factorial:ℝ)))*(1/(t.factorial:ℝ))=_
  field_simp

theorem strictDensity_le (r t k n : ℕ) : strictDensity r t k n≤density r t k n := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast xi_le_f r t k n) (by positivity)

theorem density_le (r t k n : ℕ) (tr : t≤r) : density r t k n≤(k-1:ℕ) := by
  have cap : (f r n ((r-t)*k+t) k:ℝ) ≤ (n:ℝ)^t*(k-1:ℕ) := by
    exact_mod_cast (f_le_choose r t k n tr).trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow ..))
  by_cases z : (n:ℝ)^t=0
  · simp [density,z]
  · apply (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm z))).mpr
    simpa only [mul_comm] using cap

/-- Converting the finite packing lower estimate to the lower limit with
the paper's normalization by n^t. -/
theorem packing_liminf {r t k : ℕ} (tr : t≤r) {a : ℝ}
    (packing : ∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,(1-ε)*a*(n.choose t:ℝ)≤xi r t k n) :
    a/(t.factorial:ℝ) ≤ liminf (strictDensity r t k) atTop ∧
    liminf (strictDensity r t k) atTop≤liminf (density r t k) atTop := by
  have topF : atTop.IsBoundedUnder (·≤·) (density r t k) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n=>density_le r t k n tr)
  have topX : atTop.IsBoundedUnder (·≤·) (strictDensity r t k) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n=>(strictDensity_le r t k n).trans (density_le r t k n tr))
  have lowX : atTop.IsBoundedUnder (·≥·) (strictDensity r t k) :=
    isBoundedUnder_of_eventually_ge (a:=0) (Eventually.of_forall fun n=>by unfold strictDensity; positivity)
  refine ⟨?_,liminf_le_liminf (Eventually.of_forall (strictDensity_le r t k)) lowX topF.isCoboundedUnder_ge⟩
  have bound (ε : ℝ) (pos : 0<ε) :
      (1-ε)*a*(1/(t.factorial:ℝ))≤liminf (strictDensity r t k) atTop := by
    have lim := (choose_density_limit t).const_mul ((1-ε)*a)
    rw [←lim.liminf_eq]
    apply liminf_le_liminf _ lim.isBoundedUnder_ge topX.isCoboundedUnder_ge
    filter_upwards [packing ε pos] with n pack
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right pack (by positivity)
  have lim : Tendsto (fun ε : ℝ=>(1-ε)*a*(1/(t.factorial:ℝ))) (𝓝[>] 0)
      (𝓝 ((1-0)*a*(1/(t.factorial:ℝ)))) :=
    ((tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const a).mul_const _
  have positive : ∀ᶠ ε : ℝ in 𝓝[>] 0,0<ε := self_mem_nhdsWithin
  simpa [div_eq_mul_inv] using le_of_tendsto lim (positive.mono fun ε pos=>bound ε pos)

end
end BrownErdosSos
