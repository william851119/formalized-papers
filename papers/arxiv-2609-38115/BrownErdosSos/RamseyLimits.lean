import BrownErdosSos.Densities
import BrownErdosSos.RamseyUpper
import BrownErdosSos.RamseyLower
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

namespace BrownErdosSos.Ramsey
open Filter
open scoped Topology
noncomputable section

def colorDensity (r k n : ℕ) : ℝ := (ES r n (parameter r k) (quota r k):ℝ)/(n:ℝ)^r

theorem normalized_upper {r k : ℕ} (hr : 2≤r) (hk : 2≤k) (n : ℕ) :
    colorDensity r k n+strictDensity (2*r) r k n≤(n.choose r:ℝ)/(n:ℝ)^r := by
  unfold colorDensity strictDensity
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast ES_add_xi_le hr (by omega : 0<k) n) (by positivity)

theorem normalized_lower {r k n : ℕ} (hk : 2≤k) (hn : parameter r k≤n) :
    (n.choose r:ℝ)/(n:ℝ)^r-((k-2:ℕ):ℝ)/(n:ℝ)^r ≤
      colorDensity r k n+density (2*r) r k n := by
  have p : (2*r-r)*k+r=parameter r k := by
    have h : 2*r-r=r := by omega
    rw [h]
    simp [parameter,Nat.mul_add]
  have fin := lemma4_2 hk hn
  have sum : n.choose r≤ES r n (parameter r k) (quota r k)+f (2*r) n (parameter r k) k+(k-2) := by omega
  unfold colorDensity density
  rw [p,←add_div,sub_le_iff_le_add,←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast sum) (by positivity)

private theorem error_zero {r : ℕ} (hr : 0<r) (t : ℕ) :
    Tendsto (fun n : ℕ=>(t:ℝ)/(n:ℝ)^r) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hr.ne').comp tendsto_natCast_atTop_atTop)

theorem bounds' {r k : ℕ} (hr : 2≤r) (hk : 2≤k) :
    atTop.IsBoundedUnder (·≥·) (colorDensity r k) ∧ atTop.IsBoundedUnder (·≤·) (colorDensity r k) := by
  refine ⟨isBoundedUnder_of_eventually_ge (a:=0) (.of_forall fun n=>by unfold colorDensity; positivity),?_⟩
  apply isBoundedUnder_of_eventually_le (a:=1/(r.factorial:ℝ)+1)
  filter_upwards [(choose_density_limit r).eventually_lt_const (show 1/(r.factorial:ℝ)<1/(r.factorial:ℝ)+1 by linarith)] with n h
  have top := normalized_upper hr hk n
  have pos : 0≤strictDensity (2*r) r k n := by unfold strictDensity; positivity
  linarith

theorem lemma4_1_limsup {r k : ℕ} (hr : 2≤r) (hk : 2≤k) :
    limsup (colorDensity r k) atTop≤1/(r.factorial:ℝ)-liminf (strictDensity (2*r) r k) atTop := by
  let x := liminf (strictDensity (2*r) r k) atTop
  let a := 1/(r.factorial:ℝ)
  obtain ⟨lo,hi⟩ := bounds' hr hk
  apply (limsup_le_iff lo.isCoboundedUnder_le hi).mpr
  intro z hz
  change a-x<z at hz
  let ε := (z-(a-x))/2
  have pos : 0<ε := by dsimp [ε]; linarith
  have sx : atTop.IsBoundedUnder (·≥·) (strictDensity (2*r) r k) :=
    isBoundedUnder_of_eventually_ge (a:=0) (.of_forall fun n=>by unfold strictDensity; positivity)
  filter_upwards [(choose_density_limit r).eventually_lt_const (show a<a+ε by linarith),
    eventually_lt_of_lt_liminf (show x-ε<x by linarith) sx] with n upper lower
  have h := normalized_upper hr hk n
  change (n.choose r:ℝ)/(n:ℝ)^r<a+ε at upper
  dsimp only [ε] at upper lower
  linarith

theorem lemma4_2_liminf {r k : ℕ} (hr : 2≤r) (hk : 2≤k) :
    1/(r.factorial:ℝ)-limsup (density (2*r) r k) atTop≤liminf (colorDensity r k) atTop := by
  let x := limsup (density (2*r) r k) atTop
  let a := 1/(r.factorial:ℝ)
  obtain ⟨lo,hi⟩ := bounds' hr hk
  apply (le_liminf_iff hi.isCoboundedUnder_ge lo).mpr
  intro z hz
  change z<a-x at hz
  let ε := (a-x-z)/2
  have pos : 0<ε := by dsimp [ε]; linarith
  have fx : atTop.IsBoundedUnder (·≤·) (density (2*r) r k) :=
    isBoundedUnder_of_eventually_le (.of_forall fun n=>density_le (2*r) r k n (by omega))
  have lower := (choose_density_limit r).sub (error_zero (by omega : 0<r) (k-2))
  rw [sub_zero] at lower
  filter_upwards [lower.eventually_const_lt (show a-ε<a by linarith),
    eventually_lt_of_limsup_lt (show x<x+ε by linarith) fx,eventually_ge_atTop (parameter r k)] with n low top hn
  have h := normalized_lower hk hn
  change a-ε<(n.choose r:ℝ)/(n:ℝ)^r-((k-2:ℕ):ℝ)/(n:ℝ)^r at low
  dsimp only [ε] at low top
  linarith

theorem color_limit {r k : ℕ} (hr : 2≤r) (hk : 2≤k) {c : ℝ}
    (f : Tendsto (density (2*r) r k) atTop (𝓝 c))
    (x : Tendsto (strictDensity (2*r) r k) atTop (𝓝 c)) :
    Tendsto (colorDensity r k) atTop (𝓝 (1/(r.factorial:ℝ)-c)) := by
  have hi := lemma4_1_limsup hr hk
  have lo := lemma4_2_liminf hr hk
  rw [x.liminf_eq] at hi
  rw [f.limsup_eq] at lo
  obtain ⟨a,b⟩ := bounds' hr hk
  exact tendsto_of_le_liminf_of_limsup_le lo hi b a

end
end BrownErdosSos.Ramsey
