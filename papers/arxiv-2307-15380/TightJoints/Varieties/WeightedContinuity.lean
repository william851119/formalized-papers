import TightJoints.Varieties.NormalCounts
import TightJoints.Varieties.Variation

namespace TightJoints.Varieties
open Curves Module Finset Filter Real
open KKEntropy.Questions.FlatCounts.Balance (lower)
open scoped Classical Topology
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}

def objective (w : L→ℝ) (ω : ℝ) (x : L→ℝ) : ℝ := (∏ l,(x l)^(w l))/ω

theorem objective_continuous {w : L→ℝ} (nn : ∀l,0≤w l) (ω : ℝ) : Continuous (objective w ω) :=
  (continuous_finsetProd _ fun l _ => (continuous_rpow_const (nn l)).comp (continuous_apply l)).div_const _

theorem objective_mono {w x y : L→ℝ} {ω : ℝ} (nn : ∀l,0≤w l) (pos : 0≤ω)
    (nonneg : ∀l,0≤x l) (le : x≤y) : objective w ω x≤objective w ω y :=
  div_le_div_of_nonneg_right (prod_le_prod (fun l _ => rpow_nonneg (nonneg l) _)
    (fun l _ => rpow_le_rpow (nonneg l) (le l) (nn l))) pos

theorem objective_rigid {w x y : L→ℝ} {ω : ℝ} (nn : ∀l,0≤w l) (pos : 0<ω)
    (nonneg : ∀l,0≤x l) (le : x≤y) (high : 0<objective w ω y)
    (equal : objective w ω x=objective w ω y) (l : L) (used : 0<w l) : x l=y l := by
  have positive : 0<∏i,(x i)^(w i) := by
    have h := high.trans_eq equal.symm
    exact (div_pos_iff_of_pos_right pos).mp h
  have factors (i) : 0<(x i)^(w i) := by
    apply lt_of_le_of_ne (rpow_nonneg (nonneg i) _)
    intro zero
    exact positive.ne' (prod_eq_zero (mem_univ i) zero.symm)
  refine (le l).antisymm (le_of_not_gt fun strict => ?_)
  have drop := prod_lt_prod (s:=univ) (fun i _ => factors i)
    (fun i _ => rpow_le_rpow (nonneg i) (le i) (nn i))
    ⟨l,mem_univ _,rpow_lt_rpow (nonneg _) strict used⟩
  exact equal.not_lt ((div_lt_div_iff_of_pos_right pos).mpr drop)

namespace Incidences
variable {V : L→Variety K d} (C : Incidences V P)

theorem objective_change (tag : P→ℕ) (ht : Function.Injective tag) (w : P→L→ℝ)
    (wn : ∀p l,0≤w p l) (ω : P→ℝ) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀a S p,p∉S →
      objective (w p) (ω p) (C.normCount tag n (lower a S 1) p) ≤
        objective (w p) (ω p) (C.normCount tag n a p)+ε := by
  let box := Set.Icc (0 : L→ℝ) (fun l => (V l).degree+1)
  have per (p : P) : ∀ᶠ n : ℕ in atTop, ∀a S,p∉S →
      objective (w p) (ω p) (C.normCount tag n (lower a S 1) p) ≤
        objective (w p) (ω p) (C.normCount tag n a p)+ε := by
    have cont : UniformContinuousOn (objective (w p) (ω p)) box :=
      isCompact_Icc.uniformContinuousOn_of_continuous (objective_continuous (wn p) _).continuousOn
    obtain ⟨δ,dp,control⟩ := Metric.uniformContinuousOn_iff.mp cont ε ep
    have small (l : L) : ∀ᶠ n : ℕ in atTop,
        (Fintype.card P:ℝ)*((V l).factor n*((V l).dimension (n+1)-(V l).dimension n:ℕ))<δ := by
      have lim := (V l).norm_layer.const_mul (Fintype.card P:ℝ)
      rw [mul_zero] at lim
      exact lim.eventually_lt_const dp
    filter_upwards [Filter.eventually_all.mpr small,C.norm_box tag ht] with n hn inBox
    intro a S out
    let b := lower a S 1
    have close : dist (C.normCount tag n b p) (C.normCount tag n a p)<δ := by
      apply (dist_pi_lt_iff dp).mpr
      intro l
      have le : C.normCount tag n a p l ≤ C.normCount tag n b p l :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (C.count_low tag a (n+1) S out l)) ((V l).factor_pos n).le
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr le)]
      have step : (C.count tag b (n+1) p l:ℝ)≤(C.count tag a (n+1) p l:ℝ)+
          (Fintype.card P:ℝ)*((V l).dimension (n+1)-(V l).dimension n:ℕ) := by
        exact_mod_cast C.count_shift tag a n S out l
      have h := mul_le_mul_of_nonneg_left step ((V l).factor_pos n).le
      unfold normCount
      nlinarith only [h,hn l]
    have dist := control _ (inBox b p) _ (inBox a p) close
    rw [Real.dist_eq,abs_lt] at dist
    linarith only [dist.2]
  filter_upwards [Filter.eventually_all.mpr per] with n hn
  exact fun a S p => hn p a S

end Incidences
end
end TightJoints.Varieties
