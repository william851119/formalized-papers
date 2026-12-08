import TightJoints.Varieties.Basic
import CliquePowers.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace TightJoints.Varieties
open Finset CliquePowers Filter
open scoped Topology
noncomputable section

theorem choose_scale (k s : ℕ) : Tendsto (fun n : ℕ => ((n+s).choose k:ℝ)/((n:ℝ)+1)^k)
    atTop (𝓝 (1/(k.factorial:ℝ))) := by
  have den : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have term (i : ℕ) : Tendsto (fun n : ℕ => 1+((s:ℝ)-i-1)/((n:ℝ)+1)) atTop (𝓝 (1:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (den.const_div_atTop ((s:ℝ)-i-1))
  have lim := (tendsto_finsetProd (range k) (fun i _ => term i)).div_const (k.factorial:ℝ)
  simp only [prod_const_one] at lim
  apply lim.congr
  intro n
  rw [←realChoose_natCast,realChoose,falling]
  push_cast
  have eq (i : ℕ) : 1+((s:ℝ)-i-1)/((n:ℝ)+1)=(n+s-i)/((n:ℝ)+1) := by field_simp; ring
  simp only [eq,prod_div_distrib,prod_const,card_range]
  ring

theorem lower_scale {j k : ℕ} (small : j<k) (s : ℕ) :
    Tendsto (fun n : ℕ => ((n+s).choose j:ℝ)/((n:ℝ)+1)^k) atTop (𝓝 0) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show j+1≤k from small)
  have den : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have inv := (den.const_div_atTop (1:ℝ)).pow (m+1)
  rw [zero_pow (by omega : m+1≠0)] at inv
  have h := (choose_scale j s).mul inv
  rw [mul_zero] at h
  apply h.congr
  intro n
  change _ / _ ^ j * (1 / ((n:ℝ)+1))^(m+1) = _
  rw [one_div_pow,div_mul_div_comm,mul_one,←pow_add,show k=j+(m+1) by omega]

namespace Variety
variable {d : ℕ} {K : Type*} [Field K] (V : Variety K d)

/-- The leading coefficient of the filtered coordinate-ring dimension. -/
theorem hilbert_scale (s : ℕ) :
    Tendsto (fun n : ℕ => (V.dimension (n+s):ℝ)/((n:ℝ)+1)^V.dim) atTop
      (𝓝 ((V.degree:ℝ)/V.dim.factorial)) := by
  obtain ⟨c,n₀,formula⟩ := V.hilbert
  have low (i : Fin V.dim) := (lower_scale i.isLt s).const_mul (c i:ℝ)
  have sum := tendsto_finsetSum (univ : Finset (Fin V.dim)) (fun i _ => low i)
  simp only [mul_zero,sum_const_zero] at sum
  have h := ((choose_scale V.dim s).const_mul (V.degree:ℝ)).add sum
  simp only [mul_one_div,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have eq := congrArg (fun q : ℚ => (q:ℝ)) (formula (n+s) (hn.trans (Nat.le_add_right ..)))
  push_cast at eq
  change (V.degree:ℝ)*_ + _ = (V.dimension (n+s):ℝ)/_
  rw [eq]
  simp only [div_eq_mul_inv,add_mul,sum_mul,mul_assoc]

/-- One extra degree consumes asymptotically zero normalized capacity. -/
theorem hilbert_layer :
    Tendsto (fun n : ℕ => ((V.dimension (n+1)-V.dimension n:ℕ):ℝ)/((n:ℝ)+1)^V.dim) atTop (𝓝 0) := by
  have h := (V.hilbert_scale 1).sub (V.hilbert_scale 0)
  rw [sub_self] at h
  apply h.congr
  intro n
  rw [Nat.cast_sub (Submodule.finrank_mono (V.filtered_mono (Nat.le_succ n))),sub_div]
  rfl

end Variety
end
end TightJoints.Varieties
