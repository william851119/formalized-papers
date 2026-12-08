import EdgeInducibility.PinchMatched
import EdgeInducibility.DensityScale
import EdgeInducibility.Fractional
import Mathlib.Data.Nat.Choose.Bounds

namespace EdgeInducibility.LocalGraph
open Finset Filter SimpleGraph Real
open scoped Topology Classical
noncomputable section
variable {V : Type*} [Fintype V] (L : LocalGraph V) (simple : L.SignedSimple)

theorem matched_fractional : fractionalNumber L.matched=(Fintype.card V:ℝ) :=
  fractional_paired _ (fun _=>Or.inl ⟨rfl,Bool.false_ne_true⟩)

theorem normalized_bound (f : ℕ→ℕ) (k : ℕ) (bound : ∀n,f n≤n.choose k) :
    IsBoundedUnder (·≤·) atTop (fun n:ℕ=>(f n:ℝ)/(n:ℝ)^k) :=
  isBoundedUnder_of_eventually_le (a:=1) (Eventually.of_forall fun n=>
    div_le_one_of_le₀ (by exact_mod_cast (bound n).trans (Nat.choose_le_pow n k)) (by positivity))

include simple in
theorem edge_power_normalization :
    edgeInducibility L.matched =
      limsup (fun n:ℕ=>(edgeExtremum L.matched n:ℝ)/(n:ℝ)^(Fintype.card V)) atTop *
        ((aut L.matched:ℝ)/2^(Fintype.card V)) := by
  let k := Fintype.card V
  have hb := normalized_bound (edgeExtremum L.matched) k
    (fun n=>(Pinch.extremum_le L simple n).trans (L.extremum_le_choose n false))
  unfold edgeInducibility
  rw [L.matched_fractional]
  simp only [Real.rpow_natCast,mul_pow]
  apply Eq.trans (limsup_congr (Eventually.of_forall fun n=>by
    show (aut L.matched:ℝ)*edgeExtremum L.matched n/(2^k*(n:ℝ)^k)=
      ((edgeExtremum L.matched n:ℝ)/(n:ℝ)^k)*((aut L.matched:ℝ)/2^k)
    ring_nf))
  apply limsup_times_limit _ _ _ tendsto_const_nhds _ hb <;> intro n <;> positivity

include simple in
/-- The inequality from pinching the matched edges of each copy in an arbitrary host. -/
theorem theorem4_12_upper :
    (2:ℝ)^Fintype.card V*(Fintype.card V).factorial/(aut L.matched:ℝ)*edgeInducibility L.matched ≤
      L.inducibility false := by
  let k := Fintype.card V
  have h := limsup_le_limsup (f:=atTop)
    (Eventually.of_forall (fun n:ℕ=>div_le_div_of_nonneg_right
      (show (edgeExtremum L.matched n:ℝ)≤(L.extremum n false:ℝ) by exact_mod_cast Pinch.extremum_le L simple n)
      (show 0≤(n:ℝ)^k by positivity)))
    (isCoboundedUnder_le_of_eventually_le atTop (x:=0) (Eventually.of_forall fun n:ℕ=>
      show 0≤(edgeExtremum L.matched n:ℝ)/(n:ℝ)^k by positivity))
    (normalized_bound _ k (fun n=>L.extremum_le_choose n false))
  rw [limsup_choose_normalization k _ (fun n=>L.extremum_le_choose n false)] at h
  rw [L.edge_power_normalization simple]
  have autPos : 0<(aut L.matched:ℝ) := by exact_mod_cast aut_pos L.matched
  have facPos : 0<(k.factorial:ℝ) := by positivity
  change (2:ℝ)^k*k.factorial/(aut L.matched:ℝ)*(_*((aut L.matched:ℝ)/2^k))≤_
  have bound := (le_div_iff₀ facPos).mp h
  convert bound using 1 <;> first | rfl | (field_simp; ring)

end
end EdgeInducibility.LocalGraph
