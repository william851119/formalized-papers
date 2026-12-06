import Kakeya.PolytopeVolume
import Kakeya.HighAsymptotic

/-! The dilated polytope in equations (5)–(7), including its boundary conventions. -/

namespace Kakeya
open Filter Asymptotics MeasureTheory
open scoped Topology
noncomputable section

theorem mem_highIndices_iff_scaled {s q k : ℕ} (hq : 2≤q) (hk : 0<k)
    (i : Exponent s) (j : ℕ) :
    (i,j) ∈ highIndices s q (q*k) ((2*q-1)*k) ↔
      ((j:ℝ)/(q*k), fun a => (i a:ℝ)/(q*k)) ∈ highPolytope s q := by
  let r := q*k
  let R := (2*q-1)*k
  have qp : 0<q := by omega
  have hr : 0<r := Nat.mul_pos qp hk
  have hR : r≤R := Nat.mul_le_mul_right _ (by omega)
  have qr : 0<(q:ℝ) := by exact_mod_cast qp
  have rp : 0<(r:ℝ) := by exact_mod_cast hr
  rw [←Nat.cast_mul]
  change (i,j) ∈ highIndices s q r R ↔ ((j:ℝ)/(r:ℝ), fun a => (i a:ℝ)/(r:ℝ)) ∈ highPolytope s q
  have shift : 2-1/(q:ℝ) = (R:ℝ)/r := by
    dsimp [R,r]
    rw [Nat.cast_mul,Nat.cast_mul, Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    have kp : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
    field_simp
  have sum : (∑ a, (i a:ℝ)/(r:ℝ)) = (i.degree:ℝ)/r := by
    rw [← Finset.sum_div, Finsupp.degree_eq_sum, Nat.cast_sum]
  have nonneg (a) : 0≤(i a:ℝ)/(r:ℝ) := by positivity
  have low : (R:ℝ)/r-(i.degree:ℝ)/r ≤ (j:ℝ)/r ↔ R ≤ i.degree+j := by
    rw [←sub_div,div_le_div_iff_of_pos_right rp, sub_le_iff_le_add']
    exact_mod_cast Iff.rfl
  have high : (j:ℝ)/r < (R:ℝ)/r-(i.degree:ℝ)/r/q ↔ j<R-i.degree/q := by
    rw [show (i.degree:ℝ)/r/q=(i.degree:ℝ)/q/r by ring,
      ←sub_div,div_lt_div_iff_of_pos_right rp,lt_sub_iff_add_lt]
    have combine : (j:ℝ)+(i.degree:ℝ)/q = ((i.degree:ℝ)+q*j)/q := by field_simp; ring
    rw [combine,div_lt_iff₀ qr]
    have cmp : ((i.degree:ℝ)+q*j < (R:ℝ)*q) ↔ i.degree+q*j < R*q := by exact_mod_cast Iff.rfl
    rw [cmp, ← Nat.div_lt_iff_lt_mul qp, Nat.add_mul_div_left _ _ qp]
    omega
  have t : (i.degree:ℝ)/r < 1 ↔ i.degree<r := by rw [div_lt_one rp]; exact_mod_cast Iff.rfl
  rw [mem_highIndices hr hR]
  change _ ↔ ((∀ a, 0≤(i a:ℝ)/r) ∧ (∑ a, (i a:ℝ)/r)<1) ∧
      2-1/(q:ℝ)-(∑ a, (i a:ℝ)/r) ≤ j/r ∧ j/r<2-1/(q:ℝ)-(∑ a, (i a:ℝ)/r)/q
  rw [sum,shift,low,high,t]
  tauto

theorem high_lattice_volume_asymptotic (s q : ℕ) (hq : 2≤q) :
    (fun k : ℕ => ((highIndices s q (q*k) ((2*q-1)*k)).card:ℝ) -
      (volume (highPolytope s q)).toReal * ((q:ℝ)*k)^(s+1)) =O[atTop]
        (fun k : ℕ => ((q:ℝ)*k)^s) := by
  have qr : (1:ℝ)<q := by exact_mod_cast (show 1<q by omega)
  rw [volume_highPolytope _ _ qr, ENNReal.toReal_ofReal (by
    have h := (div_lt_one (lt_trans zero_lt_one qr)).mpr qr
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h.le)) (Nat.cast_nonneg _))]
  have asy := high_count_asymptotic s q hq
  rw [high_leading_coefficient _ _ (by omega)] at asy
  have comp : (fun k : ℕ => (k:ℝ)^s) =O[atTop] (fun k : ℕ => ((q:ℝ)*k)^s) := by
    apply IsBigO.of_bound'
    exact Eventually.of_forall (fun k => by
      simp only [Real.norm_eq_abs, abs_of_nonneg (show 0≤(k:ℝ)^s by positivity),
        abs_of_nonneg (show 0≤((q:ℝ)*k)^s by positivity)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith) _)
  apply (asy.trans comp).congr' _ (Eventually.of_forall (fun _ => rfl))
  exact Eventually.of_forall (fun k => by dsimp only; rw [mul_pow]; ring)

end
end Kakeya
