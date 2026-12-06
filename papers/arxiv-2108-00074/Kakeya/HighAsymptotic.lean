import Kakeya.CountParts

/-! Leading term and O(r^(n−1)) error for the lattice count in equations (5)–(7). -/

namespace Kakeya
open Polynomial Filter Asymptotics Finset
open scoped Topology
noncomputable section

private theorem horizontal_count_bigO (s q : ℕ) (hq : 0<q) :
    (fun k : ℕ => ((q*k+s-1).choose s : ℝ)) =O[atTop] (fun k : ℕ => (k:ℝ)^s) := by
  have hd : (choosePoly q s).degree ≤ (X^s : Polynomial ℝ).degree := by
    rw [degree_X_pow]
    exact (degree_le_natDegree).trans_eq (by rw [choosePoly_degree _ _ hq])
  have h := (isBigO_atTop_of_degree_le _ _ hd).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply h.congr' _ (Eventually.of_forall (fun k => by simp))
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact choosePoly_eval _ _ _ hq hk

theorem high_count_asymptotic (s q : ℕ) (hq : 2≤q) :
    (fun k : ℕ => ((highIndices s q (q*k) ((2*q-1)*k)).card:ℝ) -
      (((q:ℝ)-1)/q*(degreeMassPoly s q).coeff (s+1))*(k:ℝ)^(s+1)) =O[atTop]
      (fun k : ℕ => (k:ℝ)^s) := by
  let H (k : ℕ) : ℝ := (highIndices s q (q*k) ((2*q-1)*k)).card
  let c := ((q:ℝ)-1)/q
  have hq' : 0<q := by omega
  have qp : 0<(q:ℝ) := by exact_mod_cast hq'
  have rounded : (fun k : ℕ => H k-c*(degreeMassPoly s q).eval (k:ℝ)) =O[atTop]
      (fun k : ℕ => ((q*k+s-1).choose s : ℝ)) := by
    apply IsBigO.of_bound' 
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hr := Nat.mul_pos hq' hk
    have h := high_index_bounds s q (q*k) ((2*q-1)*k) hq' hr (Nat.mul_le_mul_right k (by omega))
    have castsub : ((q-1:ℕ):ℝ) = (q:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    have lower := h.1
    have upper := h.2
    let S : ℝ := ∑ i ∈ boundedExponents s (q*k-1), (i.degree:ℝ)
    have lo : ((q:ℝ)-1)*S ≤ q*H k := by rw [← castsub]; dsimp [S,H]; exact_mod_cast lower
    have hi : (q:ℝ)*H k ≤ ((q:ℝ)-1)*S+q*((q*k+s-1).choose s : ℝ) := by rw [← castsub]; dsimp [S,H]; exact_mod_cast upper
    have absC : |((q*k+s-1).choose s : ℝ)| = ((q*k+s-1).choose s : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    simp only [Real.norm_eq_abs, absC, degreeMassPoly_eval _ _ _ hq' hk]
    change |H k-c*S| ≤ _
    have eq : q*c = (q:ℝ)-1 := by dsimp [c]; field_simp
    have positive : 0 ≤ H k-c*S := by
      apply (nonneg_of_mul_nonneg_right (a := (q:ℝ)) _ qp)
      rw [mul_sub, ← mul_assoc, eq]; exact sub_nonneg.mpr lo
    rw [abs_of_nonneg positive]
    apply (le_of_mul_le_mul_left (a := (q:ℝ)) _ qp)
    calc
      _ = q*H k-((q:ℝ)-1)*S := by rw [mul_sub, ← mul_assoc, eq]
      _ ≤ _ := by linarith only [hi]
  have rest := remainder_bigO (degreeMassPoly s q) (s+1) (degreeMassPoly_degree s q hq')
  have h := (rounded.trans (horizontal_count_bigO s q hq')).add (rest.const_mul_left c)
  apply h.congr' (Eventually.of_forall _) (Eventually.of_forall (fun _ => rfl))
  intro k
  change H k-c*(_ : ℝ)+c*(_-_*(k:ℝ)^(s+1))=H k-(c*_)*(k:ℝ)^(s+1)
  ring

theorem high_leading_coefficient (s q : ℕ) (hq : 0<q) :
    ((q:ℝ)-1)/q * (degreeMassPoly s q).coeff (s+1) =
      (s:ℝ)*(1-1/q)/(s+1).factorial*(q:ℝ)^(s+1) := by
  rw [degreeMassPoly_coeff _ _ hq, Nat.factorial_succ, Nat.cast_mul,Nat.cast_succ,pow_succ]
  have qn : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hn : (s.factorial:ℝ) ≠ 0 := by positivity
  have sn : (s:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

end
end Kakeya
