import CliquePowers.LinkLovasz
import CliquePowers.Links
import CliquePowers.GraphOptimum

namespace CliquePowers

open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem realChoose_pos {k : ℕ} {x : ℝ} (hx : (k:ℝ)≤x) : 0<realChoose x k := by
  apply div_pos _ (by positivity)
  apply prod_pos
  intro i hi
  have h' : (i:ℝ)<k := by exact_mod_cast mem_range.mp hi
  linarith

private theorem link_ratio_cancel {a : ℝ} {j r t : ℕ} {p : ℝ} (hjr : j≤r) (hrt : r≤t)
    (ha : ((t-j:ℕ):ℝ)≤a) :
    realChoose a (t-j) =
      hyperRatio t r j p (a+j) * (realChoose a (r-j))^p * (t.choose j : ℝ) := by
  have hjt := hjr.trans hrt
  have hak : ((r-j:ℕ):ℝ)≤a := (Nat.cast_le.mpr (Nat.sub_le_sub_right hrt j)).trans ha
  have ha0 := (Nat.cast_nonneg (α:=ℝ) (t-j)).trans ha
  have h1 := (realChoose_pos (k:=j) (x:=a+j) (by linarith)).ne'
  have h2 := (Real.rpow_pos_of_pos (realChoose_pos hak) p).ne'
  have eq := choose_join_identity j (t-j) a
  rw [Nat.add_sub_cancel' hjt] at eq
  rw [hyperRatio,add_sub_cancel_right]
  field_simp [h1,h2]
  linarith

private theorem link_count_weighted (H : Finset (Finset V)) {j r t : ℕ} {p sR : ℝ}
    (hjr : j<r) (hrt : r<t) (peak : Peak (hyperRatio t r j p) ((t:ℝ)-1) sR)
    (hpos : 0≤hyperRatio t r j p sR) {s : Finset V} (hs : s.card=j) :
    (codegree (hyperCliques H r t) s : ℝ) ≤
      hyperRatio t r j p sR * (codegree H s : ℝ)^p * (t.choose j : ℝ) := by
  let A := link (hyperCliques H r t) s
  let E := link H s
  have hA : Uniform A (t-j) := hs ▸ link_uniform (hyperCliques_uniform H r t) s
  have closed (S : Finset V) (hS : S∈A) : S.powersetCard (r-j) ⊆ E := by
    simpa [hs] using link_faces H s (by omega : s.card≤r) hS
  have ac : A.card=codegree (hyperCliques H r t) s := link_card _ _
  have ec : E.card=codegree H s := link_card _ _
  rw [← ac,← ec]
  by_cases ne : A.Nonempty
  · obtain ⟨T,hT⟩ := ne
    have hmin := card_le_card (closed T hT)
    rw [card_powersetCard, hA _ hT] at hmin
    obtain ⟨a,ha,degree⟩ := link_interpolation (by omega : 0<r-j) (by omega : r-j≤t-j) hmin
    have loc := lovasz_link_bound (by omega : 0<r-j) (by omega : r-j≤t-j) ha hA closed degree
    have hbranch : (t:ℝ)-1 < a+j := by
      rw [Nat.cast_sub (by omega : j≤t)] at ha; linarith
    refine loc.trans ?_
    rw [link_ratio_cancel hjr.le hrt.le ha,degree]
    gcongr
    exact peak.le_peak hbranch
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    positivity

/-- Appendix A, Theorem 10(ii): sum the interpolated Lovász estimate over all links. -/
theorem theorem10ii (H : Finset (Finset V)) {j r t : ℕ} {p C sR : ℝ}
    (_hH : Uniform H r) (hjr : j<r) (hrt : r<t)
    (hp : ((t-j:ℕ):ℝ)/((r-j:ℕ):ℝ)<p)
    (peak : Peak (hyperRatio t r j p) ((t:ℝ)-1) sR) (bound : hyperNorm H j p≤C) :
    ((hyperCliques H r t).card : ℝ) ≤ C^p * hyperRatio t r j p sR := by
  have hp0 : 0 < p := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_lt hp
  have hpw : 0≤hyperPower H j p := sum_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have normBound := Real.rpow_le_rpow (Real.rpow_nonneg hpw (1/p)) bound hp0.le
  have powerBound : hyperPower H j p≤C^p := by
    simpa [hyperNorm,← Real.rpow_mul hpw,hp0.ne'] using normBound
  have ratioPos : 0 ≤ hyperRatio t r j p sR := by
    refine le_trans ?_ (peak.le_peak (x:=(t:ℝ)) (by linarith))
    rw [hyperRatio,realChoose_natCast,realChoose_natCast,← Nat.cast_sub (by omega : j≤t),
      realChoose_natCast]
    positivity
  have choosePos : 0 < (t.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc := sum_through_subsets _ (hyperCliques_uniform H r t) j
  have hc' : ∑ s ∈ (univ : Finset V).powersetCard j, (codegree (hyperCliques H r t) s : ℝ) =
      ((hyperCliques H r t).card : ℝ) * (t.choose j : ℝ) := by exact_mod_cast hc
  apply le_of_mul_le_mul_right (a := (t.choose j : ℝ)) _ choosePos
  rw [←hc']
  calc
    _ ≤ ∑ s ∈ (univ : Finset V).powersetCard j,
          hyperRatio t r j p sR*(codegree H s : ℝ)^p*(t.choose j : ℝ) :=
      sum_le_sum fun s hs => link_count_weighted H hjr hrt peak ratioPos (mem_powersetCard_univ.mp hs)
    _ = hyperRatio t r j p sR * hyperPower H j p * (t.choose j : ℝ) := by
      rw [hyperPower,mul_sum,sum_mul]
    _ ≤ _ := by
      rw [mul_comm (C^p)]
      gcongr

end
end CliquePowers
