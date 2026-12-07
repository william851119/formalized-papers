import CliquePowers.RatioCalculus

namespace CliquePowers
open Finset

/-- Consecutive products of effective alphabet sizes in Appendix A. -/
noncomputable def profileBlock (x : ℕ → ℝ) (start count : ℕ) :=
  ∏ i ∈ range count, x (start+i)

theorem profileBlock_append (x : ℕ → ℝ) (a m n : ℕ) :
    profileBlock x a (m+n) = profileBlock x a m * profileBlock x (a+m) n := by
  simp [profileBlock, prod_range_add, Nat.add_assoc]

private theorem scaled_power {b z p : ℝ} {m n : ℕ}
    (hb : 0<b) (hb1 : b≤1) (hz : 0<z) (hz1 : z≤1)
    (middle : z^m≤b) (expo : (m:ℝ)*(p-1)≤n) : z^n≤b^(p-1) := by
  by_cases hp : 1 ≤ p
  · calc z^n = z^(n:ℝ) := (Real.rpow_natCast ..).symm
         _ ≤ z^((m:ℝ)*(p-1)) := Real.rpow_le_rpow_of_exponent_ge hz hz1 expo
         _ = (z^m)^(p-1) := Real.rpow_natCast_mul hz.le m _
         _ ≤ b^(p-1) := Real.rpow_le_rpow (by positivity) middle (by linarith)
  · exact (pow_le_one₀ hz.le hz1).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by linarith))

/-- (8) in normalized coordinates. In the second case the last middle ratio
bounds each tail factor above and each middle factor below. -/
theorem weighted_blocks_gt_one (q : ℕ → ℝ) (j m n : ℕ) {p : ℝ} (hm : 0<m) (hp : 0<p)
    (pos : ∀ i, i<j+m+n → 0<q i) (expo : (m:ℝ)*(p-1)≤n)
    (before : ∀ a b, a≤b → b<j+m+n → 1<q b → 1≤q a)
    (after : ∀ a b, a≤b → b<j+m+n → q a≤1 → q b≤q a)
    (full : 1 < profileBlock q 0 (j+m+n)) :
    1 < profileBlock q 0 j * (profileBlock q j m)^p := by
  let A := profileBlock q 0 j
  let B := profileBlock q j m
  let C := profileBlock q (j+m) n
  have apos : 0<A := prod_pos fun i hi => pos (0+i) (by have := mem_range.mp hi; omega)
  have bpos : 0<B := prod_pos fun i hi => pos (j+i) (by have := mem_range.mp hi; omega)
  have prod : 1 < A*B*C := by simpa only [profileBlock_append,zero_add,mul_assoc] using full
  by_cases high : 1 < B
  · have someHigh : ∃ i ∈ range m, 1 < q (j+i) := by
      by_contra! h
      exact high.not_ge (prod_le_one (fun i hi => (pos _ (by have := mem_range.mp hi; omega)).le) h)
    obtain ⟨i,hi,big⟩ := someHigh
    have one : 1≤A := one_le_prod fun a ha =>
      before (0+a) (j+i) (by have := mem_range.mp ha; omega) (by have := mem_range.mp hi; omega) big
    exact lt_of_lt_of_le (Real.one_lt_rpow high hp) (le_mul_of_one_le_left (by positivity) one)
  · have bsmall := le_of_not_gt high
    let last := j+m-1
    have endlt : last < j+m+n := by dsimp [last]; omega
    have zpos := pos last endlt
    have zsmall : q last ≤ 1 := by
      by_contra! big
      have h1 (i : ℕ) (hi : i∈range m) : 1 ≤ q (j+i) :=
        before _ _ (by dsimp [last]; have := mem_range.mp hi; omega) endlt big
      have hh : 1<B := by
        calc 1 = ∏ _ ∈ range m, (1:ℝ) := by simp
             _ < B := prod_lt_prod (fun _ _ => one_pos) h1
               ⟨m-1,mem_range.mpr (by omega),by simpa [last, Nat.add_sub_assoc (by omega : 1≤m)] using big⟩
      exact high hh
    have mid : (q last)^m≤B := by
      calc _ = ∏ _ ∈ range m, q last := by simp
           _ ≤ _ := prod_le_prod (fun _ _ => zpos.le) fun i hi => by
             by_cases one : q (j+i) ≤ 1
             · exact after _ _ (by dsimp [last]; have := mem_range.mp hi; omega) endlt one
             · exact zsmall.trans (le_of_not_ge one)
    have tail : C ≤ (q last)^n := by
      calc C ≤ ∏ _ ∈ range n, q last :=
             prod_le_prod (fun i hi => (pos (j+m+i) (by have := mem_range.mp hi; omega)).le)
               fun i hi => after _ _ (by dsimp [last]; omega) (by have := mem_range.mp hi; omega) zsmall
           _ = _ := by simp
    have cap := tail.trans (scaled_power bpos bsmall zpos zsmall mid expo)
    have scale := mul_le_mul_of_nonneg_left cap (mul_pos apos bpos).le
    rw [Real.rpow_sub_one bpos.ne'] at scale
    change 1 < A * B^p
    refine prod.trans_le (scale.trans_eq ?_)
    field_simp

end CliquePowers
