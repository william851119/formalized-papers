import CliquePowers.RatioCalculus

namespace CliquePowers

open Finset Set
noncomputable section

private theorem reciprocal_continuous {a k : ℕ} {x : ℝ} (hx : (a+k : ℕ) - (1:ℝ) < x) :
    ContinuousAt (reciprocals a k) x := by
  induction k with
  | zero =>
    rw [show reciprocals a 0 = fun _ => 0 by funext z; simp [reciprocals]]
    exact continuousAt_const
  | succ k ih =>
    have hk : ((a+k:ℕ):ℝ) < x := by push_cast at hx ⊢; linarith
    rw [show reciprocals a (k+1) = fun z => reciprocals a k z + 1/(z-(a+k:ℕ)) by
      funext z; simp [reciprocals,sum_range_succ]]
    exact (ih (by linarith)).add (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_pos.mpr hk).ne')

private theorem reciprocal_bracket {j m n : ℕ} {p : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hp : (n:ℝ) < (p-1)*m) :
    ∃ a b : ℝ, (j+m+n : ℕ) - (1:ℝ) < a ∧ a ≤ b ∧
      p-1 < reciprocals (j+m) n a / reciprocals j m a ∧
      reciprocals (j+m) n b / reciprocals j m b < p-1 := by
  let edge : ℝ := (j+m+n : ℕ)-1
  let c : ℝ := (p-1)*m+1
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < p-1 := by by_contra! bad; nlinarith [mul_nonpos_of_nonpos_of_nonneg bad hm'.le]
  have hc : 0 < c := by dsimp [c]; positivity
  let a := edge + 1/c
  have ha : edge < a := by dsimp [a]; linarith [one_div_pos.mpr hc]
  let δ : ℝ := 1 + 1/c + n*(m+n)/((p-1)*m-n)
  have he : 0 < (p-1)*m-n := sub_pos.mpr hp
  have hfraction : 0 ≤ (n:ℝ)*(m+n)/((p-1)*m-n) := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let b := edge+δ
  have hab : a ≤ b := by dsimp [a,b,δ]; linarith
  have hag : (j+m : ℕ) - (1:ℝ) < a := by
    dsimp [edge] at ha; push_cast at ha ⊢; linarith
  have hbg := hag.trans_le hab
  refine ⟨a,b,ha,hab,(lt_div_iff₀ (reciprocal_pos hm hag)).mpr ?_,
    (div_lt_iff₀ (reciprocal_pos hm hbg)).mpr ?_⟩
  · have high : c ≤ reciprocals (j+m) n a := by
      have hterm := single_le_sum (s := range n)
        (f := fun i => 1 / (a - (j+m+i : ℕ)))
        (fun i hi => by
          have hh : j+m+i+1 ≤ j+m+n := by grind
          have hh' : ((j+m+i : ℕ) : ℝ)+1 ≤ (j+m+n : ℕ) := by exact_mod_cast hh
          dsimp [edge] at ha
          exact (one_div_pos.mpr (by linarith)).le)
        (show n-1 ∈ range n by simp; omega)
      have hlast : ((j+m+(n-1) : ℕ) : ℝ) = edge := by
        dsimp [edge]
        rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast; ring
      simpa [hlast,a,reciprocals] using hterm
    have low : reciprocals j m a ≤ m := by
      calc
        _ ≤ ∑ _i ∈ range m, (1:ℝ) := by
          apply sum_le_sum
          intro i hi
          have h : i+1 ≤ m := by grind
          have h' : (i:ℝ)+1 ≤ m := by exact_mod_cast h
          have ha' := ha
          dsimp [edge] at ha'
          push_cast at ha' ⊢
          exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (by linarith) |>.trans_eq (by norm_num)
        _ = _ := by simp
    have := mul_le_mul_of_nonneg_left low hq.le
    dsimp [c] at high
    linarith
  · have hb : b-(j:ℝ) > 0 := by
      dsimp [b,edge]; push_cast; linarith
    have late : reciprocals (j+m) n b ≤ n/δ := by
      calc
        _ ≤ ∑ i ∈ range n, 1/δ := by
          apply sum_le_sum
          intro i hi
          have hh : i+1 ≤ n := by grind
          have hh' : (i:ℝ)+1 ≤ n := by exact_mod_cast hh
          apply one_div_le_one_div_of_le hδ
          dsimp [b,edge]; push_cast; linarith
        _ = _ := by simp [div_eq_mul_inv]
    have early : (m:ℝ)/(b-j) ≤ reciprocals j m b := by
      calc
        _ = ∑ i ∈ range m, 1/(b-j) := by simp [div_eq_mul_inv]
        _ ≤ _ := by
          apply sum_le_sum
          intro i hi
          apply one_div_le_one_div_of_le
          · have hh : i+1 ≤ m := by grind
            have hh' : (i:ℝ)+1 ≤ m := by exact_mod_cast hh
            dsimp [b,edge]; push_cast; linarith
          · push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i]
    refine late.trans_lt ((lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left early hq.le)))
    rw [← mul_div_assoc, div_lt_div_iff₀ hδ hb]
    have hcδ : (n:ℝ)*(m+n) < ((p-1)*m-n)*δ := by
      dsimp [δ]
      rw [mul_add ((p-1)*m-n) (1+1/c), mul_div_cancel₀ _ he.ne']
      linarith [mul_pos he (show 0 < 1+1/c by positivity)]
    dsimp [b,edge]
    push_cast
    nlinarith

theorem reciprocal_critical {j m n : ℕ} {p : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hp : (n:ℝ) < (p-1)*m) :
    ∃ s : ℝ, (j+m+n : ℕ) - (1:ℝ) < s ∧
      reciprocals (j+m) n s / reciprocals j m s = p-1 := by
  obtain ⟨a,b,ha,hab,high,low⟩ := reciprocal_bracket (j:=j) hm hn hp
  let f := fun x => reciprocals (j+m) n x / reciprocals j m x
  have hc : ContinuousOn f (Icc a b) := by
    intro x hx
    have hx' := ha.trans_le hx.1
    have he : (j+m : ℕ) - (1:ℝ) < x := by
      push_cast at hx' ⊢; linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact ((reciprocal_continuous hx').div (reciprocal_continuous he)
      (reciprocal_pos hm he).ne').continuousWithinAt
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc' hab hc (show p-1 ∈ Icc (f b) (f a) from
    ⟨low.le, high.le⟩)
  exact ⟨s,ha.trans_le hs.1,eq⟩

end
end CliquePowers
