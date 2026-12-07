import CliquePowers.RatioShape

namespace CliquePowers

open Finset Set
noncomputable section

/-- Interpolation of a link's integral degree on the increasing falling-factorial branch. -/
theorem link_interpolation {k h N : ℕ} (hh : 0<h) (hk : h≤k) (hN : k.choose h ≤ N) :
    ∃ a : ℝ, (k:ℝ)≤a ∧ realChoose a h=N := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have upper (n : ℕ) : n≤(k+n).choose (d+1) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [← Nat.add_assoc,Nat.choose_succ_succ]
      have := Nat.choose_pos (by omega : d≤k+n)
      change n≤(k+n).choose d.succ at ih
      omega
  have co : Continuous (fun z : ℝ => realChoose z (d+1)) := by
    unfold realChoose falling
    fun_prop
  have hn : (N:ℝ) ∈ Icc (realChoose k (d+1)) (realChoose (k+N:ℕ) (d+1)) := by
    simp only [realChoose_natCast,Set.mem_Icc]
    exact ⟨by exact_mod_cast hN,by exact_mod_cast upper N⟩
  obtain ⟨a,ha,eq⟩ := intermediate_value_Icc (by exact_mod_cast Nat.le_add_right k N)
    co.continuousOn hn
  exact ⟨a,ha.1,eq⟩

private theorem gap_to {f : ℕ → ℝ} {t : ℕ}
    (step : ∀ i, i+1<t → f (i+1)+1≤f i) {i j : ℕ} (hi : i≤j) (hj : j<t) :
    f j + (j:ℝ) ≤ f i+i := by
  induction j,hi using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have h₁ := ih (by omega)
    have h₂ := step j hj
    push_cast
    linarith

/-- The decreasing entropy sizes extend a prefix product bound to every later coordinate. -/
theorem lovasz_product {t r : ℕ} {a : ℝ} {x : ℕ → ℝ}
    (hr : 0<r) (ht : r≤t) (ha : (t:ℝ)≤a) (pos : ∀ i, i<t → 0<x i)
    (step : ∀ i, i+1<t → x (i+1)+1≤x i)
    (hprefix : ∏ i ∈ range r, x i ≤ falling a r) :
    ∏ i ∈ range t, x i ≤ falling a t := by
  have tail (j : ℕ) (hj : r≤j) (hjt : j<t) : x j≤a-j := by
    by_contra! bad
    apply hprefix.not_gt
    apply prod_lt_prod_of_nonempty
    · intro i hi
      have hi' : (i:ℝ)<t := by exact_mod_cast (show i<t by grind)
      exact sub_pos.mpr (hi'.trans_le ha)
    · intro i hi
      have g := gap_to step (by grind : i≤j) hjt
      linarith
    · exact nonempty_range_iff.mpr hr.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le ht
  unfold falling at *
  rw [prod_range_add,prod_range_add (fun i => a-(i:ℝ))]
  apply mul_le_mul hprefix
  · apply prod_le_prod
    · intro i hi; exact (pos _ (by grind)).le
    · intro i hi; exact tail _ (by omega) (by grind)
  · exact prod_nonneg fun i hi => (pos _ (by grind)).le
  · apply prod_nonneg
    intro i hi
    have hi' : (i:ℝ)≤(r+l:ℕ) := by exact_mod_cast (show i≤r+l by grind)
    linarith

theorem choose_join_identity (j k : ℕ) (a : ℝ) :
    realChoose a k * realChoose (a+j) j =
      realChoose (a+j) (j+k) * (Nat.choose (j+k) j : ℝ) := by
  have hf : falling (a+j) (j+k) = falling (a+j) j * falling a k := by
    have e := block_append 0 j k (a+j)
    simpa [block_shift] using e
  have hm : (Nat.choose (j+k) j : ℝ)*(j.factorial:ℝ)*k.factorial = (j+k).factorial := by
    rw [Nat.choose_symm_add (a:=j) (b:=k)]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial j k
  unfold realChoose
  rw [hf]
  field_simp
  nlinarith only [congrArg (fun z : ℝ => z * (falling a k * falling (a+j) j)) hm]

end
end CliquePowers
