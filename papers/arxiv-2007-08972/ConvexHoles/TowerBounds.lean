import ConvexHoles.ExactSequences
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace ConvexHoles
noncomputable section

/-- Output of the binary Garcia–Stichtenoth tower at the level with
  at least 3·2^k usable places of degree at most two. The stated upper
  bound is the genus bound plus the contribution of the selected places. -/
def TowerSequenceBounds : Prop :=
  ∀ k s : ℕ, 0<s → s ≤ 3*2^k →
    ∃ (t : ℕ) (X : BinaryExpansion s), ExactSequence X t ∧
      (t:ℝ) ≤ (s:ℝ) + 6*2^k - 4*Real.sqrt (2*(2:ℝ)^k) + 1

/-- Xing–Niederreiter, Theorem 3 and Remark 1, numerical passage from
  the tower estimates to the all-dimensional binary bound. -/
theorem xing_niederreiter_from_tower (tower : TowerSequenceBounds)
    (rational : ∀ s : ℕ, 0<s → s≤2 → ∃ X : BinaryExpansion s, ExactSequence X 0)
    (s : ℕ) (hs : 0<s) :
    ∃ (t : ℕ) (X : BinaryExpansion s), ExactSequence X t ∧
      (t:ℝ) ≤ 5*s - 8*Real.sqrt (((s:ℝ)-1)/3) - 3 := by
  by_cases small : s≤2
  · obtain ⟨X, hX⟩ := rational s hs small
    refine ⟨0, X, hX, ?_⟩
    interval_cases s
    · norm_num
    · have h := Real.sq_sqrt (by norm_num : 0 ≤ ((2:ℝ)-1)/3)
      have bound : Real.sqrt (((2:ℝ)-1)/3) ≤ 7/8 := by
        apply (Real.sqrt_le_left (by norm_num)).mpr
        norm_num
      push_cast
      linarith
  · have ex : ∃ k : ℕ, s≤3*2^k := ⟨s, by have h : s < 2^s := Nat.lt_two_pow_self; omega⟩
    let k := Nat.find ex
    have cap : s≤3*2^k := Nat.find_spec ex
    have lower : 3*2^k ≤ 2*(s-1) := by
      cases h : k with
      | zero => simp; omega
      | succ j =>
        have smallj : ¬ (s≤3*2^j) := Nat.find_min ex (show j<k by omega)
        rw [pow_succ]
        omega
    obtain ⟨t,X,hX,ht⟩ := tower k s hs cap
    refine ⟨t, X, hX, ht.trans ?_⟩
    let a := Real.sqrt (2*(2:ℝ)^k)
    let b := Real.sqrt (((s:ℝ)-1)/3)
    have ha : a^2=2*(2:ℝ)^k := Real.sq_sqrt (by positivity)
    have hsR : (1:ℝ) ≤ s := by exact_mod_cast hs
    have bnn : 0 ≤ ((s:ℝ)-1)/3 := by linarith
    have hb : b^2=((s:ℝ)-1)/3 := Real.sq_sqrt bnn
    have lowR : 3*(2:ℝ)^k ≤ 2*((s:ℝ)-1) := by
      have c : ((s-1:ℕ):ℝ)=(s:ℝ)-1 := by rw [Nat.cast_sub hs]; norm_num
      rw [←c]
      exact_mod_cast lower
    have one : 1≤(2:ℝ)^k := one_le_pow₀ (by norm_num)
    have ap : 0≤a := Real.sqrt_nonneg _
    have bp : 0≤b := Real.sqrt_nonneg _
    have aa : 1≤a := by simpa [a] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2*2^k by linarith)
    have le : a≤2*b := by apply le_of_sq_le_sq _ (by linarith); nlinarith
    change (s:ℝ)+6*2^k-4*a+1 ≤ 5*s-8*b-3
    nlinarith [(show 0 ≤ (2*b-a)*(3*(2*b+a)-4) by
      apply mul_nonneg <;> linarith)]

/-- Xing–Niederreiter, Corollary 1 with its explicit negative
  square-root term. Every dimension in the displayed unbounded family
  has a sequence of quality strictly below three times the dimension. -/
theorem infinitely_many_from_tower (tower : TowerSequenceBounds) :
    ∀ B : ℕ, ∃ (s t : ℕ) (X : BinaryExpansion s),
      B < s ∧ t < 3*s ∧ ExactSequence X t := by
  intro B
  let s := 3*2^B
  have sb : B<s := by dsimp [s]; have h : B < 2^B := Nat.lt_two_pow_self; omega
  obtain ⟨t,X,seq,qual⟩ := tower B s (by omega) le_rfl
  have one : 1≤(2:ℝ)^B := one_le_pow₀ (by norm_num)
  have sq := Real.sq_sqrt (by positivity : 0 ≤ 2*(2:ℝ)^B)
  have pos := Real.sqrt_nonneg (2*(2:ℝ)^B)
  have hs : (s:ℝ)=3*(2:ℝ)^B := by simp [s]
  refine ⟨s,t,X,sb,?_,seq⟩
  have grow : 1 ≤ Real.sqrt (2*(2:ℝ)^B) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2*2^B by linarith)
  have lt : (t:ℝ) < 3*(s:ℝ) := by rw [hs] at qual ⊢; linarith
  exact_mod_cast lt

end
end ConvexHoles
