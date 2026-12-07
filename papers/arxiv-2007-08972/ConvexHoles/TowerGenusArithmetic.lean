import ConvexHoles.TowerBounds

namespace ConvexHoles
noncomputable section

/-- Binary specialization of the Hurwitz recursion at the simple poles
in Garcia–Stichtenoth, Lemma 2.9. Index zero denotes the rational field K₁. -/
def BinaryGenusRecursion (g : ℕ → ℕ) : Prop :=
  g 0=0 ∧ ∀ n : ℕ, g (n+1)+1=2*g n+2*2^((n+1)/2)

/-- Garcia–Stichtenoth, Theorem 2.10. The parity formulas are written
without subtraction so that both include the rational initial level. -/
theorem binary_tower_genera (g : ℕ → ℕ) (rec : BinaryGenusRecursion g) (k : ℕ) :
    g (2*k)+4*2^k=3*4^k+1 ∧ g (2*k+1)+6*2^k=6*4^k+1 := by
  induction k with
  | zero =>
    have h := rec.2 0
    norm_num [rec.1] at h ⊢
    omega
  | succ k ih =>
    have even := rec.2 (2*k+1)
    have odd := rec.2 (2*k+2)
    rw [show (2*k+1+1)/2=k+1 by omega,pow_succ] at even
    rw [show (2*k+2+1)/2=k+1 by omega,pow_succ] at odd
    simp only [show 2*(k+1)=2*k+2 by omega,pow_succ]
    obtain ⟨hi,hj⟩ := ih
    rw [show 2*k+1+1=2*k+2 by omega] at even
    omega

/-- The genus estimate used at the tower level supporting 3·2^k
binary evaluation places, including the square-root saving. -/
theorem binary_genus_bound (g : ℕ → ℕ) (rec : BinaryGenusRecursion g) (k : ℕ) :
    (g (k+1):ℝ) ≤ 6*2^k - 4*Real.sqrt (2*(2:ℝ)^k) + 1 := by
  let j := k/2
  have c (n : ℕ) : (2:ℝ)^(2*n)=((2:ℝ)^n)^2 := by rw [Nat.mul_comm,pow_mul]
  have ca (n : ℕ) : (4:ℝ)^n=((2:ℝ)^n)^2 := by norm_num [←pow_mul,pow_mul',Nat.mul_comm]
  have nn : 0≤(2:ℝ)^j := by positivity
  rcases (show k=2*j ∨ k=2*j+1 by dsimp [j]; omega) with even|odd
  · have exact := (binary_tower_genera g rec j).2
    have r : (g (2*j+1):ℝ)+6*(2:ℝ)^j=6*(4:ℝ)^j+1 := by exact_mod_cast exact
    rw [even,c j,Real.sqrt_mul (by norm_num),Real.sqrt_sq nn]
    rw [ca] at r
    have sq : Real.sqrt 2≤3/2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith [mul_le_mul_of_nonneg_right sq nn]
  · have exact := (binary_tower_genera g rec (j+1)).1
    have r : (g (2*(j+1)):ℝ)+4*(2:ℝ)^(j+1)=3*(4:ℝ)^(j+1)+1 := by exact_mod_cast exact
    rw [odd,show 2*j+1+1=2*(j+1) by omega,pow_succ,c j,
      show (2:ℝ)*(((2:ℝ)^j)^2*2)=(2*2^j)^2 by ring,
      Real.sqrt_sq (by positivity)]
    rw [pow_succ,pow_succ,ca] at r
    linarith

private def upperGenus : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*upperGenus n+2*2^((n+1)/2)-1

private theorem upperGenus_recursion : BinaryGenusRecursion upperGenus := by
  refine ⟨rfl,fun n => ?_⟩
  have pos : 0<(2:ℕ)^((n+1)/2) := pow_pos (by omega) _
  change 2*upperGenus n+2*2^((n+1)/2)-1+1=2*upperGenus n+2*2^((n+1)/2)
  omega

/-- For the digital sequence construction, the one-sided genus recursion
proved using the coefficient of the quadratic root suffices. -/
theorem binary_genus_bound_of_le (g : ℕ → ℕ) (rational : g 0=0)
    (step : ∀ n,g (n+1)+1≤2*g n+2*2^((n+1)/2)) (k : ℕ) :
    (g (k+1):ℝ) ≤ 6*2^k - 4*Real.sqrt (2*(2:ℝ)^k) + 1 := by
  have dominated : ∀ n,g n≤upperGenus n := by
    intro n
    induction n with
    | zero => simp [rational,upperGenus]
    | succ n ih =>
      have h := step n
      have e := upperGenus_recursion.2 n
      omega
  exact (show (g (k+1):ℝ)≤upperGenus (k+1) by exact_mod_cast dominated _).trans
    (binary_genus_bound upperGenus upperGenus_recursion k)

end
end ConvexHoles
