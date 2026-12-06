import Nikodym.RadicalBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace Nikodym

/-- The product of the chosen radicands, indexed by all subsets of the generators. -/
def subsetRadicand (p : ℕ → ℕ) : (n : ℕ) → BasisIndex n → ℕ
  | 0, _ => 1
  | n+1, j => subsetRadicand p n j.1 * if j.2 = 0 then 1 else p n

private theorem quadraticBasis_zero {R : Type*} [CommRing R] (a : R) :
    QuadraticAlgebra.basis a 0 (0 : Fin 2) = QuadraticAlgebra.mk 1 0 := by
  simp [QuadraticAlgebra.basis, Module.Basis.coe_ofEquivFun]

private theorem quadraticBasis_one {R : Type*} [CommRing R] (a : R) :
    QuadraticAlgebra.basis a 0 (1 : Fin 2) = QuadraticAlgebra.mk 0 1 := by
  simp [QuadraticAlgebra.basis, Module.Basis.coe_ofEquivFun]

/-- The monomial for a subset has absolute value equal to the square root of its
product under every sign choice. This also identifies the unsigned integral basis. -/
theorem radicalBasis_abs (p : ℕ → ℕ) (n : ℕ) (s : Signs n) (j : BasisIndex n) :
    |realEval p n s (radicalBasis p n j)| = Real.sqrt (subsetRadicand p n j) := by
  induction n with
  | zero =>
    change |((Module.Basis.singleton Unit ℤ j : ℤ) : ℝ)| = Real.sqrt (1:ℕ)
    simp
  | succ n ih =>
    obtain ⟨s,sgn⟩ := s
    obtain ⟨j,b⟩ := j
    change |realEval p (n+1) (s,sgn) (((radicalBasis p n).smulTower
      (QuadraticAlgebra.basis (p n : radicalOrder p n) 0)) (j,b))| = _
    rw [Module.Basis.smulTower_apply]
    fin_cases b <;> dsimp only [Prod.fst, Prod.snd]
    · change |realEval p (n+1) (s,sgn) (radicalBasis p n j • QuadraticAlgebra.basis (p n : radicalOrder p n) 0 0)| = _
      rw [quadraticBasis_zero]
      change |realEval p n s (radicalBasis p n j * 1) + realEval p n s (radicalBasis p n j * 0) * _| = _
      simpa [subsetRadicand] using ih s j
    · change |realEval p (n+1) (s,sgn) (radicalBasis p n j • QuadraticAlgebra.basis (p n : radicalOrder p n) 0 1)| = _
      rw [quadraticBasis_one]
      change |realEval p n s (radicalBasis p n j * 0) + realEval p n s (radicalBasis p n j * 1) * _| = _
      simp [subsetRadicand, abs_mul, ih, Real.sqrt_mul (Nat.cast_nonneg _ : (0:ℝ) ≤ _),
        apply_ite abs]

theorem subsetRadicand_le_prod (p : ℕ → ℕ) (n : ℕ) (hp : ∀ i < n, 1 ≤ p i) (j : BasisIndex n) :
    subsetRadicand p n j ≤ ∏ i ∈ Finset.range n, p i := by
  induction n with
  | zero => simp [subsetRadicand]
  | succ n ih =>
    rw [subsetRadicand, Finset.prod_range_succ]
    apply Nat.mul_le_mul (ih (fun i hi ↦ hp i (by omega)) j.1)
    split
    · exact hp n (by omega)
    · rfl

theorem radicalBasis_bound (p : ℕ → ℕ) (n : ℕ) (hp : ∀ i < n, 1 ≤ p i)
    (s : Signs n) (j : BasisIndex n) :
    |realEval p n s (radicalBasis p n j)| ≤ (∏ i ∈ Finset.range n, p i : ℕ) := by
  rw [radicalBasis_abs]
  have hj := subsetRadicand_le_prod p n hp j
  have one : 1 ≤ ∏ i ∈ Finset.range n, p i :=
    Finset.one_le_prod' (fun i hi ↦ hp i (Finset.mem_range.mp hi))
  have bound : (subsetRadicand p n j : ℝ) ≤ (∏ i ∈ Finset.range n, p i : ℕ) := by exact_mod_cast hj
  apply (Real.sqrt_le_sqrt bound).trans
  apply (Real.sqrt_le_iff).mpr
  have H : (1:ℝ) ≤ (∏ i ∈ Finset.range n, p i : ℕ) := by exact_mod_cast one
  exact ⟨by positivity,by nlinarith [sq_nonneg ((∏ i ∈ Finset.range n, p i : ℕ) - (1:ℝ))]⟩

end Nikodym
