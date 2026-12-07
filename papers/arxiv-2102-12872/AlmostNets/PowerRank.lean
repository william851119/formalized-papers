import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Ring

namespace AlmostNets
open Finset Matrix
noncomputable section
open scoped Classical
variable {ι τ κ R : Type*} [Fintype τ] [Field R]

/-- The multinomial expansion factors the entrywise power through the
degree-r monomials in the original factorization coordinates. -/
theorem power_factorization (U : Matrix ι τ R) (V : Matrix τ κ R) (r : ℕ) :
    ∃ (L : Matrix ι (Sym τ r) R) (T : Matrix (Sym τ r) κ R),
      Matrix.of (fun i j ↦ ((U*V) i j)^r) = L*T := by
  classical
  refine ⟨Matrix.of fun i a ↦ (a.val.multinomial : R) * (a.val.map (U i)).prod,
    Matrix.of fun a j ↦ (a.val.map (fun s ↦ V s j)).prod,?_⟩
  ext i j
  simp only [Matrix.of_apply,Matrix.mul_apply]
  rw [Finset.sum_pow,Finset.sym_univ]
  apply Finset.sum_congr rfl
  intro m _
  rw [Multiset.prod_map_mul,mul_assoc]

theorem entrywise_power_rank [Fintype ι] [Fintype κ] (U : Matrix ι τ R) (V : Matrix τ κ R) (r : ℕ) :
    (Matrix.of (fun i j ↦ ((U*V) i j)^r)).rank ≤ Nat.multichoose (Fintype.card τ) r := by
  classical
  obtain ⟨L,T,h⟩ := power_factorization U V r
  rw [h,← Sym.card_sym_eq_multichoose τ r]
  exact (Matrix.rank_mul_le_left L T).trans L.rank_le_card_width

end
end AlmostNets
