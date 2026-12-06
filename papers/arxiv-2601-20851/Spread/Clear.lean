import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Spread
open MvPolynomial
open scoped Classical
noncomputable section
variable {F σ τ : Type*} [Field F] [Fintype σ]

/-- Clearing a common denominator in every coordinate of a polynomial family. -/
def cleared (g : MvPolynomial σ F) (top : σ → MvPolynomial τ F) (bot : MvPolynomial τ F) :
    MvPolynomial τ F :=
  ∑ a∈g.support, C (coeff a g) * (∏ j, (top j)^(a j)) * bot^(g.totalDegree-a.degree)

theorem eval_cleared {E : Type*} [Field E] (φ : F →+* E) (x : τ → E)
    (g : MvPolynomial σ F) (u : σ → MvPolynomial τ F) (b : MvPolynomial τ F)
    (hb : eval₂Hom φ x b≠0) :
    eval₂Hom φ x (cleared g u b) =
      eval₂Hom φ (fun j ↦ eval₂Hom φ x (u j)/eval₂Hom φ x b) g * (eval₂Hom φ x b)^g.totalDegree := by
  let ψ:=eval₂Hom φ x
  change ψ (cleared g u b)=eval₂Hom φ (fun j ↦ ψ (u j)/ψ b) g * (ψ b)^g.totalDegree
  conv_rhs => lhs; rw [g.as_sum,map_sum]
  simp only [cleared,map_sum,map_mul,map_prod,map_pow,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have deg : a.degree≤g.totalDegree := le_totalDegree ha
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp only [div_pow,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,← Finsupp.degree_eq_sum]
  rw [show g.totalDegree=(g.totalDegree-a.degree)+a.degree from (Nat.sub_add_cancel deg).symm] at ⊢
  simp only [Nat.add_sub_cancel,pow_add]
  rw [show ψ (C (coeff a g))=φ (coeff a g) from eval₂_C ..]
  have nz : ψ b≠0 := hb
  field_simp [nz]

end
end Spread
