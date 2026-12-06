import Kakeya.Lines
import Kakeya.HasseFormula
import Kakeya.Dehomogenize

/-! Restrictions and the root count with distinct parameters from §2. -/

namespace Spread
open MvPolynomial Kakeya
noncomputable section
variable {F σ : Type*} [Field F]

/-- Definition 2.3. The affine flat is given by its base and parameter directions. -/
def flatRestriction {r : ℕ} (a : σ → F) (b : Fin r → σ → F) :
    Poly σ F →ₐ[F] Poly (Fin r) F :=
  aeval fun j ↦ C (a j) + ∑ k, C (b k j) * X k

theorem eval_flatRestriction {r : ℕ} (a : σ → F) (b : Fin r → σ → F)
    (t : Fin r → F) (f : Poly σ F) :
    eval t (flatRestriction a b f) = eval (fun j ↦ a j + ∑ k, b k j * t k) f := by
  have eq : (eval t).comp (flatRestriction a b).toRingHom = eval (fun j ↦ a j + ∑ k, b k j * t k) := by
    apply MvPolynomial.ringHom_ext
    · intro s; simp [flatRestriction]
    · intro j; simp [flatRestriction]
  exact DFunLike.congr_fun eq f

/-- Proposition 2.6 in threshold form, including the zero polynomial. -/
theorem line_zero_of_orders [Fintype σ] (a b : σ → F) (f : Poly σ F) (T : Finset F) (m : F → ℕ)
    (orders : ∀ t ∈ T, (Polynomial.X - Polynomial.C t)^(m t) ∣ lineRestriction a b f)
    (large : f.totalDegree < ∑ t ∈ T, m t) : lineRestriction a b f = 0 := by
  classical
  let g := lineRestriction a b f
  by_contra hn
  have count (t) (ht : t ∈ T) : m t ≤ g.roots.count t := by
    rw [Polynomial.count_roots, Polynomial.le_rootMultiplicity_iff hn]
    exact orders t ht
  have upper : ∑ t ∈ T, m t ≤ f.totalDegree := calc
    _ ≤ ∑ t ∈ T, g.roots.count t := Finset.sum_le_sum count
    _ ≤ ∑ t ∈ T ∪ g.roots.toFinset, g.roots.count t :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by intros; omega)
    _ = g.roots.card := Multiset.sum_count_eq_card (fun t h ↦ Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h))
    _ ≤ g.natDegree := Polynomial.card_roots' g
    _ ≤ f.totalDegree := natDegree_lineRestriction_le a b f
  exact large.not_ge upper

end
end Spread
