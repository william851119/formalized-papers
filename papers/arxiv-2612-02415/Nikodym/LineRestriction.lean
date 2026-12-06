import Nikodym.Hilbert
import Mathlib.Algebra.Polynomial.Roots

/-! Total degree and jet multiplicity under restriction to an affine line. -/

namespace Nikodym
open MvPolynomial
noncomputable section
variable {E : Type*} [Field E] {d : ℕ}

def linePoint (p v : Fin d → E) (t : E) : Fin d → E := fun i => p i + t * v i

def lineRestriction (p v : Fin d → E) : GridPolynomial E d →+* Polynomial E :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (p i) + Polynomial.X * Polynomial.C (v i))

theorem eval_lineRestriction (p v : Fin d → E) (f : GridPolynomial E d) (t : E) :
    (lineRestriction p v f).eval t = eval (linePoint p v t) f := by
  have h : (Polynomial.evalRingHom t).comp (lineRestriction p v) = eval (linePoint p v t) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [lineRestriction]
    · intro i
      simp [lineRestriction, linePoint]
      exact mul_comm _ _
  exact RingHom.congr_fun h f

theorem natDegree_lineRestriction_le (p v : Fin d → E) (f : GridPolynomial E d) :
    (lineRestriction p v f).natDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod]
  apply (Polynomial.natDegree_mul_le ..).trans
  simp only [lineRestriction, eval₂Hom_C, Polynomial.natDegree_C, Nat.zero_add]
  apply (Polynomial.natDegree_prod_le ..).trans
  apply le_trans (b := ∑ i, m i)
  · apply Finset.sum_le_sum
    intro i _
    simp only [map_pow, eval₂Hom_X']
    apply (Polynomial.natDegree_pow_le ..).trans
    have hi : (Polynomial.C (p i) + Polynomial.X * Polynomial.C (v i)).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le ..).trans (max_le (by simp)
        ((Polynomial.natDegree_mul_le ..).trans (by simp)))
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (m i) hi
  · simpa only [← Finsupp.sum_fintype m (fun _ s => s) (fun _ => rfl)] using le_totalDegree hm

theorem line_jet_dvd (p v : Fin d → E) (t : E) (n : ℕ) {f : GridPolynomial E d}
    (hf : f ∈ RingHom.ker (eval (linePoint p v t)) ^ n) :
    (Polynomial.X - Polynomial.C t) ^ n ∣ lineRestriction p v f := by
  let J : Ideal (Polynomial E) := Ideal.span {Polynomial.X - Polynomial.C t}
  have h : RingHom.ker (eval (linePoint p v t)) ≤ J.comap (lineRestriction p v) := by
    intro g hg
    change lineRestriction p v g ∈ Ideal.span {Polynomial.X - Polynomial.C t}
    rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot]
    exact (eval_lineRestriction p v g t).trans hg
  have hm := ((pow_le_pow_left' h n).trans (Ideal.le_comap_pow (lineRestriction p v) n)) hf
  simpa only [Ideal.mem_comap, J, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hm

theorem eq_zero_of_jet_roots (S : Finset E) (n : ℕ) (hn : 0 < n) (f : Polynomial E)
    (dsmall : f.natDegree < S.card * n)
    (h : ∀ t ∈ S, (Polynomial.X - Polynomial.C t)^n ∣ f) : f = 0 := by
  classical
  by_contra hne
  have count (t : E) (ht : t ∈ S) : n ≤ f.roots.count t := by
    rw [Polynomial.count_roots, Polynomial.le_rootMultiplicity_iff hne]
    exact h t ht
  have incl : S ⊆ f.roots.toFinset := fun t ht =>
    Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (hn.trans_le (count t ht)))
  have bound : S.card * n ≤ f.natDegree := calc
    S.card * n = ∑ _ ∈ S, n := by simp
    _ ≤ ∑ t ∈ S, f.roots.count t := Finset.sum_le_sum count
    _ ≤ ∑ t ∈ f.roots.toFinset, f.roots.count t := Finset.sum_le_sum_of_subset_of_nonneg incl (by simp)
    _ = f.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ _ := Polynomial.card_roots' f
  omega

end
end Nikodym
