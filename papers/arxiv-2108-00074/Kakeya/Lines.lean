import Kakeya.Hasse
import Mathlib.Algebra.Polynomial.Roots

/-! Affine lines, polynomial restrictions and the two incidence hypotheses. -/

namespace Kakeya
open MvPolynomial
noncomputable section
variable {F σ : Type*} [Field F]

def linePoint (a b : σ → F) (t : F) : σ → F := fun i ↦ a i + t*b i

def IsKakeya {n : ℕ} (K : Set (Fin n → F)) : Prop :=
  ∀ b : Fin n → F, b ≠ 0 → ∃ a, ∀ t, linePoint a b t ∈ K

def IsAlmostKakeya {n : ℕ} (K : Set (Fin (n+1) → F)) : Prop :=
  ∀ b : Fin n → F, ∃ a, ∀ t, linePoint a (Fin.cons 1 b) t ∈ K

theorem IsKakeya.isAlmostKakeya {n : ℕ} {K : Set (Fin (n+1) → F)} (h : IsKakeya K) :
    IsAlmostKakeya K := fun b ↦ h (Fin.cons 1 b) (fun eq ↦ one_ne_zero (congrFun eq 0))

def lineRestriction (a b : σ → F) : Poly σ F →+* Polynomial F :=
  eval₂Hom Polynomial.C (fun i ↦ Polynomial.C (a i)+Polynomial.X*Polynomial.C (b i))

theorem eval_lineRestriction (a b : σ → F) (f : Poly σ F) (t : F) :
    (lineRestriction a b f).eval t = eval (linePoint a b t) f := by
  have h : (Polynomial.evalRingHom t).comp (lineRestriction a b) = eval (linePoint a b t) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [lineRestriction]
    · intro i
      simp [lineRestriction,linePoint]
      exact mul_comm _ _
  exact RingHom.congr_fun h f

theorem linearFactor_degree (x y : F) :
    (Polynomial.C x+Polynomial.X*Polynomial.C y).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le ..).trans (max_le (by simp) ((Polynomial.natDegree_mul_le ..).trans (by simp)))

theorem natDegree_lineRestriction_le [Fintype σ] (a b : σ → F) (f : Poly σ F) :
    (lineRestriction a b f).natDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),map_mul,map_prod]
  apply (Polynomial.natDegree_mul_le ..).trans
  simp only [lineRestriction,eval₂Hom_C,Polynomial.natDegree_C,Nat.zero_add]
  apply (Polynomial.natDegree_prod_le ..).trans
  apply le_trans (b:=∑ i, m i)
  · apply Finset.sum_le_sum
    intro i _
    simp only [map_pow,eval₂Hom_X']
    exact (Polynomial.natDegree_pow_le ..).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (m i) (linearFactor_degree (a i) (b i)))
  · simpa only [← Finsupp.sum_fintype m (fun _ s ↦ s) (fun _ ↦ rfl)] using le_totalDegree hm

/-- Restricting a polynomial to a line through p preserves its zero at p to
at least the prescribed multiplicity. -/
theorem line_jet_dvd (a b : σ → F) (t : F) (m : ℕ) {f : Poly σ F}
    (hf : Vanishes m (linePoint a b t) f) :
    (Polynomial.X-Polynomial.C t)^m ∣ lineRestriction a b f := by
  let J : Ideal (Polynomial F) := Ideal.span {Polynomial.X-Polynomial.C t}
  have h : RingHom.ker (eval (linePoint a b t)) ≤ J.comap (lineRestriction a b) := by
    intro g hg
    change lineRestriction a b g ∈ Ideal.span {Polynomial.X-Polynomial.C t}
    rw [Ideal.mem_span_singleton,Polynomial.dvd_iff_isRoot]
    exact (eval_lineRestriction a b g t).trans hg
  have hm := ((pow_le_pow_left' h m).trans (Ideal.le_comap_pow (lineRestriction a b) m)) ((vanishes_iff_mem ..).mp hf)
  simpa only [Ideal.mem_comap,J,Ideal.span_singleton_pow,Ideal.mem_span_singleton] using hm

theorem eq_zero_of_line_roots [Fintype F] (f : Polynomial F) (m : ℕ) (hm : 0 < m)
    (small : f.natDegree < Fintype.card F*m)
    (h : ∀ t : F, (Polynomial.X-Polynomial.C t)^m ∣ f) : f=0 := by
  classical
  by_contra hn
  have count (t : F) : m ≤ f.roots.count t := by
    rw [Polynomial.count_roots,Polynomial.le_rootMultiplicity_iff hn]
    exact h t
  have full : f.roots.toFinset = Finset.univ := Finset.eq_univ_of_forall fun t ↦
    Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (hm.trans_le (count t)))
  have bound : Fintype.card F*m ≤ f.natDegree := calc
    _ = ∑ _ : F, m := by simp
    _ ≤ ∑ t : F, f.roots.count t := Finset.sum_le_sum (fun t _ ↦ count t)
    _ = f.roots.card := by rw [← full,Multiset.toFinset_sum_count_eq]
    _ ≤ _ := Polynomial.card_roots' f
  omega

end
end Kakeya
