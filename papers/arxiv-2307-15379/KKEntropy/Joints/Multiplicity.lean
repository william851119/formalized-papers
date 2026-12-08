import Kakeya.HasseFormula
import Kakeya.Lines

/-! Multiplicity on a marked line in the sharp joints bound.
The translation calculation uses the Hasse expansion from the Kakeya package
(see its `Kakeya/PointConditions.lean`). The line estimates below are
Proposition 2.3 and Lemma 3.3 of Chao–Yu, arXiv:2307.15380. -/

namespace KKEntropy.Joints
open Kakeya MvPolynomial Finset
noncomputable section
variable {σ K : Type*} [Field K]

private theorem translate_hasse (p : σ → K) (i : σ →₀ ℕ) (f : Poly σ K) :
    hasse i (shift p f) = shift p (hasse i f) := by
  have eq : expansion.toRingHom.comp (shift p).toRingEquiv.toRingHom =
      (map (shift p).toRingEquiv.toRingHom).comp (expansion (σ:=σ) (F:=K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [expansion,shift,algebraMap_eq]
    · intro j
      simp [expansion,shift,algebraMap_eq]
      ring
  change coeff i (expansion (shift p f)) = _
  rw [show expansion (shift p f) = _ from DFunLike.congr_fun eq f,RingHom.comp_apply,coeff_map]
  rfl

theorem derivative_vanishes [Fintype σ] {m : ℕ} {p : σ → K} {f : Poly σ K}
    (h : Vanishes m p f) (i : σ →₀ ℕ) : Vanishes (m-i.degree) p (hasse i f) := by
  classical
  intro j hj
  rw [eval_hasse,← translate_hasse]
  let g := shift p f
  have lower (a : σ →₀ ℕ) (ha : a ∈ g.support) : m ≤ a.degree := by
    by_contra! low
    exact (mem_support_iff.mp ha) ((eval_hasse p a f).symm.trans (h a low))
  change coeff j (hasse i g) = 0
  rw [g.as_sum,map_sum,coeff_sum]
  apply Finset.sum_eq_zero
  intro a ha
  by_cases le : i ≤ a
  · have deg : (a-i).degree+i.degree = a.degree := by rw [← map_add,tsub_add_cancel_of_le le]
    have ne : a-i ≠ j := by intro eq; rw [eq] at deg; have := lower a ha; omega
    simp [hasse_monomial_index,coeff_monomial,ne]
  · simp [hasse_monomial,le]

/-- Counting the roots of a polynomial with their prescribed multiplicities. -/
theorem zero_of_many_roots (g : Polynomial K) (s : Finset K) (r : K → ℕ)
    (roots : ∀ t ∈ s, (Polynomial.X-Polynomial.C t)^(r t) ∣ g)
    (many : g.natDegree < ∑ t ∈ s, r t) : g=0 := by
  classical
  by_contra nonzero
  have bound : ∑ t ∈ s, r t ≤ g.natDegree := calc
    _ ≤ ∑ t ∈ s, g.roots.count t := sum_le_sum fun t ht => by
      rw [Polynomial.count_roots]
      exact (Polynomial.le_rootMultiplicity_iff nonzero).2 (roots t ht)
    _ ≤ ∑ t ∈ s ∪ g.roots.toFinset, g.roots.count t :=
      sum_le_sum_of_subset (subset_union_left (s₂ := g.roots.toFinset))
    _ = g.roots.card := Multiset.sum_count_eq_card fun t ht =>
      mem_union_right _ (Multiset.mem_toFinset.mpr ht)
    _ ≤ _ := Polynomial.card_roots' g
  omega

/-- Proposition 2.3, using distinct parameters on the affine line. -/
theorem vanish_on_line [Fintype σ] (a v : σ → K) (s : Finset K) (r : K → ℕ)
    {f : Poly σ K} (jets : ∀ t ∈ s, Vanishes (r t) (linePoint a v t) f)
    (many : f.totalDegree < ∑ t ∈ s, r t) : lineRestriction a v f=0 :=
  zero_of_many_roots _ s r (fun t ht => line_jet_dvd a v t (r t) (jets t ht))
    ((natDegree_lineRestriction_le a v f).trans_lt many)

/-- Lemma 3.3 in a form that also applies to a line with one marked point. -/
theorem line_derivative_zero [Fintype σ] (a v : σ → K) (s : Finset K) (r : K → ℕ)
    {f : Poly σ K} {n : ℕ} (degree : f.totalDegree≤n)
    (jets : ∀ t ∈ s, Vanishes (r t) (linePoint a v t) f) (i : σ →₀ ℕ)
    (bound : n + (s.card-1)*i.degree < ∑ t ∈ s, r t) :
    lineRestriction a v (hasse i f)=0 := by
  by_cases hi : n < i.degree
  · rw [hasse_eq_zero_of_totalDegree_lt _ _ (degree.trans_lt hi),map_zero]
  have nonempty : s.Nonempty := by
    by_contra! empty
    simp [empty] at bound
  have card : (s.card-1)+1=s.card := Nat.sub_add_cancel nonempty.card_pos
  have sum_bound : ∑ t ∈ s, r t ≤ (∑ t ∈ s, (r t-i.degree))+s.card*i.degree := calc
    _ ≤ ∑ t ∈ s, ((r t-i.degree)+i.degree) := sum_le_sum fun t _ => by omega
    _ = _ := by simp [sum_add_distrib]
  have prod : (s.card-1)*i.degree+i.degree=s.card*i.degree := by
    rw [← Nat.succ_mul]
    exact congrArg (· * i.degree) card
  apply vanish_on_line a v s (fun t => r t-i.degree)
    (fun t ht => derivative_vanishes (jets t ht) i)
  have hd := hasse_totalDegree_le i f
  omega

end
end KKEntropy.Joints
