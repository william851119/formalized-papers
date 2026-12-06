import Spread.JointVanishing
import Spread.Spreadness
import Spread.TestSpace
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

namespace Spread
open MvPolynomial Kakeya
noncomputable section
variable {F : Type*} [Field F] {s : ℕ}

private theorem degree_lt_of_support {σ : Type*} {f : Poly σ F} {U : ℕ} (hf : f ≠ 0)
    (support : ∀ e ∈ f.support, e.degree < U) : f.totalDegree < U := by
  classical
  obtain ⟨e,he,h⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf) (fun e ↦ e.degree)
  exact (show f.totalDegree = e.degree from h) ▸ support e he

private theorem plane_divides {f : Poly (Fin (s+1)) F} (h : specializeAt 0 f = 0) : X 0 ∣ f := by
  let e := finSuccEquiv F s
  have hc : (e f).coeff 0 = 0 := by simpa [e,specializeAt,Polynomial.coeff_zero_eq_eval_zero] using h
  obtain ⟨g,hg⟩ := Polynomial.X_dvd_iff.mpr hc
  refine ⟨e.symm g,e.injective ?_⟩
  simpa [e,finSuccEquiv_X_zero] using hg

private theorem divide_testSpace {f : Poly (Fin (s+1)) F} {U V : ℕ}
    (h : X 0 * f ∈ testSpace F s U V) : f ∈ testSpace F s U V := by
  intro e he
  have mem : Finsupp.single 0 1 + e ∈ (X 0 * f).support :=
    mem_support_iff.mpr (by rw [coeff_X_mul]; exact mem_support_iff.mp he)
  obtain ⟨bound,degree⟩ := mem_testSpace.mp h _ mem
  have eq : (Finsupp.single 0 1 + e).tail = e.tail := by
    ext k; simp [Finsupp.tail_apply]
  rw [eq] at bound
  rw [map_add] at degree
  exact ⟨bound,by omega⟩

variable {ι : Type*} [Fintype ι]

/-- Lemma 4.3. In the selected coordinate chart each marked parameter is
nonzero. The threshold in n is the one furnished by the spread point set. -/
theorem lemma_four_three (a b : ι → Fin s → F) (points : PointsSpread a)
    (T : ι → Finset F) (γ : ℕ) (hγ : 0<γ) (size : ∀ i, (T i).card=γ)
    (away : ∀ i, (0:F) ∉ T i) (c ε : ℝ) (hε : 0<ε) :
    ∃ n₀ : ℕ, ∀ n > n₀, ∀ f ∈ testSpace F s ⌈(1-ε)*(Fintype.card ι:ℝ)^(1/(s:ℝ))*n⌉₊ ⌈(γ:ℝ)*c*n⌉₊,
      (∀ j, ∀ t ∈ T j, JointOrder n (c*n) γ (a j) (b j) t f) → f=0 := by
  obtain ⟨n₀,hn₀⟩ := points ε hε
  refine ⟨n₀,fun n hn f ↦ ?_⟩
  generalize hd : f.totalDegree = D
  induction D using Nat.strong_induction_on generalizing f with
  | h D ih =>
    intro space along
    by_contra nz
    have total := Nat.lt_ceil.mp (degree_lt_of_support nz (fun e he ↦ (mem_testSpace.mp space e he).2))
    have slice : specializeAt 0 f = 0 := by
      by_contra nonzero
      apply nonzero (hn₀ n hn _ ?_ ?_)
      · apply Nat.lt_ceil.mp
        apply degree_lt_of_support nonzero
        intro e he
        have H : e.cons 0 ∈ f.support := mem_support_iff.mpr (by
          rw [← coeff_specializeAt_zero]; exact mem_support_iff.mp he)
        simpa using (mem_testSpace.mp space _ H).1
      · intro j i hi
        rw [eval_hasse_specializeAt]
        have vanish := horizontal_line_zero n (c*n) (a j) (b j) (T j) (size j ▸ hγ) f
          (by rw [size]; simpa [mul_assoc] using total) (by rw [size]; exact along j) i hi
        have atZero := congrArg (Polynomial.eval 0) vanish
        rw [eval_lineRestriction] at atZero
        have atBase : linePoint (Fin.cons 0 (a j)) (Fin.cons 1 (b j)) 0 = Fin.cons 0 (a j) := by
          funext k; simp [linePoint]
        simpa [atBase] using atZero
    obtain ⟨g,hg⟩ := plane_divides slice
    have gn : g ≠ 0 := by rintro rfl; simp [hg] at nz
    have small : g.totalDegree < D := by
      rw [← hd,hg,totalDegree_mul_of_isDomain (X_ne_zero 0) gn,totalDegree_X]; omega
    apply gn (ih _ small g rfl (divide_testSpace (hg ▸ space)) ?_)
    intro j t ht
    have ht0 : t ≠ 0 := fun eq ↦ away j (eq ▸ ht)
    exact jointOrder_cancel_X _ _ _ _ _ _ ht0 _ (hg ▸ along j t ht)

end
end Spread
