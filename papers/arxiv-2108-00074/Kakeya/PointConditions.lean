import Kakeya.HasseFormula
import Kakeya.Along
import Mathlib.Algebra.Polynomial.Taylor

namespace Kakeya
open MvPolynomial
noncomputable section
variable {σ F : Type*} [Field F]

theorem shift_hasse (p : σ → F) (i : σ →₀ ℕ) (f : Poly σ F) :
    hasse i (shift p f) = shift p (hasse i f) := by
  have eq : expansion.toRingHom.comp (shift p).toRingEquiv.toRingHom =
      (map (shift p).toRingEquiv.toRingHom).comp (expansion (σ:=σ) (F:=F)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [expansion,shift,algebraMap_eq]
    · intro j
      simp [expansion,shift,algebraMap_eq]
      ring
  change coeff i (expansion (shift p f)) = _
  rw [show expansion (shift p f) = _ from DFunLike.congr_fun eq f,RingHom.comp_apply,coeff_map]
  rfl

theorem hasse_vanishes [Fintype σ] (p : σ → F) (i : σ →₀ ℕ) (m : ℕ) (f : Poly σ F)
    (van : Vanishes m p f) : Vanishes (m-i.degree) p (hasse i f) := by
  classical
  intro j hj
  rw [eval_hasse,← shift_hasse]
  let g := shift p f
  have coeffs (a : σ →₀ ℕ) (ha : a ∈ g.support) : m ≤ a.degree := by
    by_contra! low
    exact (mem_support_iff.mp ha) ((eval_hasse p a f).symm.trans (van a low))
  change coeff j (hasse i g) = 0
  rw [g.as_sum,map_sum,coeff_sum]
  apply Finset.sum_eq_zero
  intro a ha
  by_cases h : i ≤ a
  · have deg : (a-i).degree+i.degree = a.degree := by rw [← map_add,tsub_add_cancel_of_le h]
    have ne : a-i ≠ j := by intro eq; rw [eq] at deg; have := coeffs a ha; omega
    simp [hasse_monomial_index,coeff_monomial,ne]
  · simp [hasse_monomial,h]

variable {n : ℕ}

/-- A line through a specified point uses that point as parameter zero. -/
theorem centered_restriction (a v : σ → F) (t : F) (g : Poly σ F) :
    (lineRestriction a v g).comp (Polynomial.X+Polynomial.C t) = lineRestriction (linePoint a v t) v g := by
  have eq : (Polynomial.aeval (R:=F) (Polynomial.X+Polynomial.C t)).toRingHom.comp (lineRestriction a v) =
      lineRestriction (linePoint a v t) v := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [lineRestriction]
    · intro i
      simp [lineRestriction,linePoint,Polynomial.C_add,Polynomial.C_mul]
      ring
  simpa [Polynomial.aeval_def] using DFunLike.congr_fun eq g

def lineCoefficient (p : Fin (n+1) → F) (b : Fin n → F) (i : Exponent n) (j : ℕ) :
    Poly (Fin (n+1)) F →ₗ[F] F :=
  (Polynomial.lcoeff F j).comp
    ((aeval fun k ↦ Polynomial.C (p k)+Polynomial.X*Polynomial.C (Fin.cons 1 b k)).toLinearMap.comp
      (hasse (i.cons 0)))

theorem lineCoefficient_apply (p : Fin (n+1) → F) (b : Fin n → F) (i : Exponent n) (j : ℕ)
    (f : Poly (Fin (n+1)) F) :
    lineCoefficient p b i j f = (lineRestriction p (Fin.cons 1 b) (hasse (i.cons 0) f)).coeff j := rfl

theorem vanishesAlong_iff (q r R : ℕ) (a : Fin (n+1) → F) (b : Fin n → F) (t : F)
    (f : Poly (Fin (n+1)) F) : VanishesAlong q r R a b t f ↔
    ∀ i : Exponent n, i.degree<r → ∀ j < R-i.degree/q,
      lineCoefficient (linePoint a (Fin.cons 1 b) t) b i j f = 0 := by
  simp only [VanishesAlong,Polynomial.X_sub_C_pow_dvd_iff,Polynomial.X_pow_dvd_iff,
    centered_restriction,lineCoefficient_apply]

/-- All low conditions at a point factor through its order-R jet. -/
theorem low_lineCoefficient (p : Fin (n+1) → F) (b : Fin n → F) (i : Exponent n) (j R : ℕ)
    (low : i.degree+j<R) (f : Poly (Fin (n+1)) F) (h : Vanishes R p f) :
    lineCoefficient p b i j f = 0 := by
  have v := hasse_vanishes p (i.cons 0) R f h
  rw [degree_cons,zero_add] at v
  have p0 : linePoint p (Fin.cons 1 b) 0 = p := by funext k; simp [linePoint]
  have dvd := line_jet_dvd p (Fin.cons 1 b) 0 (R-i.degree) (p0 ▸ v)
  simp only [map_zero,sub_zero,Polynomial.X_pow_dvd_iff] at dvd
  exact dvd j (by omega)

end
end Kakeya
