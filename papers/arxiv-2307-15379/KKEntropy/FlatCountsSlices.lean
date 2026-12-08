import KKEntropy.FlatCountsBasis

/-! Extracting coefficients in the coordinates transverse to a flat.
The remaining polynomial records all derivatives along the flat, at every
point of the flat in the same coordinate system. -/

namespace KKEntropy.Questions.FlatCounts.Jets
open Kakeya MvPolynomial
noncomputable section
variable {K : Type*} [Field K] {k m : ℕ}

/-- Fill the transverse coordinates first, then the coordinates along the flat. -/
def coordinates {T : Type*} {k : ℕ} : {m : ℕ} → (Fin m → T) → (Fin k → T) → Fin (k+m) → T
  | 0, _, y => y
  | _+1, a, y => Fin.cons (a 0) (coordinates (a ∘ Fin.succ) y)

def exponent {k : ℕ} : {m : ℕ} → (Fin m → ℕ) → Exponent k → Exponent (k+m)
  | 0, _, b => b
  | _+1, a, b => (exponent (a ∘ Fin.succ) b).cons (a 0)

theorem exponent_degree (a : Fin m → ℕ) (b : Exponent k) :
    (exponent a b).degree = (∑ j, a j) + b.degree := by
  induction m with
  | zero => simp [exponent]
  | succ m ih =>
    have cons_degree (c : Exponent (k+m)) (j : ℕ) : (c.cons j).degree=j+c.degree := by
      simp only [Finsupp.degree_eq_sum,Fin.sum_univ_succ,Finsupp.cons_zero,Finsupp.cons_succ]
    simp [exponent,cons_degree,ih,Fin.sum_univ_succ,add_assoc]

/-- The coefficient of the transverse monomial, as a polynomial on the flat. -/
def slice {k : ℕ} : {m : ℕ} → (Fin m → ℕ) → Poly (Fin (k+m)) K → Poly (Fin k) K
  | 0, _, f => f
  | m+1, a, f => slice (a ∘ Fin.succ) ((finSuccEquiv K (k+m) f).coeff (a 0))

theorem slice_coeff (a : Fin m → ℕ) (b : Exponent k) (f : Poly (Fin (k+m)) K) :
    coeff b (slice a f) = coeff (exponent a b) f := by
  induction m with
  | zero => rfl
  | succ m ih => exact (ih _ _).trans (finSuccEquiv_coeff_coeff _ _ _)

theorem slice_degree (a : Fin m → ℕ) (f : Poly (Fin (k+m)) K) :
    (slice a f).totalDegree ≤ f.totalDegree := by
  apply Finset.sup_le
  intro b hb
  have h := mem_support_iff.mp hb
  rw [slice_coeff] at h
  have bound : (exponent a b).degree ≤ f.totalDegree := le_totalDegree (mem_support_iff.mpr h)
  rw [exponent_degree] at bound
  change b.degree ≤ f.totalDegree
  omega

private theorem shift_tail (y : Fin k → K) (f : Poly (Fin (k+1)) K) :
    (finSuccEquiv K k (shift (Fin.cons 0 y) f)) =
      Polynomial.map (shift y).toRingEquiv.toRingHom (finSuccEquiv K k f) := by
  have eq : (finSuccEquiv K k).toRingEquiv.toRingHom.comp
      (shift (Fin.cons 0 y)).toRingEquiv.toRingHom =
      (Polynomial.mapRingHom (shift y).toRingEquiv.toRingHom).comp
        (finSuccEquiv K k).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [shift,finSuccEquiv_apply]
    · intro j
      refine Fin.cases (by simp [shift,finSuccEquiv_apply]) (fun i => ?_) j
      simp [shift,finSuccEquiv_apply]
  exact DFunLike.congr_fun eq f

theorem slice_shift (a : Fin m → ℕ) (y : Fin k → K) (f : Poly (Fin (k+m)) K) :
    slice a (shift (coordinates 0 y) f) = shift y (slice a f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change slice (a ∘ Fin.succ) ((finSuccEquiv K (k+m)
      (shift (Fin.cons 0 (coordinates (m:=m) 0 y)) f)).coeff (a 0)) = _
    rw [shift_tail,Polynomial.coeff_map]
    exact ih _ _

theorem eval_hasse_slice (a : Fin m → ℕ) (b : Exponent k) (y : Fin k → K)
    (f : Poly (Fin (k+m)) K) :
    eval y (hasse b (slice a f)) =
      eval (coordinates 0 y) (hasse (exponent a b) f) := by
  rw [eval_hasse,eval_hasse,←slice_shift,slice_coeff]

end
end KKEntropy.Questions.FlatCounts.Jets
