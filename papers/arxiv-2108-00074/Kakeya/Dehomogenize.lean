import Kakeya.Hasse

/-! Specializing the distinguished coordinate of a homogeneous polynomial. -/

namespace Kakeya
open MvPolynomial
noncomputable section
variable {n : ℕ} {F : Type*} [Field F]

def splitExponent : (Fin (n+1) →₀ ℕ) ≃ (Fin n →₀ ℕ) × ℕ where
  toFun m := (m.tail,m 0)
  invFun m := m.1.cons m.2
  left_inv _ := Finsupp.cons_tail _
  right_inv _ := by simp

theorem degree_cons (m : Fin n →₀ ℕ) (j : ℕ) : (m.cons j).degree = j+m.degree := by
  simp only [Finsupp.degree_eq_sum,Fin.sum_univ_succ,
    Finsupp.cons_zero,Finsupp.cons_succ]

def specializeAt (c : F) : Poly (Fin (n+1)) F →+* Poly (Fin n) F :=
  (Polynomial.evalRingHom (C c)).comp (finSuccEquiv F n).toRingHom

@[simp] theorem specializeAt_C (c x : F) : specializeAt (n:=n) c (C x) = C x := by
  simp [specializeAt,finSuccEquiv_apply]

@[simp] theorem specializeAt_X_zero (c : F) : specializeAt (n:=n) c (X 0) = C c := by
  simp [specializeAt,finSuccEquiv_X_zero]

@[simp] theorem specializeAt_X_succ (c : F) (i : Fin n) : specializeAt c (X i.succ) = X i := by
  simp [specializeAt,finSuccEquiv_X_succ]

theorem eval_specializeAt (c : F) (b : Fin n → F) (f : Poly (Fin (n+1)) F) :
    eval b (specializeAt c f) = eval (Fin.cons c b) f := by
  have eq : (eval b).comp (specializeAt c) = eval (Fin.cons c b) := by
    apply MvPolynomial.ringHom_ext
    · intro s; simp
    · intro i; refine Fin.cases (by simp) (fun j ↦ by simp) i
  exact DFunLike.congr_fun eq f

theorem coeff_specializeAt_zero (f : Poly (Fin (n+1)) F) (m : Fin n →₀ ℕ) :
    coeff m (specializeAt 0 f) = coeff (m.cons 0) f := by
  simpa only [specializeAt,RingHom.comp_apply,Polynomial.coe_evalRingHom,map_zero,
    ← Polynomial.coeff_zero_eq_eval_zero] using finSuccEquiv_coeff_coeff m f 0

/-- Specialization at one respects the Hasse derivatives in every horizontal direction. -/
theorem eval_hasse_specializeAt (c : F) (b : Fin n → F) (i : Fin n →₀ ℕ) (f : Poly (Fin (n+1)) F) :
    eval b (hasse i (specializeAt c f)) = eval (Fin.cons c b) (hasse (i.cons 0) f) := by
  rw [eval_hasse,eval_hasse,← coeff_specializeAt_zero]
  have eq : (shift b).toRingEquiv.toRingHom.comp (specializeAt c) =
      (specializeAt 0).comp (shift (Fin.cons c b)).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x; simp [shift]
    · intro j
      refine Fin.cases (by simp [shift]) (fun t ↦ by simp [shift]) j
  exact congrArg (coeff i) (DFunLike.congr_fun eq f)

/-- Inside one homogeneous degree, setting the distinguished coordinate to one
retains the coefficient indexed by each full monomial. -/
theorem coeff_specializeAt_one {D : ℕ} (f : Poly (Fin (n+1)) F) (hom : f.IsHomogeneous D)
    (m : Fin n →₀ ℕ) (j : ℕ) (weight : m.degree+j=D) :
    coeff m (specializeAt 1 f) = coeff (m.cons j) f := by
  classical
  change coeff m (Polynomial.eval (C (1:F)) (finSuccEquiv F n f)) = _
  rw [map_one,Polynomial.eval_eq_sum,Polynomial.sum,coeff_sum]
  simp only [one_pow,mul_one,finSuccEquiv_coeff_coeff]
  apply Finset.sum_eq_single j
  · intro i _ ne
    by_contra nz
    have deg : (m.cons i).degree = D := by rw [Finsupp.degree_eq_weight_one]; exact hom nz
    rw [degree_cons] at deg
    omega
  · intro miss
    rw [← finSuccEquiv_coeff_coeff, Polynomial.notMem_support_iff.mp miss,coeff_zero]

theorem top_component_ne_zero {σ : Type*} {f : Poly σ F} (hf : f ≠ 0) :
    homogeneousComponent f.totalDegree f ≠ 0 := by
  classical
  obtain ⟨m,hm,deg⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf) (fun m ↦ m.degree)
  have eq : m.degree = f.totalDegree := deg.symm
  intro h
  have cf := congrArg (coeff m) h
  rw [coeff_homogeneousComponent,if_pos eq,coeff_zero] at cf
  exact mem_support_iff.mp hm cf

/-- A nonzero homogeneous polynomial stays nonzero after this specialization. -/
theorem specializeAt_one_ne_zero {D : ℕ} {f : Poly (Fin (n+1)) F} (hom : f.IsHomogeneous D)
    (nz : f ≠ 0) : specializeAt 1 f ≠ 0 := by
  obtain ⟨m,hm⟩ := support_nonempty.mpr nz
  have deg : m.degree = D := by rw [Finsupp.degree_eq_weight_one]; exact hom (mem_support_iff.mp hm)
  have eq : m.tail.degree + m 0 = D := by
    rw [← Finsupp.cons_tail m] at deg
    rw [degree_cons] at deg
    omega
  intro h
  have cf := coeff_specializeAt_one f hom m.tail (m 0) eq
  rw [h,coeff_zero,Finsupp.cons_tail] at cf
  exact mem_support_iff.mp hm cf.symm

theorem support_specializeAt_one (f : Poly (Fin (n+1)) F) {m : Fin n →₀ ℕ}
    (mem : m ∈ (specializeAt 1 f).support) : ∃ j, m.cons j ∈ f.support := by
  classical
  have nz := mem_support_iff.mp mem
  change coeff m (Polynomial.eval (C (1:F)) (finSuccEquiv F n f)) ≠ 0 at nz
  rw [map_one,Polynomial.eval_eq_sum,Polynomial.sum,coeff_sum] at nz
  simp only [one_pow,mul_one,finSuccEquiv_coeff_coeff] at nz
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  exact ⟨j,mem_support_iff.mpr hj⟩

end
end Kakeya
