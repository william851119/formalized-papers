import Nikodym.DigitMatching
import Mathlib.Data.Real.Sqrt

/-! The parabola construction with a fixed trace-square level, in two dimensions (§3.2). -/

namespace Nikodym

variable {R K ι : Type*} [CommRing R] [Field K] [Fintype ι] {h : ℕ}

/-- In the plane equality of the two trace fibers leaves the square norm of the
difference. Thus lifting one line equation determines the incident point. -/
theorem plane_trace_matching (σ : Fin h → R →+* ℝ) (red : R →+* K)
    (square : ∀ z : R, z ≠ 0 → 1 ≤ traceEval σ (z^2)) (X Y : Set R)
    (sphere : ∀ x ∈ X, ∀ x' ∈ X, traceEval σ (x'^2) = traceEval σ (x^2))
    (level : ∀ y ∈ Y, ∀ y' ∈ Y, traceEval σ y' = traceEval σ y)
    (lift : ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y,
      red (y'-y-x*(x'-x)) = 0 → y'-y-x*(x'-x) = 0) :
    IsInducedMatching (digitProduct red X Y 1) := by
  classical
  let P := digitProduct red X Y 1
  have xrep (p : P) : ∃ x ∈ X, red x = p.val 0 := p.property 0 (Set.mem_univ _)
  have yrep (p : P) : ∃ y ∈ Y, red y = p.val (0 : Fin 1).succ := p.property (0 : Fin 1).succ (Set.mem_univ _)
  choose x hx redx using xrep
  choose y hy redy using yrep
  apply matching_of_slopes P (fun p _ ↦ red (x p))
  intro p p' hit
  have he := hit (0 : Fin 1)
  rw [← redx p, ← redx p', ← redy p, ← redy p'] at he
  have eq := lift (x p) (hx p) (x p') (hx p') (y p) (hy p) (y p') (hy p')
    (by simp [he])
  have traceprod : traceEval σ (x p*(x p'-x p)) = 0 := by
    rw [← sub_eq_zero.mp eq, traceEval_sub, level _ (hy p) _ (hy p'), sub_self]
  have delta : (x p'-x p)^2 = (x p')^2 - (x p)^2 - 2 • (x p*(x p'-x p)) := by
    simp only [two_smul]
    ring
  have tr : traceEval σ ((x p'-x p)^2) = 0 := by
    rw [delta, traceEval_sub, traceEval_sub, sphere _ (hx p) _ (hx p'), traceEval_nsmul, traceprod]
    simp
  have xe : x p' = x p := by
    apply sub_eq_zero.mp
    by_contra hn
    have h1 := square _ hn
    linarith
  apply Subtype.ext
  funext j
  refine Fin.cases (by rw [← redx, ← redx, xe]) (fun i ↦ ?_) j
  have hi := hit i
  rw [← redx, ← redx, xe, sub_self, mul_zero] at hi
  exact sub_eq_zero.mp hi

/-- The concrete planar bounds on the lifts use radii √T and T. -/
theorem plane_box_matching (B : Module.Basis ι ℤ R) (σ : Fin h → R →+* ℝ) (red : R →+* K)
    (hc : Fintype.card ι = h) (hh : 0 < h) (P T : ℝ) (hP : 1 ≤ P) (T1 : 1 ≤ T)
    (basisBound : ∀ s j, |σ s (B j)| ≤ P)
    (lift : ∀ z : R, red z = 0 → (∀ s, |σ s z| < 10*h^2*P^2*T) → z = 0)
    (square : ∀ z : R, z ≠ 0 → 1 ≤ traceEval σ (z^2))
    (X Y : Set R) (XS : X ⊆ coeffBox B (Real.sqrt T)) (YS : Y ⊆ coeffBox B T)
    (sphere : ∀ x ∈ X, ∀ x' ∈ X, traceEval σ (x'^2) = traceEval σ (x^2))
    (level : ∀ y ∈ Y, ∀ y' ∈ Y, traceEval σ y' = traceEval σ y) :
    IsInducedMatching (digitProduct red X Y 1) := by
  have T0 : 0 < T := by linarith
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have A1 : 1 ≤ (h:ℝ)*P := one_le_mul_of_one_le_of_one_le h1 hP
  have A0 : 0 ≤ (h:ℝ)*P := by linarith
  have leA : (h:ℝ)*P*T ≤ ((h:ℝ)*P)^2*T := by
    apply mul_le_mul_of_nonneg_right _ T0.le
    nlinarith [mul_nonneg A0 (by linarith : 0 ≤ (h:ℝ)*P-1)]
  apply plane_trace_matching σ red square X Y sphere level
  intro x hx x' hx' y hy y' hy' eq
  apply lift _ eq
  intro s
  have b {t : ℝ} {z : R} (hz : z ∈ coeffBox B t) : |σ s z| ≤ (h:ℝ)*P*t := by
    simpa only [hc] using embedding_bound B (σ s) P t (basisBound s) hz
  have xx := (abs_sub _ _).trans (add_le_add (b (XS hx')) (b (XS hx)))
  have yy := (abs_sub _ _).trans (add_le_add (b (YS hy')) (b (YS hy)))
  have prod := mul_le_mul (b (XS hx)) xx (abs_nonneg _) (mul_nonneg A0 (Real.sqrt_nonneg T))
  rw [map_sub, map_sub, map_mul, map_sub]
  apply (abs_sub _ _).trans_lt
  rw [abs_mul]
  have roots : ((h:ℝ)*P*Real.sqrt T)*((h:ℝ)*P*Real.sqrt T+(h:ℝ)*P*Real.sqrt T) = 2*((h:ℝ)*P)^2*T := by
    conv_rhs => rw [← Real.sq_sqrt T0.le]
    ring
  rw [roots] at prod
  nlinarith [show 0 < (h:ℝ)*P*T by positivity]

end Nikodym
