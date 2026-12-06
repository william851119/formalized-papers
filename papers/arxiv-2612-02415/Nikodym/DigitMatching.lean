import Nikodym.DigitSeparation
import Nikodym.Incidence

/-! The higher-dimensional product point set and its assigned family of geometric lines. -/

namespace Nikodym

variable {R K : Type*} [CommRing R] [Field K] {k h : ℕ}

theorem matching_of_slopes (P : Set (Point K (k+1))) (slope : P → Fin k → K)
    (isolated : ∀ p x : P, (∀ i : Fin k, x.val i.succ - p.val i.succ =
      slope p i * (x.val 0 - p.val 0)) → x = p) : IsInducedMatching P := by
  let dir (p : P) : Point K (k+1) := Fin.cons 1 (slope p)
  have ne (p : P) : dir p ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  let lines (p : P) : Line K (k+1) :=
    ⟨Set.range (fun t : K ↦ p.val + t • dir p), p.val, dir p, ne p, rfl⟩
  have incidence (p x : P) : x.val ∈ (lines p).val ↔ x = p := by
    constructor
    · rintro ⟨t,hit⟩
      apply isolated
      intro i
      have h0 : p.val 0 + t * 1 = x.val 0 := congrFun hit 0
      have hi : p.val i.succ + t * slope p i = x.val i.succ := congrFun hit i.succ
      rw [← h0, ← hi]
      ring
    · rintro rfl
      exact ⟨0, by simp⟩
  refine ⟨lines, ?_, incidence⟩
  intro p x hpx
  apply (incidence x p).mp
  rw [← hpx]
  exact (incidence p p).mpr rfl

/-- Coordinate product of the reduced X fiber and k copies of the reduced Y fiber. -/
def digitProduct (red : R →+* K) (X Y : Set R) (k : ℕ) : Set (Point K (k+1)) :=
  Set.pi Set.univ (Fin.cons (red '' X) (fun _ : Fin k ↦ red '' Y))

/-- The trace-square fiber X and trace fiber Y determine a product induced matching
for every mixed-radix schedule with the indicated bound on wraparound. -/
theorem digit_product_matching (σ : Fin h → R →+* ℝ) (red : R →+* K) (rad : Fin k → ℕ)
    (hh : 0 < h) (hr : ∀ i, 0 < rad i) (mono : Monotone rad) (T Ymax wrap : ℝ)
    (cap : ∀ i, (rad i:ℝ) * (rad i * digitWeight rad i : ℕ) ≤ T)
    (room : 2*Ymax + T/(8*((k:ℝ)+1)*h^2) < wrap)
    (lift : ∀ z : R, red z = 0 → (∀ s, |σ s z| < wrap) → z = 0)
    (square : ∀ z : R, z ≠ 0 → 1 ≤ traceEval σ (z^2))
    (X Y : Set R)
    (digits : ∀ x ∈ X, ∃ w : Fin k → R, digitMap rad w = x ∧
      ∀ s j, |σ s (w j)| ≤ (rad j:ℝ)/(4*((k:ℝ)+1)*h))
    (ybound : ∀ y ∈ Y, ∀ s, |σ s y| ≤ Ymax)
    (sphere : ∀ x ∈ X, ∀ x' ∈ X, traceEval σ (x'^2) = traceEval σ (x^2))
    (level : ∀ y ∈ Y, ∀ y' ∈ Y, traceEval σ y' = traceEval σ y) :
    IsInducedMatching (digitProduct red X Y k) := by
  classical
  let P := digitProduct red X Y k
  have xrep (p : P) : ∃ x ∈ X, red x = p.val 0 := p.property 0 (Set.mem_univ _)
  have yrep (p : P) (i : Fin k) : ∃ y ∈ Y, red y = p.val i.succ := p.property i.succ (Set.mem_univ _)
  choose x hx redx using xrep
  choose y hy redy using yrep
  choose w hw wb using fun p ↦ digits (x p) (hx p)
  apply matching_of_slopes P (fun p i ↦ red (w p i))
  intro p p' hit
  have congruences (i : Fin k) : red (y p' i) - red (y p i) =
      red (w p i) * (red (digitMap rad (w p')) - red (digitMap rad (w p))) := by
    simpa only [redy, hw, redx] using hit i
  have eq := digits_eq_of_incidence σ red rad hh hr mono T Ymax wrap cap room lift square
    (w p) (w p') (y p) (y p') (wb p) (wb p') (fun s i ↦ ybound _ (hy p i) s)
    (fun s i ↦ ybound _ (hy p' i) s) (by simpa only [hw] using sphere _ (hx p) _ (hx p'))
    (fun i ↦ level _ (hy p i) _ (hy p' i)) congruences
  have first : p'.val 0 = p.val 0 := by rw [← redx, ← redx, ← hw, ← hw, eq]
  apply Subtype.ext
  funext j
  refine Fin.cases first (fun i ↦ ?_) j
  exact sub_eq_zero.mp (by simpa only [first, sub_self, mul_zero] using hit i)

end Nikodym
