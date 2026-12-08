import TightJoints.Curves.Basic
import Mathlib.RingTheory.Polynomial.Basic

namespace TightJoints.Curves.Curve

open MvPolynomial Module
noncomputable section
variable {d : ℕ} {K : Type*} [Field K] (C : Curve d K)

/-- Evaluation of regular functions at a rational point of the curve. -/
def evalAt (p : Point d K) (onCurve : C.On p) : C.Ring →ₐ[K] K :=
  Ideal.Quotient.liftₐ C.ideal (aeval p) onCurve

@[simp] theorem evalAt_restrict (p : Point d K) (onCurve : C.On p) (f : Ambient d K) :
    C.evalAt p onCurve (C.restrict f) = eval p f := rfl

def pointIdeal (p : Point d K) (onCurve : C.On p) : Ideal C.Ring :=
  RingHom.ker (C.evalAt p onCurve)

instance pointIdeal_maximal (p : Point d K) (onCurve : C.On p) : (C.pointIdeal p onCurve).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (C.evalAt p onCurve) (fun a =>
    ⟨C.restrict (MvPolynomial.C a), by simp⟩)

theorem pointIdeal_nonzero (p : Point d K) (onCurve : C.On p) : C.pointIdeal p onCurve ≠ ⊥ := by
  intro zero
  have inj := (RingHom.injective_iff_ker_eq_bot (C.evalAt p onCurve).toRingHom).mpr zero
  obtain ⟨b, n₀, hp⟩ := C.hilbert
  let j := (2-b).toNat + 1
  have large : 2-b < (j : ℤ) := by dsimp [j]; omega
  let n := max n₀ j
  let T := (C.evalAt p onCurve).toLinearMap.domRestrict (filteredRing C.ideal n)
  have injT : Function.Injective T := inj.comp Subtype.val_injective
  have dim : finrank K (filteredRing C.ideal n) ≤ 1 := by simpa using T.finrank_le_finrank_of_injective injT
  have h := hp n (le_max_left ..)
  have dpos : (1 : ℤ) ≤ C.degree := by exact_mod_cast C.positive
  have lower : (j : ℤ) ≤ n := by exact_mod_cast (le_max_right n₀ j)
  have castDim : (finrank K (filteredRing C.ideal n) : ℤ) ≤ 1 := by exact_mod_cast dim
  have base : (0 : ℤ) ≤ n := by positivity
  nlinarith only [h, large, lower, castDim, mul_nonneg (sub_nonneg.mpr dpos) base]

theorem pointIdeal_ne {p q : Point d K} (hp : C.On p) (hq : C.On q) (ne : p ≠ q) :
    C.pointIdeal p hp ≠ C.pointIdeal q hq := by
  intro eq
  apply ne
  funext i
  let f : Ambient d K := X i - MvPolynomial.C (p i)
  have mem : C.restrict f ∈ C.pointIdeal p hp := by
    change eval p f = 0
    simp [f]
  rw [eq] at mem
  change eval q f = 0 at mem
  exact (sub_eq_zero.mp (by simpa [f] using mem : q i - p i = 0)).symm

/-- An ambient jet of order r descends to an element of the r-th power
of the point ideal in the coordinate ring. -/
theorem restrict_mem_power (p : Point d K) (onCurve : C.On p) {r : ℕ} {f : Ambient d K}
    (h : Kakeya.Vanishes r p f) : C.restrict f ∈ C.pointIdeal p onCurve ^ r := by
  let π := C.restrict.toRingHom
  let m := RingHom.ker (eval p : Ambient d K →+* K)
  have le : m.map π ≤ C.pointIdeal p onCurve :=
    Ideal.map_le_iff_le_comap.mpr (fun _ hx => hx)
  apply (pow_le_pow_left' le r)
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem π ((Kakeya.vanishes_iff_mem r p f).mp h)

end
end TightJoints.Curves.Curve
