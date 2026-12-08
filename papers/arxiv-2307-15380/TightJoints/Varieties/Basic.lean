import TightJoints.Curves.Basic
import Mathlib.RingTheory.Smooth.Basic

namespace TightJoints.Varieties
open Module MvPolynomial Curves Finset
noncomputable section
variable {K : Type*} [Field K] {d : ℕ}

/-- An irreducible affine variety. Its dimension and degree are determined
by the leading term of the affine Hilbert polynomial. We write this
polynomial in the binomial basis, whose lower terms are indexed by Fin dim. -/
structure Variety (K : Type*) [Field K] (d : ℕ) where
  ideal : Ideal (Ambient d K)
  prime : ideal.IsPrime
  dim : ℕ
  degree : ℕ
  positive : 0<degree
  hilbert : ∃ c : Fin dim → ℚ, ∃ n₀ : ℕ, ∀ n≥n₀,
    (finrank K (filteredRing ideal n):ℚ) = degree*(n.choose dim:ℚ) + ∑ i, c i*(n.choose i.val:ℚ)

namespace Variety
variable (V : Variety K d)
attribute [instance] Variety.prime

abbrev Ring := Ambient d K ⧸ V.ideal
abbrev restrict := Ideal.Quotient.mkₐ K V.ideal
abbrev space (n : ℕ) := filteredRing V.ideal n
abbrev dimension (n : ℕ) := finrank K (V.space n)

def On (p : Point d K) : Prop := ∀ f ∈ V.ideal, eval p f=0

def evalAt (p : Point d K) (onVariety : V.On p) : V.Ring →ₐ[K] K :=
  Ideal.Quotient.liftₐ V.ideal (aeval p) onVariety

@[simp] theorem evalAt_restrict (p : Point d K) (onVariety : V.On p) (f : Ambient d K) :
    V.evalAt p onVariety (V.restrict f) = eval p f := rfl

def pointIdeal (p : Point d K) (onVariety : V.On p) : Ideal V.Ring :=
  RingHom.ker (V.evalAt p onVariety)

instance pointIdeal_maximal (p : Point d K) (hp : V.On p) : (V.pointIdeal p hp).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨V.restrict (MvPolynomial.C a),by simp⟩)

/-- The Jacobian definition of an ambient Zariski tangent vector. -/
def tangent (p : Point d K) : Submodule K (Point d K) where
  carrier := {v | ∀ f ∈ V.ideal, ∑ i, v i * eval p (pderiv i f) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw f hf
    simpa [Pi.add_apply,add_mul,sum_add_distrib] using congrArg₂ (· + ·) (hv f hf) (hw f hf)
  smul_mem' := by
    intro a v hv f hf
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum,hv f hf,mul_zero]

/-- Smoothness at a rational point: one principal affine neighborhood is
smooth over the ground field. -/
def SmoothAt (p : Point d K) (hp : V.On p) : Prop :=
  ∃ h : V.Ring, V.evalAt p hp h≠0 ∧ Algebra.Smooth K (Localization.Away h)

theorem mem_filtered {f : Ambient d K} {n : ℕ} (degree : f.totalDegree ≤ n) :
    V.restrict f ∈ V.space n :=
  Submodule.mem_map.mpr ⟨f,(mem_restrictTotalDegree ..).mpr degree,rfl⟩

theorem filtered_mono {n m : ℕ} (le : n≤m) : V.space n ≤ V.space m := by
  rintro _ ⟨f,hf,rfl⟩
  exact V.mem_filtered (((mem_restrictTotalDegree ..).mp hf).trans le)

theorem filtered_mul {n m : ℕ} {x y : V.Ring} (hx : x ∈ V.space n) (hy : y ∈ V.space m) :
    x*y ∈ V.space (n+m) := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hy
  exact (map_mul V.restrict f g) ▸ V.mem_filtered ((totalDegree_mul ..).trans
    (Nat.add_le_add ((mem_restrictTotalDegree ..).mp hf) ((mem_restrictTotalDegree ..).mp hg)))

theorem restrict_mem_power (p : Point d K) (hp : V.On p) {r : ℕ} {f : Ambient d K}
    (h : Kakeya.Vanishes r p f) : V.restrict f ∈ V.pointIdeal p hp ^ r := by
  let π := V.restrict.toRingHom
  let m := RingHom.ker (eval p : Ambient d K →+* K)
  have le : m.map π ≤ V.pointIdeal p hp := Ideal.map_le_iff_le_comap.mpr (fun _ hx => hx)
  apply (pow_le_pow_left' le r)
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem π ((Kakeya.vanishes_iff_mem r p f).mp h)

end Variety
end
end TightJoints.Varieties
