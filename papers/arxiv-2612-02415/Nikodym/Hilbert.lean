import Nikodym.GridReduction
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Affine Hilbert functions, local Hilbert–Samuel functions, and their grid sum. -/

namespace Nikodym
open MvPolynomial
open scoped Classical
noncomputable section

variable {E : Type*} [Field E] {d : ℕ}

/-- The image of bounded-degree polynomials in the coordinate ring. -/
def boundedClasses (I : Ideal (GridPolynomial E d)) (D : ℕ) :
    Submodule E (GridPolynomial E d ⧸ I) :=
  (restrictTotalDegree (Fin d) E D).map (Ideal.Quotient.mkₐ E I).toLinearMap

def hilbertFunctionNat (I : Ideal (GridPolynomial E d)) (D : ℕ) : ℕ :=
  Module.finrank E (boundedClasses I D)

/-- The affine Hilbert function, including its value at negative degrees. -/
def hilbertFunction (I : Ideal (GridPolynomial E d)) (D : ℤ) : ℤ :=
  if 0 ≤ D then (hilbertFunctionNat I D.toNat : ℤ) else 0

def localJetIdeal (I : Ideal (GridPolynomial E d)) (p : Fin d → E) (n : ℕ) :
    Ideal (GridPolynomial E d) := RingHom.ker (eval p) ^ n ⊔ I

def hilbertSamuelNat (I : Ideal (GridPolynomial E d)) (p : Fin d → E) (n : ℕ) : ℕ :=
  Module.finrank E (GridPolynomial E d ⧸ localJetIdeal I p n)

/-- The affine Hilbert–Samuel function, including its value at nonpositive orders. -/
def hilbertSamuel (I : Ideal (GridPolynomial E d)) (p : Fin d → E) (n : ℤ) : ℤ :=
  if 0 < n then (hilbertSamuelNat I p n.toNat : ℤ) else 0

def affineZeroLocus (I : Ideal (GridPolynomial E d)) : Set (Fin d → E) :=
  {p | ∀ f ∈ I, eval p f = 0}

theorem localJetIdeal_eq_top_of_outside (I : Ideal (GridPolynomial E d))
    {p : Fin d → E} (hp : p ∉ affineZeroLocus I) (n : ℕ) : localJetIdeal I p n = ⊤ := by
  change ¬ ∀ f ∈ I, eval p f = 0 at hp
  push_neg at hp
  obtain ⟨f, hf, he⟩ := hp
  let g := C (eval p f)⁻¹ * f
  have hg : g ∈ I := I.mul_mem_left _ hf
  have hgp : 1 - g ∈ RingHom.ker (eval p) := by
    change eval p (1 - g) = 0
    simp [g, he]
  have hI : 1 - (1 - g)^n ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr hg]
  apply (Ideal.eq_top_iff_one _).mpr
  have ha : (1 - g)^n ∈ localJetIdeal I p n := Ideal.mem_sup_left (Ideal.pow_mem_pow hgp n)
  have hb : 1 - (1 - g)^n ∈ localJetIdeal I p n := Ideal.mem_sup_right hI
  simpa using (localJetIdeal I p n).add_mem hb ha

theorem hilbertSamuel_eq_zero_of_outside (I : Ideal (GridPolynomial E d))
    {p : Fin d → E} (hp : p ∉ affineZeroLocus I) (n : ℤ) : hilbertSamuel I p n = 0 := by
  haveI : Subsingleton (GridPolynomial E d ⧸ localJetIdeal I p n.toNat) :=
    Ideal.Quotient.subsingleton_iff.mpr (localJetIdeal_eq_top_of_outside I hp _)
  simp [hilbertSamuel, hilbertSamuelNat, Module.finrank_zero_of_subsingleton]

variable {K : Type*} [Field K] [Fintype K] [Algebra K E]

/-- The degree-bounded coordinate classes surject onto the jets at any chosen grid points. -/
theorem bounded_classes_jet_surjective (I : Ideal (GridPolynomial E d))
    (S : Finset (Fin d → K)) (n : ℕ) :
    Function.Surjective (fun f : boundedClasses I (Fintype.card K * (n - 1) +
        (Fintype.card K - 1) * d) => fun p : S =>
      Ideal.Quotient.factorₐ E (show I ≤ localJetIdeal I (fun i => algebraMap K E (p.val i)) n
        from le_sup_right) f.val) := by
  intro a
  choose f hf using fun p : S => Ideal.Quotient.mk_surjective (a p)
  let jets (p : Fin d → K) : GridPolynomial E d ⧸ pointIdeal E p ^ n :=
    if hp : p ∈ S then Ideal.Quotient.mk _ (f ⟨p, hp⟩) else 0
  obtain ⟨g, dg, eg⟩ := bounded_jet_interpolation n jets
  refine ⟨⟨Ideal.Quotient.mk I g, g, (mem_restrictTotalDegree _ _ _).mpr dg, rfl⟩, ?_⟩
  funext p
  let π := Ideal.Quotient.factorₐ E (show pointIdeal E p.val ^ n ≤
    localJetIdeal I (fun i => algebraMap K E (p.val i)) n from le_sup_left)
  have h := congrArg π (eg p.val)
  simpa [π, jets, p.property, hf] using h

/-- Lemma 2.6's sum bound, valid even for a nonradical defining ideal and any grid subset. -/
theorem sum_hilbert_samuel_le (I : Ideal (GridPolynomial E d))
    (S : Finset (Fin d → K)) (n : ℕ) :
    (∑ p ∈ S, hilbertSamuelNat I (fun i => algebraMap K E (p i)) n) ≤
      hilbertFunctionNat I (Fintype.card K * (n - 1) + (Fintype.card K - 1) * d) := by
  let D := Fintype.card K * (n - 1) + (Fintype.card K - 1) * d
  let Q (p : S) := GridPolynomial E d ⧸ localJetIdeal I (fun i => algebraMap K E (p.val i)) n
  let L : boundedClasses I D →ₗ[E] (∀ p : S, Q p) := LinearMap.pi fun p =>
    (Ideal.Quotient.factorₐ E (show I ≤ localJetIdeal I (fun i => algebraMap K E (p.val i)) n
      from le_sup_right)).toLinearMap.comp (boundedClasses I D).subtype
  have hs : Function.Surjective L := bounded_classes_jet_surjective I S n
  haveI : Module.Finite E (boundedClasses I D) := by unfold boundedClasses; infer_instance
  haveI : Module.Finite E (∀ p : S, Q p) := Module.Finite.of_surjective L hs
  haveI (p : S) : Module.Finite E (Q p) :=
    Module.Finite.of_surjective (LinearMap.proj p : (∀ p : S, Q p) →ₗ[E] Q p) (LinearMap.proj_surjective p)
  have h := L.finrank_range_le
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_pi_fintype] at h
  rw [← Finset.sum_coe_sort S]
  exact h

/-- The integer-valued statement at all rational points of the affine variety. -/
theorem sum_hilbert_samuel_grid (I : Ideal (GridPolynomial E d)) (n : ℕ) (hn : 0 < n) :
    (∑ p : Fin d → K with (fun i => algebraMap K E (p i)) ∈ affineZeroLocus I,
      hilbertSamuel I (fun i => algebraMap K E (p i)) n) ≤
      hilbertFunction I ((Fintype.card K * (n - 1) + (Fintype.card K - 1) * d : ℕ) : ℤ) := by
  let S := Finset.univ.filter fun p : Fin d → K => (fun i => algebraMap K E (p i)) ∈ affineZeroLocus I
  have h := sum_hilbert_samuel_le I S n
  simp only [hilbertSamuel, Int.natCast_pos.mpr hn, if_pos, Int.toNat_natCast,
    hilbertFunction, Int.natCast_nonneg]
  exact_mod_cast h

end
end Nikodym
