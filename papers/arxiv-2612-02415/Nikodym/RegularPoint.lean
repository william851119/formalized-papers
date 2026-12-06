import Nikodym.CotangentPowers
import Nikodym.TangentLower

/-! At a regular affine point the local Hilbert–Samuel lower bound is an equality. -/
namespace Nikodym
noncomputable section
open MvPolynomial
variable {E : Type*} [Field E] {d r : ℕ}

/-- Evaluation at a geometric point of an affine coordinate ring. Its kernel
is the maximal ideal at the point, and its cotangent space is m/m². -/
def coordinateEvaluation (V : Set (Fin d → E)) (p : Fin d → E) (hp : p ∈ V) :
    (GridPolynomial E d ⧸ vanishingIdeal V) →ₐ[E] E :=
  Ideal.Quotient.liftₐ _ (aeval p) (fun _ hf => mem_vanishingIdeal.mp hf p hp)

theorem local_hilbert_upper_of_cotangent_rank (V : Set (Fin d → E)) (p : Fin d → E)
    (hp : p ∈ V) (tangent : Module.rank E (RingHom.ker (coordinateEvaluation V p hp)).Cotangent = r)
    (n : ℕ) (hn : 0 < n) :
    hilbertSamuelNat (vanishingIdeal V) p n ≤ (n+r-1).choose r := by
  let R := GridPolynomial E d
  let I := vanishingIdeal V
  let A := R ⧸ I
  let m₀ := RingHom.ker (eval p)
  let z := coordinateEvaluation V p hp
  let m : Ideal A := RingHom.ker z
  let q := Ideal.Quotient.mk I
  have hm : m₀.map q = m := by
    have h : m.comap q = m₀ := by ext f; rfl
    rw [← h, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  let J := localJetIdeal I p n
  let ψ : A →ₐ[E] (R ⧸ J) := Ideal.Quotient.liftₐ I (Ideal.Quotient.mkₐ E J)
    (fun f hf => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right hf))
  have hkill : m^n ≤ RingHom.ker ψ := by
    intro a ha
    rw [← hm, ← Ideal.map_pow] at ha
    obtain ⟨g,hg,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp ha
    change Ideal.Quotient.mk J g = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hg)
  obtain ⟨y,rep⟩ := polynomial_jet_representatives z tangent
  let γ := (ψ.comp (aeval y)).toLinearMap.comp (restrictTotalDegree (Fin r) E (n-1)).subtype
  have surj : Function.Surjective γ := by
    intro x
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨f,hf,err⟩ := rep (n-1) (q g)
    rw [Nat.sub_one_add_one_eq_of_pos hn] at err
    refine ⟨⟨f,(mem_restrictTotalDegree ..).mpr hf⟩,?_⟩
    have zero := hkill err
    change ψ (q g - (aeval y) f) = 0 at zero
    rw [map_sub, sub_eq_zero] at zero
    exact zero.symm
  have h := γ.finrank_range_le
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, finrank_degree_bound,
    show n-1+r=n+r-1 by omega] at h
  exact h

/-- For a closed point over an algebraically closed field, the equality of
cotangent-space dimension and variety dimension is the regular-point criterion. -/
theorem regular_point_hilbert_samuel [IsAlgClosed E] (V : Set (Fin d → E)) (p : Fin d → E)
    (hp : p ∈ V) [(vanishingIdeal V).IsPrime]
    (dim : Algebra.trdeg E (GridPolynomial E d ⧸ vanishingIdeal V) = r)
    (regular : Module.rank E (RingHom.ker (coordinateEvaluation V p hp)).Cotangent = r)
    (n : ℕ) (hn : 0 < n) : hilbertSamuelNat (vanishingIdeal V) p n = (n+r-1).choose r :=
  (local_hilbert_upper_of_cotangent_rank V p hp regular n hn).antisymm
    (local_hilbert_lower V p hp dim.ge n hn)

end
end Nikodym
