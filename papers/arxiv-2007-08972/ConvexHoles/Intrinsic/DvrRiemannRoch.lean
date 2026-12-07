import ConvexHoles.Intrinsic.Genus
import ConvexHoles.Intrinsic.Places
import ConvexHoles.DiscreteParent
import ConvexHoles.DivisorReindex
namespace ConvexHoles.Tower
open FunctionField Module IsLocalRing
open scoped WithZero Polynomial RatFunc
noncomputable section

private abbrev Dvr (K : Type*) [Field K] := {R : ValuationSubring K // IsDiscreteValuationRing R}
variable {K : Type*} [Field K] [Algebra BitField K]
private local instance (p : Dvr K) : IsDiscreteValuationRing p.1 := p.2

/-- Every DVR in a binary function field gives an intrinsic place. The
base field is prime, so its constants always belong to the DVR. -/
def dvrPlace (p : Dvr K) : Place BitField K where
  toValuationSubring := p.1
  ne_top := dvr_ne_top _
  triv_on_k c := by
    fin_cases c
    · exact (map_zero (algebraMap BitField K)).symm ▸ p.1.zero_mem
    · exact (map_one (algebraMap BitField K)).symm ▸ p.1.one_mem
  isDiscrete := by
    let t := intrinsicPlace (normalizedValuation p.1) ((IsDiscreteValuationRing.maximalIdeal p.1).valuation_surjective (K:=K))
    have h := t.isDiscrete
    change Nonempty (MonoidWithZeroHom.ValueGroup₀ (.ofClass (normalizedValuation p.1).valuationSubring.valuation) ≃*o ℤᵐ⁰) at h
    rwa [normalizedValuation_ring] at h

theorem dvrPlace_valuation (p : Dvr K) : (dvrPlace p).valuation=normalizedValuation p.1 := by
  let v := normalizedValuation p.1
  let onto := (IsDiscreteValuationRing.maximalIdeal p.1).valuation_surjective (K:=K)
  have eq : dvrPlace p=intrinsicPlace v onto := Place.ext (normalizedValuation_ring p.1).symm
  rw [eq,intrinsicPlace_valuation]

/-- Over F₂ the complete set of intrinsic places coincides with all
discrete valuation subrings, including every finite place. -/
def dvrPlaceEquiv : Dvr K ≃ Place BitField K where
  toFun := dvrPlace
  invFun q := ⟨q.toValuationSubring,by
    rw [←q.valuationSubring_valuation]
    infer_instance⟩
  left_inv _ := rfl
  right_inv _ := Place.ext rfl

private abbrev dvrDegree (p : Dvr K) := Nat.log 2 (Nat.card (ResidueField p.1))

variable [Algebra BitField[X] K] [Algebra BitField⟮X⟯ K]
  [IsScalarTower BitField BitField[X] K] [IsScalarTower BitField[X] BitField⟮X⟯ K]
  [FunctionField BitField K] [Algebra.IsSeparable BitField⟮X⟯ K]

theorem dvrPlace_degree (p : Dvr K) : (dvrPlace p).degree=dvrDegree p := by
  let q := dvrPlace p
  have positive (a : Place BitField K) : 0<a.degree := by
    obtain ⟨w,rfl⟩ := (chartToPlace BitField K).surjective a
    rw [←placeDegree_eq]
    exact Chart.placeDegree_pos BitField K w
  letI := Module.finite_of_finrank_pos (positive q)
  have card := Module.natCard_eq_pow_finrank (K:=BitField) (V:=q.residueField)
  rw [Nat.card_zmod] at card
  change q.degree=Nat.log 2 (Nat.card q.residueField)
  rw [card,Nat.log_pow (by decide)]
  rfl

private abbrev dvrVal (p : Dvr K) := normalizedValuation p.1

instance dvr_space_dimension (D : Dvr K →₀ ℤ) : FiniteDimensional BitField (divisorSpace dvrVal D) := by
  rw [←space_reindex dvrPlaceEquiv dvrVal (fun p : Place BitField K => p.valuation) dvrPlace_valuation D]
  infer_instance

theorem dvr_poles_finite (x : K) : ∃ D : Dvr K →₀ ℤ,0≤D ∧ x∈divisorSpace dvrVal D :=
  effective_poles_reindex dvrPlaceEquiv dvrVal (fun p : Place BitField K => p.valuation) dvrPlace_valuation
    (intrinsic_finite_poles x)

theorem dvr_large_divisor [FunctionField.IsFullConstantField BitField K] (D : Dvr K →₀ ℤ)
    (large : 2*(genus BitField K:ℤ)-1≤divisorDegree dvrDegree D) :
    (finrank BitField (divisorSpace dvrVal D):ℤ)=divisorDegree dvrDegree D+1-genus BitField K := by
  let w := fun p : Place BitField K => p.valuation
  let e : Dvr K ≃ Place BitField K := dvrPlaceEquiv
  have deg := degree_reindex e dvrDegree (fun p => p.degree) dvrPlace_degree D
  have real := intrinsic_large_divisor ((Finsupp.domCongr e) D) (by rwa [deg])
  rw [deg,space_reindex e dvrVal w dvrPlace_valuation D] at real
  exact real

end
end ConvexHoles.Tower
