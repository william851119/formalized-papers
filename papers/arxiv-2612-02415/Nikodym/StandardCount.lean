import Nikodym.StandardCoordinates
import Nikodym.AffineHilbertPolynomial
import Nikodym.MonomialDimension

/-! Polynomial growth of the Hilbert function in the transcendence degree. -/

namespace Nikodym
open MvPolynomial
open scoped Classical
variable {E : Type*} [Field E] {d : ℕ}

private theorem bounded_coordinate_count (I : Ideal (GridPolynomial E d)) (r B D : ℕ)
    (hr : ∀ a, IsStandard I a → (Finset.univ.filter (fun i ↦ B ≤ a i)).card ≤ r) :
    (standardThrough I D).ncard ≤ 2^d*(B+1)^d*(D+1)^r := by
  classical
  let F := {s : Finset (Fin d) // s.card ≤ r}
  let Enc := Σ s : F, ((i : ↥s.val) → Fin (D+1)) × (Fin d → Fin (B+1))
  let pack (a : standardThrough I D) : Enc := by
    let s := Finset.univ.filter (fun i ↦ B ≤ a.val i)
    refine ⟨⟨s,hr _ a.2.1⟩,(fun i ↦ ⟨a.val i.val, Nat.lt_succ_of_le
      ((Finsupp.le_degree _ _).trans a.2.2)⟩), fun i ↦ ⟨min B (a.val i), Nat.lt_succ_of_le (min_le_left ..)⟩⟩
  let unpack (v : Enc) (i : Fin d) : ℕ :=
    if hi : i ∈ v.1.val then v.2.1 ⟨i,hi⟩ else v.2.2 i
  have recover (a : standardThrough I D) (i : Fin d) : unpack (pack a) i = a.val i := by
    by_cases h : B ≤ a.val i
    · simp [pack,unpack,h]
    · simp [pack,unpack,h,min_eq_right (Nat.le_of_not_ge h)]
  have injective : Function.Injective pack := by
    intro a b eq
    apply Subtype.ext
    ext i
    rw [← recover a i,eq,recover]
  letI := (standardThrough_finite I D).fintype
  have sizeF : Fintype.card F ≤ 2^d := by
    simpa [F] using Fintype.card_le_of_injective (Subtype.val : F → Finset (Fin d)) Subtype.val_injective
  calc
    _ = Fintype.card (standardThrough I D) := Nat.card_eq_fintype_card
    _ ≤ Fintype.card Enc := Fintype.card_le_of_injective pack injective
    _ = ∑ s : F, (D+1)^s.val.card*(B+1)^d := by
      simp [Enc,Fintype.card_sigma,Fintype.card_prod]
    _ ≤ ∑ _s : F, (D+1)^r*(B+1)^d := by
      apply Finset.sum_le_sum
      intro s _
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) s.property)
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      calc
        _ ≤ 2^d*((D+1)^r*(B+1)^d) := Nat.mul_le_mul_right _ sizeF
        _ = _ := by ring

theorem hilbert_growth_upper (I : Ideal (GridPolynomial E d)) (r : ℕ)
    (dim : Algebra.trdeg E (GridPolynomial E d ⧸ I) = r) :
    ∃ C : ℕ, ∀ D, hilbertFunctionNat I D ≤ C*(D+1)^r := by
  classical
  obtain ⟨G,obs⟩ := standard_obstructions I
  let B := G.sup (fun b ↦ b.degree)
  have bound (b : Fin d →₀ ℕ) (hb : b ∈ G) (i : Fin d) : b i ≤ B :=
    (Finsupp.le_degree _ _).trans (Finset.le_sup (f := fun b ↦ b.degree) hb)
  refine ⟨2^d*(B+1)^d, fun D ↦ ?_⟩
  rw [hilbertFunctionNat_eq_standard]
  exact bounded_coordinate_count I r B D (count_large_coordinates I r B dim G obs bound)

theorem hilbert_growth_lower (I : Ideal (GridPolynomial E d)) [I.IsPrime] (r : ℕ)
    (dim : ↑r ≤ Algebra.trdeg E (GridPolynomial E d ⧸ I)) (D : ℕ) :
    (D+r).choose r ≤ hilbertFunctionNat I D := by
  classical
  obtain ⟨j,hj⟩ := exists_independent_coordinates I r dim
  let x (b : Fin r) := Ideal.Quotient.mk I (X (j b))
  let φ := (Ideal.Quotient.mkₐ E I).comp (rename j)
  have eq : aeval (R := E) x = φ := by ext; simp [x,φ]
  have inj : Function.Injective φ := eq ▸ algebraicIndependent_iff_injective_aeval.mp hj
  let f := φ.toLinearMap.comp (restrictTotalDegree (Fin r) E D).subtype
  have bound (a : restrictTotalDegree (Fin r) E D) : f a ∈ boundedClasses I D := by
    refine ⟨rename j a.val,?_,rfl⟩
    apply (mem_restrictTotalDegree _ _ _).mpr
    exact (totalDegree_rename_le _ _).trans ((mem_restrictTotalDegree _ _ _).mp a.2)
  let L := f.codRestrict (boundedClasses I D) bound
  have hl : Function.Injective L := by
    intro a b hab
    exact Subtype.ext (inj (congrArg Subtype.val hab))
  haveI : Module.Finite E (boundedClasses I D) := by unfold boundedClasses; infer_instance
  have dimL := LinearMap.finrank_le_finrank_of_injective hl
  rw [finrank_degree_bound] at dimL
  exact dimL

end Nikodym
