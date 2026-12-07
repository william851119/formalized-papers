import Oddtown.LowerProjectiveBounds
import Oddtown.LowerPrescribed

namespace Oddtown
open Matrix Finset ProjectiveBlock
open scoped Classical
noncomputable section

theorem OddRows.reindex {I J : Type*} [Fintype I] [Fintype J] {ℓ : ℕ}
    {B : Matrix I I (ZMod ℓ)} (odd : OddRows B) (e : J ≃ I) :
    OddRows (B.submatrix e e) := by
  have gram := submatrix_mul_equiv B B.transpose e e e
  refine ⟨fun x y => odd.binary (e x) (e y),?_,?_⟩
  · intro x
    exact (congrFun (congrFun gram x) x).trans_ne (odd.self (e x))
  · intro x y diff
    exact (congrFun (congrFun gram x) y).trans (odd.mixed (e x) (e y) (e.injective.ne diff))

/-- Proposition 2.5. At any sufficiently large real scale and for
each chosen prime divisor, a tensor of projective blocks has comparable
order and the required small inner ranks at every other prime power. -/
theorem proposition2_5 {ℓ : ℕ} (pos : ℓ≠0) (many : 2≤ℓ.primeFactors.card) :
    ∃ c C₁ R₀ : ℝ, 0<c ∧ 0<C₁ ∧ 2≤R₀ ∧ ∀ i : ℓ.primeFactors, ∀ R≥R₀,
      ∃ d : ℕ, c*R≤d ∧ (d:ℝ)≤R ∧ ∃ B : Matrix (Fin d) (Fin d) (ZMod ℓ),
      OddRows B ∧ ∀ t : ℓ.primeFactors, t≠i →
        (innerRank (B.map (component pos t)):ℝ) ≤ C₁ *
          R^(((ℓ.primeFactors.card:ℝ)-2)/((ℓ.primeFactors.card:ℝ)-1)) *
          (log₂ R)^(blockDegree i t) := by
  let P := ℓ.primeFactors
  letI : Nonempty P := by
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0<ℓ.primeFactors.card)
    exact ⟨⟨p,hp⟩⟩
  let c := univ.inf' (univ_nonempty (α:=P)) ratio
  let C₁ : ℝ := 1+∑ i : P, ∑ t : P, rankCoefficient i t
  let R₀ : ℝ := 2+∑ i : P, scaleThreshold i
  have coefNN (i t : P) : 0 ≤ rankCoefficient i t := by unfold rankCoefficient; positivity
  have bound (i t : P) : rankCoefficient i t ≤ C₁ := by
    have e₁ := single_le_sum (s:=univ) (f:=rankCoefficient i) (fun j _ => coefNN _ j) (mem_univ t)
    have e₂ := single_le_sum (s:=univ) (f:=fun j : P => ∑ k : P, rankCoefficient j k)
      (fun j _ => sum_nonneg (fun k _ => coefNN j k)) (mem_univ i)
    dsimp only [C₁]; linarith
  have sPos (i : P) : 0≤scaleThreshold i := zero_le_one.trans (scaleThreshold_ge_one i)
  have r02 : 2≤R₀ := le_add_of_nonneg_right (sum_nonneg (fun j _ => sPos j))
  refine ⟨c,C₁,R₀,(lt_inf'_iff ..).mpr (fun j _ => ratio_pos j),?_,r02,?_⟩
  · dsimp only [C₁]
    linarith [sum_nonneg (s:=univ) (fun (j : P) _ => sum_nonneg (s:=univ) (fun k _ => coefNN j k))]
  · intro i R large
    have rp : 0<R := by linarith
    have minScale : scaleThreshold i≤R := by
      have sum := single_le_sum (s:=univ) (fun j _ => sPos j) (mem_univ i)
      dsimp only [R₀] at large; linarith
    obtain ⟨dims,hd,lo,hi,log⟩ := choose_dimensions many minScale
    let I := (j : Other i)→Space i dims j
    let d := Fintype.card I
    let e := (Fintype.equivFin I).symm
    let A := block i dims (ZMod ℓ)
    have sizes := block_order_bounds many rp dims lo hi
    refine ⟨d,(mul_le_mul_of_nonneg_right (inf'_le ratio (mem_univ i)) rp.le).trans sizes.1,sizes.2,
      A.submatrix e e,(block_odd dims hd).reindex e,?_⟩
    intro t ti
    let j : Other i := ⟨t,ti⟩
    have r := block_rank_bound many rp dims hi log j
    have sm := innerRank_submatrix (A.map (component pos t)) e e
    have small : (innerRank ((A.submatrix e e).map (component pos t)):ℝ) ≤
        innerRank (block i dims (ZMod (primePower t))) := by
      rw [←block_component pos dims t]
      exact_mod_cast sm
    have logPos : 0≤log₂ R := (Nat.cast_nonneg _).trans (log j)
    exact (small.trans r).trans (by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg logPos _)
      apply mul_le_mul_of_nonneg_right (bound i t) (Real.rpow_nonneg rp.le _))

end
end Oddtown
