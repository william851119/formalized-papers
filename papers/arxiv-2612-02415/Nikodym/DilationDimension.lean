import Nikodym.DilationIdeal
import Nikodym.SparsePolynomial

/-! The dilation family gains a free scalar parameter without losing any of
the independent functions on the original irreducible set. -/
namespace Nikodym
noncomputable section
open MvPolynomial
variable {E : Type*} [Field E] [Infinite E] {d r : ℕ}

theorem polynomial_zero_off_origin (g : Polynomial E) (h : ∀ t ≠ 0, g.eval t = 0) : g = 0 :=
  Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0:E)).infinite_compl.mono
    (fun t ht => h t ht))

private def familyCoordinates (p : Fin d → E) (j : Fin r → Fin d) :
    Fin (r+1) → Polynomial (GridPolynomial E d) :=
  Fin.cons Polynomial.X (fun i => deformation p (X (j i)))

omit [Infinite E] in
private theorem evaluate_coordinates (p u : Fin d → E) (j : Fin r → Fin d) (t : E)
    (H : GridPolynomial E (r+1)) :
    familyEval t u (aeval (familyCoordinates p j) H) =
      eval (Fin.cons t (linePoint p u t ∘ j)) H := by
  have h : (familyEval t u).comp (aeval (familyCoordinates p j)).toRingHom =
      eval (Fin.cons t (linePoint p u t ∘ j)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [familyEval]
    · intro i
      induction i using Fin.cases with
      | zero => simp [familyCoordinates, familyEval]
      | succ i => simp [familyCoordinates, eval_deformation]
  exact RingHom.congr_fun h H

theorem dilation_trdeg_lower (V : Set (Fin d → E)) (p : Fin d → E)
    [(vanishingIdeal V).IsPrime] (dim : (r : Cardinal) ≤ Algebra.trdeg E (GridPolynomial E d ⧸ vanishingIdeal V)) :
    ((r+1 : ℕ) : Cardinal) ≤ Algebra.trdeg E (Polynomial (GridPolynomial E d) ⧸ dilationIdeal V p) := by
  let I := vanishingIdeal V
  let J := dilationIdeal V p
  obtain ⟨j,ind⟩ := exists_independent_coordinates I r dim
  let ψ := (Ideal.Quotient.mkₐ E J).comp (aeval (familyCoordinates p j))
  have hin : Function.Injective ψ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro H hH
    have mem : aeval (familyCoordinates p j) H ∈ J := (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp hH
    let G := finSuccEquiv E r H
    have kill (y : Fin d → E) (hy : y ∈ V) : G.map (eval (y ∘ j)) = 0 := by
      apply polynomial_zero_off_origin
      intro t ht
      let u := fun i => (y i - p i)/t
      have point : linePoint p u t = y := by
        funext i
        dsimp [linePoint, u]
        field_simp
        ring
      have he := mem_dilationIdeal.mp mem t ht u (point ▸ hy)
      rw [evaluate_coordinates, point, eval_eq_eval_mv_eval'] at he
      exact he
    have hG : G = 0 := by
      apply Polynomial.ext
      intro n
      rw [Polynomial.coeff_zero]
      have hz : rename j (G.coeff n) ∈ I := by
        apply mem_vanishingIdeal.mpr
        intro y hy
        have h := congrArg (fun g : Polynomial E => g.coeff n) (kill y hy)
        simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, eval_rename] using h
      have himg : (Ideal.Quotient.mkₐ E I).comp (rename j) =
          aeval (fun b : Fin r => Ideal.Quotient.mk I (X (j b))) := by ext i; simp
      apply (algebraicIndependent_iff_injective_aeval.mp ind)
      rw [map_zero, ← himg]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
    exact (finSuccEquiv E r).injective (hG.trans (map_zero _).symm)
  have hmap : ψ = aeval (fun i : Fin (r+1) => ψ (X i)) := by ext i; simp
  have ai : AlgebraicIndependent E (fun i : Fin (r+1) => ψ (X i)) :=
    algebraicIndependent_iff_injective_aeval.mpr (hmap ▸ hin)
  simpa using ai.lift_cardinalMk_le_trdeg

theorem dilation_origin (V : Set (Fin d → E)) (p : Fin d → E) (hp : p ∈ V)
    {F : Polynomial (GridPolynomial E d)} (hF : F ∈ dilationIdeal V p) :
    familyEval 0 0 F = 0 := by
  have he : F.map (eval (0 : Fin d → E)) = 0 := by
    apply polynomial_zero_off_origin
    intro t ht
    have point : linePoint p 0 t = p := by funext i; simp [linePoint]
    exact mem_dilationIdeal.mp hF t ht 0 (by rwa [point])
  change (F.map (eval (0 : Fin d → E))).eval 0 = 0
  rw [he, Polynomial.eval_zero]

end
end Nikodym
