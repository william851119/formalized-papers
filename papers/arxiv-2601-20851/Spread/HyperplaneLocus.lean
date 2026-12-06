import Spread.PointLocus
import Spread.SectionPolynomials

namespace Spread
open MvPolynomial
open scoped Classical
noncomputable section
variable {F E : Type*} [Field F] [Field E] {ι : Type*} [Fintype ι] {r : ℕ}

omit [Field F] [Fintype ι] in
private theorem separates (p : ι → Fin r → F) (hp : Function.Injective p) {i j : ι} (h : i≠j) :
    ∃ k,p i k ≠ p j k := by
  by_contra! eq
  exact h (hp (funext eq))

def distinctGuard (p : ι → Fin r → F) (hp : Function.Injective p) : MvPolynomial (ι × Fin r) F :=
  ∏ i, ∏ j, if e : i=j then 1 else
    let k:=(separates p hp e).choose
    X (i,k)-X (j,k)

theorem distinctGuard_at_witness (p : ι → Fin r → F) (hp : Function.Injective p) :
    eval (Function.uncurry p) (distinctGuard p hp)≠0 := by
  rw [distinctGuard,map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  split_ifs with e
  · simp
  · simpa [Function.uncurry] using sub_ne_zero.mpr (separates p hp e).choose_spec

theorem distinctGuard_sufficient (φ : F →+* E) (p : ι → Fin r → F) (hp : Function.Injective p)
    (x : ι → Fin r → E) (good : eval₂Hom φ (Function.uncurry x) (distinctGuard p hp)≠0) :
    Function.Injective x := by
  intro i j eq
  by_contra ne
  rw [distinctGuard,map_prod] at good
  have g:=Finset.prod_ne_zero_iff.mp good i (Finset.mem_univ _)
  rw [map_prod] at g
  have v:=Finset.prod_ne_zero_iff.mp g j (Finset.mem_univ _)
  rw [dif_neg ne,map_sub,eval₂Hom_X',eval₂Hom_X'] at v
  exact v (sub_eq_zero.mpr (congrFun eq _))

private theorem extend_id (l : Line F (r+1)) : l.extend (RingHom.id F)=l := by cases l; rfl

/-- The tuple is also injective on this generic locus, so it represents a set
of exactly the original number of points. -/
theorem very_generic_distinct_points (φ : F →+* E) (p : ι → Fin r → F) (hi : Function.Injective p)
    (hs : PointsSpread p) (x : ι → Fin r → E)
    (good : ∀ n D, eval₂Hom φ (Function.uncurry x) (distinctGuard p hi * pointGuard p n D)≠0) :
    Function.Injective x ∧ PointsSpread x := by
  simp only [map_mul,ne_eq,mul_eq_zero,not_or] at good
  exact ⟨distinctGuard_sufficient φ p hi x (good 0 0).1,
    very_generic_points φ p hs x (fun n D ↦ (good n D).2)⟩

/-- Polynomial inequalities certifying a transverse, distinct and spread section
in the chart of the witness hyperplane. The excluded hypersurfaces are indexed
by the two nonnegative integers (jet order, degree). -/
def sectionGuard (L : ι → Line F (r+1)) (H : Plane F r) (ok : SpreadSection L H) (n D : ℕ) :
    MvPolynomial (Coefficients r) F :=
  let p := fun i ↦ H.sectionPoint (L i)
  X (some H.axis) * denom L * cleared (distinctGuard p ok.2.1) (numer L H.axis) (denom L) *
    cleared (pointGuard p n D) (numer L H.axis) (denom L)

theorem sectionGuard_at_witness (L : ι → Line F (r+1)) (H : Plane F r) (ok : SpreadSection L H)
    (n D : ℕ) : eval H.coefficients (sectionGuard L H ok n D)≠0 := by
  let φ:=RingHom.id F
  have tr : ∀ i,H.transverse ((L i).extend φ) := by simpa [φ,extend_id] using ok.1
  have den : eval₂Hom φ H.coefficients (denom L)≠0 := by
    rw [eval_denom]; exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ tr i)
  change eval₂Hom φ H.coefficients _ ≠0
  simp only [sectionGuard,map_mul,eval₂Hom_X',eval_cleared_section φ H L tr]
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero H.pivot den) (mul_ne_zero ?_ (pow_ne_zero _ den)))
    (mul_ne_zero ?_ (pow_ne_zero _ den))
  · simpa only [φ,extend_id] using distinctGuard_at_witness (fun i ↦ H.sectionPoint (L i)) ok.2.1
  · simpa only [φ,extend_id] using (show eval (Function.uncurry (fun i ↦ H.sectionPoint (L i))) _≠0 by
      rw [pointGuard_at_witness]; exact one_ne_zero)

/-- Corollary 3.5, for all ambient hyperplane coefficients outside the
displayed countable union of proper closed subsets. -/
theorem very_generic_hyperplane (φ : F →+* E) (L : ι → Line F (r+1))
    (H : Plane F r) (ok : SpreadSection L H) (x : Coefficients r → E)
    (good : ∀ n D,eval₂Hom φ x (sectionGuard L H ok n D)≠0) :
    ∃ Q : Plane E r, Q.coefficients=x ∧ SpreadSection (fun i ↦ (L i).extend φ) Q := by
  let ψ:=eval₂Hom φ x
  have split (n D) := good n D
  simp only [sectionGuard,map_mul,eval₂Hom_X',ne_eq,mul_eq_zero,not_or] at split
  let Q : Plane E r := ⟨fun j ↦ x (some j), x none, H.axis,(split 0 0).1.1.1⟩
  have qx : Q.coefficients=x := by funext j; cases j <;> rfl
  have den : eval₂Hom φ Q.coefficients (denom L)≠0 := by rw [qx]; exact (split 0 0).1.1.2
  have tr : ∀ i,Q.transverse ((L i).extend φ) := by
    rw [eval_denom] at den
    exact fun i ↦ Finset.prod_ne_zero_iff.mp den i (Finset.mem_univ _)
  have nc (g : MvPolynomial (ι × Fin r) F) (gc : ψ (cleared g (numer L H.axis) (denom L)) ≠0) :
      eval₂Hom φ (fun z ↦ Q.sectionPoint ((L z.1).extend φ) z.2) g≠0 := by
    change eval₂Hom φ x (cleared g (numer L Q.axis) (denom L))≠0 at gc
    rw [← qx,eval_cleared_section φ Q L tr] at gc
    exact left_ne_zero_of_mul gc
  exact ⟨Q,qx,tr,distinctGuard_sufficient φ _ ok.2.1 _ (nc _ (split 0 0).1.2),
    very_generic_points φ _ ok.2.2 _ (fun n D ↦ nc _ (split n D).2)⟩

end
end Spread
