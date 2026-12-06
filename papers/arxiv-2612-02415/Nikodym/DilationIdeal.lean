import Nikodym.TangentFamily
import Mathlib.Order.Filter.Cofinite

/-! The punctured dilation family of an irreducible affine set has prime vanishing ideal. -/
namespace Nikodym
open MvPolynomial
noncomputable section
variable {E : Type*} [Field E] {d : ℕ}

def dilationIdeal (V : Set (Fin d → E)) (p : Fin d → E) : Ideal (Polynomial (GridPolynomial E d)) :=
  ⨅ t : {t : E // t ≠ 0}, ⨅ u : {u : Fin d → E // linePoint p u t.val ∈ V},
    RingHom.ker (familyEval t.val u.val)

theorem mem_dilationIdeal {V : Set (Fin d → E)} {p : Fin d → E}
    {F : Polynomial (GridPolynomial E d)} :
    F ∈ dilationIdeal V p ↔ ∀ t : E, t ≠ 0 → ∀ u, linePoint p u t ∈ V → familyEval t u F = 0 := by
  simp [dilationIdeal, RingHom.mem_ker]

private def unscale (p y : Fin d → E) (t : E) := fun i => (y i - p i) / t

private theorem reexpand (p y : Fin d → E) {t : E} (ht : t ≠ 0) :
    linePoint p (unscale p y t) t = y := by
  funext i
  dsimp [linePoint, unscale]
  field_simp
  ring

private theorem rescale (p u : Fin d → E) {t : E} (ht : t ≠ 0) :
    unscale p (linePoint p u t) t = u := by
  funext i
  simp [linePoint, unscale, ht]

private def hasProfile (f : E → E) : Prop :=
  ∃ n : ℕ, ∃ g : Polynomial E, ∀ t ≠ 0, g.eval t = t^n*f t

private theorem profile_add {f g : E → E} (hf : hasProfile f) (hg : hasProfile g) :
    hasProfile (fun t => f t+g t) := by
  obtain ⟨a,A,hA⟩ := hf
  obtain ⟨b,B,hB⟩ := hg
  refine ⟨a+b,Polynomial.X^b*A+Polynomial.X^a*B,fun t ht => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    hA t ht, hB t ht, pow_add]
  ring

private theorem profile_mul {f g : E → E} (hf : hasProfile f) (hg : hasProfile g) :
    hasProfile (fun t => f t*g t) := by
  obtain ⟨a,A,hA⟩ := hf
  obtain ⟨b,B,hB⟩ := hg
  refine ⟨a+b,A*B,fun t ht => ?_⟩
  simp only [Polynomial.eval_mul, hA t ht, hB t ht, pow_add]
  ring

private theorem underlying_profile (p y : Fin d → E) (f : GridPolynomial E d) :
    hasProfile (fun t => eval (unscale p y t) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0,Polynomial.C a,by simp⟩
  | add f g hf hg => simpa only [map_add] using profile_add hf hg
  | mul_X f i hf =>
    have hx : hasProfile (fun t => eval (unscale p y t) (X i)) := by
      refine ⟨1,Polynomial.C (y i-p i),?_⟩
      intro t ht
      simp [unscale]
      field_simp
    simpa only [map_mul] using profile_mul hf hx

private theorem family_profile (p y : Fin d → E) (F : Polynomial (GridPolynomial E d)) :
    hasProfile (fun t => familyEval t (unscale p y t) F) := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg => simpa only [map_add] using profile_add hf hg
  | monomial n f =>
    have tpow : hasProfile (fun t : E => t^n) := ⟨0,Polynomial.X^n,by simp⟩
    simpa only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, familyEval,
      RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, Polynomial.map_C,
      Polynomial.eval_C, Polynomial.map_X, Polynomial.eval_X] using profile_mul (underlying_profile p y f) tpow

private theorem nonzero_locus [Infinite E] (V : Set (Fin d → E)) (p : Fin d → E)
    {F : Polynomial (GridPolynomial E d)} (h : F ∉ dilationIdeal V p) :
    ∃ y ∈ V, ∀ᶠ t in Filter.cofinite, familyEval t (unscale p y t) F ≠ 0 := by
  rw [mem_dilationIdeal] at h
  push_neg at h
  obtain ⟨a,ha,u,hu,hne⟩ := h
  let y := linePoint p u a
  obtain ⟨n,g,hg⟩ := family_profile p y F
  have gne : g ≠ 0 := by
    intro E0
    have he := hg a ha
    dsimp only at he
    rw [E0, Polynomial.eval_zero, show unscale p y a = u from rescale p u ha] at he
    exact (mul_ne_zero (pow_ne_zero _ ha) hne) he.symm
  have ev : ∀ᶠ t in Filter.cofinite, familyEval t (unscale p y t) F ≠ 0 := by
    filter_upwards [((Polynomial.finite_setOf_isRoot gne).compl_mem_cofinite),
      ((Set.finite_singleton (0:E)).compl_mem_cofinite)] with t ht ht0
    intro h0
    apply ht
    change g.eval t = 0
    simpa only [h0, mul_zero] using hg t (show t ≠ 0 from ht0)
  exact ⟨y,hu,ev⟩

theorem dilationIdeal_isPrime [Infinite E] (V : Set (Fin d → E)) (p : Fin d → E)
    (hp : p ∈ V) [(vanishingIdeal V).IsPrime] : (dilationIdeal V p).IsPrime := by
  classical
  have hx : linePoint p 0 1 ∈ V := by
    rwa [show linePoint p 0 1 = p by funext i; simp [linePoint]]
  constructor
  · intro top
    have h1 := (mem_dilationIdeal.mp (top ▸ (show (1 : Polynomial (GridPolynomial E d)) ∈
      (⊤ : Ideal _) from trivial))) 1 one_ne_zero 0 hx
    simp at h1
  · intro F G hprod
    by_contra! neg
    obtain ⟨y,hy,hF⟩ := nonzero_locus V p neg.1
    obtain ⟨z,hz,hG⟩ := nonzero_locus V p neg.2
    have ev0 : ∀ᶠ t : E in Filter.cofinite, t ≠ 0 := (Set.finite_singleton (0:E)).compl_mem_cofinite
    obtain ⟨t,ht0,htF,htG⟩ := (ev0.and (hF.and hG)).exists
    have t0 : t ≠ 0 := ht0
    let pull := Polynomial.eval₂RingHom
      (MvPolynomial.eval₂Hom C (fun i => (X i - C (p i)) * C t⁻¹)) (C t)
    have val (H : Polynomial (GridPolynomial E d)) (v : Fin d → E) :
        eval v (pull H) = familyEval t (unscale p v t) H := by
      have identity : (eval v).comp pull = familyEval t (unscale p v t) := by
        apply Polynomial.ringHom_ext
        · intro a
          have coeff : (eval v).comp (MvPolynomial.eval₂Hom C (fun i => (X i - C (p i)) * C t⁻¹))
              = eval (unscale p v t) := by
            apply MvPolynomial.ringHom_ext <;> intro i <;> simp [unscale, div_eq_mul_inv]
          change eval v (pull (Polynomial.C a)) = familyEval t (unscale p v t) (Polynomial.C a)
          simp only [pull, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, familyEval, RingHom.comp_apply,
            Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.eval_C]
          exact RingHom.congr_fun coeff a
        · simp [pull, familyEval]
      exact RingHom.congr_fun identity H
    have prodmem : pull F * pull G ∈ vanishingIdeal V := by
      apply mem_vanishingIdeal.mpr
      intro v hv
      rw [← map_mul, val]
      exact (mem_dilationIdeal.mp hprod) t t0 _ (by rwa [reexpand _ _ t0])
    rcases (show (vanishingIdeal V).IsPrime from inferInstance).mem_or_mem prodmem with left | right
    · exact htF ((val F y).symm.trans (mem_vanishingIdeal.mp left y hy))
    · exact htG ((val G z).symm.trans (mem_vanishingIdeal.mp right z hz))

end
end Nikodym
