import TightJoints.Varieties.Lifting

namespace TightJoints.Varieties
open Curves Module MvPolynomial Finset
noncomputable section
variable {K : Type*} [Field K] {d k : ℕ}

namespace Variety
variable (V : Variety K d) (p : Point d K)

/-- Representatives of a finite Taylor parametrization at a smooth
point. Each displacement has the prescribed linear part; every defining
equation vanishes through the chosen order. -/
theorem parameters (hp : V.On p) (sm : V.SmoothAt p hp) (v : Fin k→Point d K)
    (tv : ∀i,v i∈V.tangent p) {r : ℕ} (hr : 2≤r) :
    ∃ D : Fin d→Ambient k K,
      (∀j,D j - linearPart (fun i => v i j)∈(originIdeal k K)^2) ∧
      (∀g∈V.ideal,aeval (fun j => MvPolynomial.C (p j)+D j) g ∈ (originIdeal k K)^r) := by
  classical
  obtain ⟨Φ,hΦ⟩ := V.lift_tangent p hp sm v tv hr
  let π := jetQuot k K r
  choose F hF using fun j : Fin d => Ideal.Quotient.mk_surjective (Φ (V.restrict (X j)))
  let D (j : Fin d) := F j-MvPolynomial.C (p j)
  have evalς : (jetQuot k K r).comp (aeval F) = Φ.comp V.restrict := by
    ext j; simpa using hF j
  refine ⟨D,?_,?_⟩
  · intro j
    have eq := AlgHom.congr_fun hΦ (V.restrict (X j))
    rw [AlgHom.comp_apply,←hF j,V.firstAt_X] at eq
    have mem : F j-(MvPolynomial.C (p j)+linearPart (fun i => v i j)) ∈ (originIdeal k K)^2 :=
      Ideal.Quotient.eq.mp eq
    simpa [D,sub_add_eq_sub_sub] using mem
  · intro g hg
    have e (j) : MvPolynomial.C (p j)+D j=F j := by simp [D]
    simp only [e]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (AlgHom.congr_fun evalς g).trans (by
      change Φ (V.restrict g)=0
      rw [show V.restrict g=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hg,map_zero])

theorem parameter_displacement {v : Fin k→Point d K} {D : Fin d→Ambient k K}
    (linear : ∀j,D j-linearPart (fun i => v i j)∈(originIdeal k K)^2) (j : Fin d) :
    D j ∈ originIdeal k K := by
  have diff := (Ideal.pow_le_self (by decide : 2≠0)) (linear j)
  simpa using (originIdeal k K).add_mem diff (linearPart_mem (fun i => v i j))

/-- Any local function vanishing to order q has no terms below q in a
parametrization respecting the defining equations through order r≥q. -/
theorem parameters_respect (hp : V.On p) (D : Fin d→Ambient k K) {r q : ℕ}
    (hq : q≤r) (center : ∀j,D j∈originIdeal k K)
    (equations : ∀g∈V.ideal,aeval (fun j => MvPolynomial.C (p j)+D j) g ∈ (originIdeal k K)^r)
    {f : Ambient d K} (h : V.restrict f∈(V.pointIdeal p hp)^q) :
    aeval (fun j => MvPolynomial.C (p j)+D j) f ∈ (originIdeal k K)^q := by
  let m := originIdeal k K
  let E : Ambient d K →ₐ[K] Ambient k K := aeval (fun j => MvPolynomial.C (p j)+D j)
  let π := jetQuot k K q
  let φ := Ideal.Quotient.liftₐ V.ideal (π.comp E) (fun g hg =>
    Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.pow_le_pow_right hq) (equations g hg)))
  have eq : (aeval (0 : Point k K)).comp E=aeval p := by
    ext j
    change eval (0 : Point k K) (E (X j))=_
    simp only [E,aeval_X,map_add,eval_C,show eval (0 : Point k K) (D j)=0 from center j,add_zero]
  have le : (V.pointIdeal p hp).map φ.toRingHom ≤ m.map π.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective x
    change π (E g) ∈ m.map π.toRingHom
    apply Ideal.mem_map_of_mem
    change eval (0 : Point k K) (E g)=0
    exact (AlgHom.congr_fun eq g).trans hx
  have van := (pow_le_pow_left' le q)
  rw [←Ideal.map_pow,←Ideal.map_pow] at van
  have zero : φ (V.restrict f)=0 := by
    have zz := van (Ideal.mem_map_of_mem φ.toRingHom h)
    change _∈(m^q).map (Ideal.Quotient.mk (m^q)) at zz
    rwa [Ideal.map_quotient_self,Ideal.mem_bot] at zz
  exact Ideal.Quotient.eq_zero_iff_mem.mp zero

end Variety
end
end TightJoints.Varieties
