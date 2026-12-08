import TightJoints.Curves.Stages

namespace TightJoints.Curves.Configuration
open Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] {d n : ℕ} (C : Configuration K P L d)

/-- Lemma 5.2. Both the point multiplicities and all the curve derivative
conditions at an arbitrary terminating time, in the undivided form of 5.1. -/
theorem lemma5_2 (T : Timestamp P n) (t : ℕ) {f : Ambient d K} (deg : f.totalDegree ≤ n)
    (conditions : ∀ p, ∀ a ∈ C.timedTests T t p, C.derivative p a f = 0) :
    (∀ p, Vanishes (T.count p t) (C.point p) f) ∧
    ∀ l (a : Fin d →₀ ℕ),
      (C.curve l).degree*n + (C.curvePoints l).card*a.degree <
        (∑ q ∈ C.curvePoints l, T.count q t) + (C.curve l).degree*a.degree →
      hasse a f ∈ (C.curve l).ideal := by
  have van := C.lemma5_2_points T t deg conditions
  refine ⟨van, fun l a h => ?_⟩
  let e : P ↪ Point d K := ⟨C.point, C.distinct⟩
  let w := Function.extend e (fun q => T.count q t) (fun _ => 0)
  have ev (q) : w (e q) = T.count q t := e.injective.extend_apply _ _ q
  refine (C.curve l).lemma5_1 ((C.curvePoints l).map e) ?_ w f ?_ deg a ?_
  · intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hx
    obtain ⟨i,rfl⟩ := (C.mem_curvePoints ..).mp hq
    exact (C.regular q i).1
  · intro x hx
    obtain ⟨q,_,rfl⟩ := mem_map.mp hx
    rw [ev]; exact van q
  · simpa only [card_map,sum_map,ev] using h

/-- Corollary 5.3 for every admissible timestamp. -/
theorem corollary5_3_timed [Nonempty P] (T : Timestamp P n) :
    (n+d).choose d ≤ ∑ p, (C.timedTests T (Fintype.card (TightJoints.Event P n)) p).card := by
  classical
  let t := Fintype.card (TightJoints.Event P n)
  let S := boundedExponents d n
  let V := restrictSupport K (S : Set (Exponent d))
  let values : V →ₗ[K] (p : P) → ↥(C.timedTests T t p) → K :=
    LinearMap.pi fun p => LinearMap.pi fun a => (C.derivative p a.val).comp V.subtype
  have inj : Function.Injective values := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f zero
    apply Subtype.ext
    have degree : f.val.totalDegree ≤ n := by
      apply Finset.sup_le
      intro a ha
      have sub : (f.val.support : Set (Exponent d)) ⊆ (S : Set (Exponent d)) := f.property
      exact mem_boundedExponents.mp (sub ha)
    let p := Classical.arbitrary P
    apply C.zero_of_high degree p
    rw [← T.count_all p]
    exact C.lemma5_2_points T t degree (fun q a ha => congrFun (congrFun zero q) ⟨a,ha⟩) p
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  have dim : Module.finrank K V = S.card := by
    have db := Module.finrank_eq_card_basis (basisRestrictSupport K (S : Set (Exponent d)))
    exact db.trans ((Fintype.card_congr (Equiv.refl ↥S)).trans (Fintype.card_coe _))
  rw [dim,Module.finrank_pi_fintype] at bound
  simpa only [S,card_boundedExponents,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] using bound

end
end TightJoints.Curves.Configuration
