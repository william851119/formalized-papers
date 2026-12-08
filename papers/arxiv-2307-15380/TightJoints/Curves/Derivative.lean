import TightJoints.Curves.Charts
import TightJoints.Curves.AxisProduct
import TightJoints.Curves.Intersection

namespace TightJoints.Curves.Configuration

open Module MvPolynomial Finset KKEntropy.Joints
noncomputable section
variable {K P L : Type*} [Field K] {d : ℕ} (C : TightJoints.Curves.Configuration K P L d)

def derivative (p : P) (a : Fin d →₀ ℕ) : Ambient d K →ₗ[K] K :=
  (aeval (0 : Point d K)).toLinearMap.comp
    ((mixedOperator a (fun i => C.axisJet p i (a i))).comp (pull (C.chart p)).toLinearMap)

theorem derivative_top (p : P) (a : Fin d →₀ ℕ) (f : Ambient d K)
    (lower_zero : Kakeya.Vanishes a.degree (C.point p) f) :
    C.derivative p a f = C.coefficient p a f := by
  exact axis_mixed_eq_coeff a (fun i => C.axisJet p i (a i)) (pull (C.chart p) f)
    ((vanishes_pull ..).mpr ((C.chart_zero p).symm ▸ lower_zero))

variable [Fintype P]

/-- The mixed derivative is forced by one of the selected curves as soon as
the known point multiplicities exceed the Bézout budget. -/
theorem derivative_zero_of_curve (p : P) (a : Fin d →₀ ℕ) (i : Fin d) (r : P → ℕ)
    {f : Ambient d K} {n : ℕ} (degree : f.totalDegree ≤ n) (bounded : ∀ q, r q ≤ n)
    (known : ∀ q, Kakeya.Vanishes (r q) (C.point q) f)
    (many : C.cost (C.pick p i)*n + ((C.curvePoints (C.pick p i)).card-C.cost (C.pick p i))*(a.degree-a i)
      < ∑ q ∈ C.curvePoints (C.pick p i), r q) : C.derivative p a f = 0 := by
  classical
  let l := C.pick p i
  let U := C.curvePoints l
  let A := C.chart p
  let B := C.centered p i
  let e : P ↪ Point d K := ⟨fun q => A.symm (C.point q), A.symm.injective.comp C.distinct⟩
  let w := Function.extend e r (fun _ => 0)
  have ev (q) : w (e q) = r q := e.injective.extend_apply _ _ q
  have onCurve (q) (hq : q ∈ U) : B.On (e q) := by
    obtain ⟨j, same⟩ := (C.mem_curvePoints l q).mp hq
    apply ((C.curve l).pullback_on A _).mpr
    change (C.curve l).On (A (A.symm (C.point q)))
    rw [A.apply_symm_apply, ← same]
    exact (C.regular q j).1
  have cap : C.cost l < U.card := by
    by_contra! opp
    have eq : C.cost l = U.card := le_antisymm (min_le_right ..) opp
    have mx : ∑ q ∈ U, r q ≤ U.card*n := by
      simpa using (sum_le_sum (s := U) (g := fun _ => n) (fun q _ => bounded q))
    change C.cost l*n + (U.card-C.cost l)*(a.degree-a i) < _ at many
    rw [eq, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at many
    exact many.not_ge mx
  have true_cost : C.cost l = (C.curve l).degree := min_eq_left (by
    change (C.curve l).degree ≤ U.card
    change min (C.curve l).degree U.card < U.card at cap
    omega)
  change C.cost l*n + (U.card-C.cost l)*(a.degree-a i) < ∑ q ∈ U, r q at many
  apply proposition2_13 a (fun j => C.axisJet p j (a j)) i (m := a.degree-a i+1) (Nat.lt_succ_self _)
  intro b hb
  apply B.lemma5_1 (U.map e) (fun _ h => by obtain ⟨q,hq,rfl⟩ := mem_map.mp h; exact onCurve q hq)
    w _ (fun _ h => by
      obtain ⟨q,hq,rfl⟩ := mem_map.mp h
      rw [ev, vanishes_pull]
      exact (A.apply_symm_apply (C.point q)).symm ▸ known q)
    ((degree_pull A f).trans degree)
  simp only [card_map, sum_map, ev]
  change (C.curve l).degree*n + U.card*b.degree < _ + (C.curve l).degree*b.degree
  rw [← true_cost]
  have diff := Nat.sub_add_cancel cap.le
  have smaller : (U.card-C.cost l)*b.degree ≤ (U.card-C.cost l)*(a.degree-a i) :=
    Nat.mul_le_mul_left _ (by omega)
  have decompose : U.card*b.degree = (U.card-C.cost l)*b.degree + C.cost l*b.degree := by
    rw [← Nat.add_mul, diff]
  omega

end
end TightJoints.Curves.Configuration
