import KKEntropy.Joints.Coordinates
import KKEntropy.Joints.Incidence

namespace KKEntropy.Joints.Configuration
open Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] {d : ℕ} (C : Configuration K P L d)

/-- The derivative value in the coordinates of a joint is its Taylor coefficient. -/
def jet (p : P) (a : Fin d →₀ ℕ) : Poly (Fin d) K →ₗ[K] K :=
  (MvPolynomial.lcoeff (R:=K) a).comp (pull (C.chart p)).toLinearMap

theorem vanishes_iff_jets (p : P) (r : ℕ) (f : Poly (Fin d) K) :
    Vanishes r (C.point p) f ↔ ∀ a : Fin d →₀ ℕ, a.degree<r → C.jet p a f=0 := by
  rw [← C.chart_zero p,← vanishes_pull]
  have h : (shift (0 : Fin d → K)).toAlgHom = AlgHom.id K _ := by
    ext1 i
    simp [shift]
  have zero_shift (g : Poly (Fin d) K) : shift 0 g = g := DFunLike.congr_fun h g
  simp only [Vanishes,eval_hasse,zero_shift]
  rfl

variable [Fintype P]

private theorem exists_parameter (p : P) (i : Fin d) (q : C.linePoints (C.pick p i)) :
    ∃ t : K, C.point q=C.point p+t • C.direction (C.pick p i) := by
  obtain ⟨j,hj⟩ := (C.mem_star ..).1 ((C.mem_linePoints ..).1 q.property)
  obtain ⟨t,ht⟩ := C.incident q j
  obtain ⟨s,hs⟩ := C.incident p i
  rw [hj] at ht
  refine ⟨t-s,?_⟩
  rw [ht,hs,sub_smul]
  abel

private def parameter (p : P) (i : Fin d) : C.linePoints (C.pick p i) ↪ K where
  toFun q := (C.exists_parameter p i q).choose
  inj' := by
    intro q₁ q₂ h
    dsimp only at h
    apply Subtype.ext
    apply C.distinct
    rw [(C.exists_parameter p i q₁).choose_spec,(C.exists_parameter p i q₂).choose_spec,h]

/-- A line with enough known multiplicity forces a mixed coefficient
at p to vanish. This combines Proposition 2.13 with Lemma 3.3. -/
theorem jet_zero_of_line (p : P) (a : Fin d →₀ ℕ) (i : Fin d) (r : P → ℕ)
    {f : Poly (Fin d) K} {n : ℕ} (degree : f.totalDegree≤n)
    (known : ∀ q, Vanishes (r q) (C.point q) f)
    (many : n + ((C.linePoints (C.pick p i)).card-1)*(a.degree-a i)
      < ∑ q∈C.linePoints (C.pick p i), r q) : C.jet p a f=0 := by
  classical
  let e := C.parameter p i
  let values := Function.extend e (fun q => r q.val) (fun _ => 0)
  have ev (q) : values (e q) = r q.val := e.injective.extend_apply _ _ q
  have van := line_derivative_zero (0 : Fin d → K) (axis i) (univ.map e) values
    ((degree_pull (C.chart p) f).trans degree) (fun t ht => ?_) (a.erase i) ?_
  · have zero := congrArg (fun g : Polynomial K => g.coeff (a i)) van
    change coeff a (pull (C.chart p) f)=0
    simpa only [transverse_coeff,Polynomial.coeff_zero] using zero
  · obtain ⟨q,_,rfl⟩ := mem_map.mp ht
    have pos : C.point q = C.point p+e q • C.direction (C.pick p i) :=
      (C.exists_parameter p i q).choose_spec
    rw [ev,vanishes_pull,C.chart_axis,← pos]
    exact known _
  · simpa only [card_map,card_univ,Fintype.card_coe,erase_degree,sum_map,ev,sum_coe_sort] using many

end
end KKEntropy.Joints.Configuration
